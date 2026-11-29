#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Сборщик фитосанитарных требований для блока на сайте.

Что делает при каждом запуске:
  1. Берёт подтверждённую базу из config/baseline.json (сводки, документы, история).
  2. Проверяет источники из config/sources.json:
       eping — уведомления стран в ВТО (меры СФС) через открытый API ePing;
       page  — страницы ведомств: появились ли новые документы или новости,
               изменились ли названия и даты документов;
       file  — файлы (PDF): не заменили ли документ по той же ссылке.
  3. Всё новое записывает в ленту «Что изменилось» со статусом «на проверке».
  4. Сохраняет state/state.json (память сборщика), state/status.json (время проверок)
     и папку site/:
       site/data.json            — данные для блока на сайте;
       site/megagroup-block.txt  — готовый код блока для MegaGroup;
       site/index.html           — страница предпросмотра блока.

Нужен только Python 3.9+ (без дополнительных библиотек).
Запуск:  python3 collector/collect.py
"""

import datetime as dt
import hashlib
import json
import os
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import urllib.robotparser
from html.parser import HTMLParser

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
CONFIG_DIR = os.path.join(ROOT, "config")
STATE_FILE = os.path.join(ROOT, "state", "state.json")
STATUS_FILE = os.path.join(ROOT, "state", "status.json")
SITE_DIR = os.path.join(ROOT, "site")
TEMPLATE_FILE = os.path.join(ROOT, "widget", "block-template.html")

USER_AGENT = ("ForesightPhytoMonitor/1.0 "
              "(+https://foresight-center.ru; phytosanitary requirements monitor)")
TIMEOUT = 25              # секунд на один запрос
TIME_BUDGET = 12 * 60     # общий лимит на один запуск, секунд (GitHub даёт задаче 20 минут)
MAX_BYTES = 25_000_000    # не скачивать файлы больше 25 МБ
MAX_EVENTS = 500          # сколько записей хранить в истории изменений
FIRST_RUN_DAYS = 180      # при первом запуске показать уведомления ВТО за последние N дней
PAUSE = 1.0               # пауза между запросами к одному сайту, секунд

EPING_ENDPOINTS = [
    "https://eping.wto.org/api/v1/azureSearch/getAll",
    "https://epingalert.org/api/v1/azureSearch/getAll",
]

# Ключевые слова для распознавания продуктов (русский, английский, французский, испанский)
PRODUCT_WORDS = {
    "wheat": ["пшениц", "wheat", "blé", "ble tendre", "ble dur", "trigo", "meslin", "méteil", "durum"],
    "barley": ["ячмен", "barley", "orge", "cebada"],
    "corn": ["кукуруз", "maize", "corn", "maïs", "maiz", "maíz"],
}
PRODUCT_HS = {"wheat": "1001", "barley": "1003", "corn": "1005"}
GRAIN_WORDS = ["зерн", "злак", "cereal", "céréal", "cereales", "grain"]
FEED_WORDS = ["корм", "фураж", "feed", "fodder", "aliment pour animaux", "aliments pour animaux",
              "alimentation animale", "piensos"]
RUSSIA_WORDS = ["russia", "russian federation", "russie", "rusia", "росси"]
PLANT_OBJECTIVES = ["plant protection", "protect territory from other damage from pests"]

MONTHS = {"янв": 1, "фев": 2, "мар": 3, "апр": 4, "мая": 5, "май": 5, "июн": 6, "июл": 7,
          "авг": 8, "сен": 9, "окт": 10, "ноя": 11, "дек": 12}


# ---------------------------------------------------------------- время и файлы

def utcnow():
    return dt.datetime.now(dt.timezone.utc).replace(microsecond=0)


def iso(t):
    return t.isoformat().replace("+00:00", "Z")


def parse_iso(s):
    if not s:
        return None
    try:
        return dt.datetime.fromisoformat(s.replace("Z", "+00:00"))
    except ValueError:
        return None


def log(*args):
    print(*args, flush=True)


def load_json(path, default):
    try:
        with open(path, "r", encoding="utf-8") as f:
            return json.load(f)
    except FileNotFoundError:
        return default


def save_json(path, obj, pretty=True):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        if pretty:
            json.dump(obj, f, ensure_ascii=False, indent=1)
        else:
            json.dump(obj, f, ensure_ascii=False, separators=(",", ":"))
        f.write("\n")
    os.replace(tmp, path)


def short_hash(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()[:12]


def norm_space(s):
    return re.sub(r"\s+", " ", s or "").strip()


def low(s):
    return (s or "").lower().replace("ё", "е")


def find_date(text):
    """Ищет дату в тексте: 09.09.2025, 2025-09-09, «13 ноября 2026», «13 Ноя 2026»."""
    text = text or ""
    m = re.search(r"\b(\d{1,2})\.(\d{1,2})\.(\d{4})\b", text)
    if m:
        d, mo, y = (int(x) for x in m.groups())
        return _safe_date(y, mo, d)
    m = re.search(r"\b(\d{4})-(\d{2})-(\d{2})\b", text)
    if m:
        y, mo, d = (int(x) for x in m.groups())
        return _safe_date(y, mo, d)
    m = re.search(r"\b(\d{1,2})\s+([А-Яа-яЁё]{3,})\.?\s+(\d{4})", text)
    if m:
        mo = MONTHS.get(low(m.group(2))[:3])
        if mo:
            return _safe_date(int(m.group(3)), mo, int(m.group(1)))
    return None


def _safe_date(y, mo, d):
    try:
        return dt.date(y, mo, d).isoformat()
    except ValueError:
        return None


def _ru_date(iso_date):
    m = re.match(r"(\d{4})-(\d{2})-(\d{2})", iso_date or "")
    return "%s.%s.%s" % (m.group(3), m.group(2), m.group(1)) if m else (iso_date or "")


def _eif_ru(value):
    """Дата вступления в силу из ePing: дату переводим в ДД.ММ.ГГГГ, типовые фразы — на русский."""
    v = str(value or "").strip()
    if re.match(r"\d{4}-\d{2}-\d{2}$", v):
        return _ru_date(v)
    lv = low(v)
    if lv.startswith(("to be determined", "à déterminer", "a determinar", "a déterminer")):
        return "не определена"
    if lv.startswith(("immediately", "immédiatement", "immediatamente", "inmediatamente")):
        return "сразу после принятия" if "adoption" in lv else "сразу"
    return v


# ---------------------------------------------------------------- загрузка из сети

class FetchError(Exception):
    pass


_robots_cache = {}
_last_hit = {}


def _polite_wait(url):
    host = urllib.parse.urlsplit(url).netloc
    wait = PAUSE - (time.time() - _last_hit.get(host, 0))
    if wait > 0:
        time.sleep(wait)
    _last_hit[host] = time.time()


def _raw_get(url, accept="*/*", tries=2):
    last_error = None
    for attempt in range(tries):
        _polite_wait(url)
        req = urllib.request.Request(url, headers={
            "User-Agent": USER_AGENT,
            "Accept": accept,
            "Accept-Language": "ru,en;q=0.8,fr;q=0.6",
        })
        try:
            with urllib.request.urlopen(req, timeout=TIMEOUT) as resp:
                body = resp.read(MAX_BYTES + 1)
                if len(body) > MAX_BYTES:
                    raise FetchError("файл больше 25 МБ")
                return resp.status, dict(resp.headers), body
        except urllib.error.HTTPError as e:
            if e.code in (401, 403, 404, 410):
                raise FetchError("HTTP %s" % e.code)
            last_error = "HTTP %s" % e.code
        except FetchError:
            raise
        except Exception as e:  # сеть, таймаут, SSL
            last_error = "%s: %s" % (type(e).__name__, e)
        time.sleep(3 * (attempt + 1))
    raise FetchError(last_error or "неизвестная ошибка")


def robots_allowed(url):
    """Уважаем robots.txt сайтов: если ведомство просит роботов не заходить — не заходим."""
    parts = urllib.parse.urlsplit(url)
    base = "%s://%s" % (parts.scheme, parts.netloc)
    rp = _robots_cache.get(base)
    if rp is None:
        rp = urllib.robotparser.RobotFileParser()
        try:
            _, _, body = _raw_get(base + "/robots.txt", accept="text/plain", tries=1)
            rp.parse(body.decode("utf-8", "replace").splitlines())
        except FetchError:
            rp.allow_all = True   # robots.txt нет или недоступен — ограничений нет
        _robots_cache[base] = rp
    return rp.can_fetch(USER_AGENT, url)


def fetch(url, accept="*/*"):
    if not robots_allowed(url):
        raise FetchError("сайт запрещает автоматическую проверку этой ссылки (robots.txt)")
    return _raw_get(url, accept=accept)


def decode_html(headers, body):
    ctype = ""
    for k, v in headers.items():
        if k.lower() == "content-type":
            ctype = v
    m = re.search(r"charset=([\w-]+)", ctype, re.I)
    if not m:
        m = re.search(rb'<meta[^>]+charset=["\']?([\w-]+)', body[:4000], re.I)
        enc = m.group(1).decode("ascii", "ignore") if m else "utf-8"
    else:
        enc = m.group(1)
    try:
        return body.decode(enc, "replace")
    except LookupError:
        return body.decode("utf-8", "replace")


# ---------------------------------------------------------------- разбор HTML

class _PageParser(HTMLParser):
    SKIP = {"script", "style", "noscript", "svg", "template", "head"}
    BLOCK = {"p", "div", "li", "tr", "td", "th", "br", "h1", "h2", "h3", "h4", "h5", "h6",
             "section", "article", "header", "footer", "ul", "ol", "table"}

    def __init__(self, base_url):
        super().__init__(convert_charrefs=True)
        self.base_url = base_url
        self.skip = 0
        self.parts = []
        self.links = []
        self._a = None

    def handle_starttag(self, tag, attrs):
        if tag in self.SKIP:
            self.skip += 1
            return
        if self.skip:
            return
        if tag == "a":
            a = dict(attrs)
            href = (a.get("href") or "").strip()
            if href and not href.startswith(("javascript:", "mailto:", "tel:", "#")):
                self._a = {"href": urllib.parse.urljoin(self.base_url, href),
                           "text": [], "title": a.get("title") or a.get("aria-label") or ""}
        if tag in self.BLOCK:
            self.parts.append("\n")

    def handle_endtag(self, tag):
        if tag in self.SKIP:
            self.skip = max(0, self.skip - 1)
            return
        if self.skip:
            return
        if tag == "a" and self._a is not None:
            text = norm_space(" ".join(self._a["text"])) or norm_space(self._a["title"])
            href = self._a["href"].split("#")[0]
            self.links.append((href, text))
            self._a = None
        if tag in self.BLOCK:
            self.parts.append("\n")

    def handle_data(self, data):
        if self.skip:
            return
        self.parts.append(data)
        if self._a is not None:
            self._a["text"].append(data)


def parse_page(html_text, base_url):
    p = _PageParser(base_url)
    try:
        p.feed(html_text)
        p.close()
    except Exception:
        pass
    text = "".join(p.parts)
    lines = [norm_space(x) for x in text.split("\n")]
    return [x for x in lines if x], p.links


def strip_tags(s):
    return norm_space(re.sub(r"<[^>]+>", " ", s or ""))


# ---------------------------------------------------------------- распознавание продуктов

def products_in_text(text):
    t = low(text)
    found = [p for p, words in PRODUCT_WORDS.items() if any(w in t for w in words)]
    return found


def keywords_match(text, keywords):
    if not keywords:
        return True
    t = low(text)
    return any(low(k) in t for k in keywords)


# ---------------------------------------------------------------- события

def make_event(**kw):
    ev = {
        "id": kw["id"],
        "type": kw.get("type", "page"),
        "detected_at": kw.get("detected_at"),
        "published": kw.get("published"),
        "markets": kw.get("markets", []),
        "products": kw.get("products", []),
        "kind": kw.get("kind", "changed"),
        "kind_label": kw.get("kind_label", "Изменение"),
        "title": kw.get("title", ""),
        "summary": kw.get("summary", ""),
        "url": kw.get("url"),
        "docs": kw.get("docs", []),
        "before": kw.get("before", []),
        "after": kw.get("after", []),
        "source": kw.get("source"),
        "source_name": kw.get("source_name"),
        "symbol": kw.get("symbol"),
        "deadline": kw.get("deadline"),
        "entry_into_force": kw.get("entry_into_force"),
    }
    return ev


# ---------------------------------------------------------------- проверка: ePing (ВТО)

def eping_products(item):
    """Какие из наших продуктов затрагивает уведомление ВТО (пусто — не наше)."""
    hs_text = item.get("hsCodeText") or ""
    codes = re.findall(r"\d{2,10}", hs_text)
    if isinstance(item.get("hsCodes"), list):
        for h in item["hsCodes"]:
            if isinstance(h, dict):
                for k, v in h.items():
                    if ("code" in k.lower() or k.lower() == "id") and re.fullmatch(r"\d{2,10}", str(v or "")):
                        codes.append(str(v))
            elif re.fullmatch(r"\d{2,10}", str(h or "")):
                codes.append(str(h))
    chapters = {c[:2] for c in codes}
    objectives = " ".join(o.get("name", "") for o in (item.get("objectives") or []) if isinstance(o, dict))
    kwords = " ".join(o.get("name", "") for o in (item.get("keywords") or []) if isinstance(o, dict))
    text = " ".join([
        item.get("titlePlain") or strip_tags(item.get("title")),
        item.get("descriptionPlain") or strip_tags(item.get("description")),
        item.get("productsFreeTextPlain") or strip_tags(item.get("productsFreeText")),
        kwords,
    ])
    t = low(text)
    all_products = set(PRODUCT_HS)
    # 1) Конкретные продукты: по кодам ТН ВЭД 1001/1003/1005 или по названию в тексте
    specific = {prod for prod, hs in PRODUCT_HS.items() if any(c.startswith(hs) for c in codes)}
    specific.update(products_in_text(text))
    # 2) Мера на всю главу 10 «Злаки» касается всех трёх продуктов
    if "10" in codes:
        return sorted(all_products)
    if specific:
        return sorted(specific)
    # 3) Общие формулировки: «зерно», «злаки»; корма из России; меры по защите растений
    if any(w in t for w in GRAIN_WORDS):
        return sorted(all_products)
    mentions_russia = any(w in t for w in RUSSIA_WORDS)
    feed = any(w in t for w in FEED_WORDS) or "23" in chapters
    if mentions_russia and (feed or chapters & {"10", "11", "12"}):
        return sorted(all_products)
    if any(o in low(objectives) for o in PLANT_OBJECTIVES) and (not codes or "10" in chapters):
        return sorted(all_products)
    return []


def eping_kind(item, today):
    ntype = low(item.get("notificationType"))
    desc = low(item.get("descriptionPlain") or strip_tags(item.get("description")))
    eif = (item.get("proposedEntryIntoForceDate") or "")[:10]
    if "emergency" in ntype:
        return "emergency", "Срочная мера"
    if "addendum" in ntype:
        if any(k in desc for k in ["withdraw", "retir", "abrog", "annul", "révoqu"]):
            return "withdrawn", "Мера отозвана или отменена"
        if any(k in desc for k in ["entered into force", "entry into force", "entrée en vigueur",
                                   "adopted", "adopté", "adoptée", "published", "publié"]):
            return "adopted", "Мера принята"
        return "amendment", "Дополнение к уведомлению"
    if "corrigendum" in ntype:
        return "amendment", "Исправление уведомления"
    if "revision" in ntype:
        return "planned", "Пересмотренный проект"
    if eif and eif <= today:
        return "adopted", "Мера с наступившей датой вступления в силу"
    return "planned", "Проект меры"


def eping_view_url(symbol):
    return "https://eping.wto.org/en/Search?viewData=" + urllib.parse.quote(symbol, safe="/")


def check_eping(src, st, now, markets_by_id):
    seen = set(st.get("seen", []))
    first_run = not st.get("initialized")
    max_pages = 6 if first_run else 2
    window_start = (now - dt.timedelta(days=FIRST_RUN_DAYS)).date().isoformat()
    today = now.date().isoformat()
    items, last_error = [], None
    for endpoint in EPING_ENDPOINTS:
        items, last_error = [], None
        try:
            for page in range(1, max_pages + 1):
                params = [("domainIds", "2"), ("countryIds", src["country"]), ("freeText", ""),
                          ("sortBy", "distributionDate"), ("sortDirection", "desc"),
                          ("language", "1"), ("page", str(page)), ("pageSize", "50")]
                url = endpoint + "?" + urllib.parse.urlencode(params)
                _, headers, body = fetch(url, accept="application/json")
                try:
                    data = json.loads(body.decode("utf-8", "replace"))
                except ValueError:
                    raise FetchError("ответ ePing не в формате JSON")
                if data.get("isServiceBusy"):
                    raise FetchError("сервис ePing временно перегружен")
                batch = data.get("items") or []
                items.extend(batch)
                if not batch or len(items) >= int(data.get("totalCount") or 0):
                    break
                oldest = (batch[-1].get("distributionDate") or "")[:10]
                if first_run and oldest and oldest < window_start:
                    break
                if not first_run and all(str(i.get("id")) in seen for i in batch):
                    break
            break  # этот адрес сработал
        except FetchError as e:
            last_error = str(e)
            continue
    if last_error and not items:
        raise FetchError(last_error)

    market_names = ", ".join(markets_by_id[m]["name"] for m in src["markets"] if m in markets_by_id)
    events = []
    for item in items:
        iid = str(item.get("id") or "")
        if not iid or iid in seen:
            continue
        seen.add(iid)
        dist = (item.get("distributionDate") or "")[:10]
        if first_run and dist and dist < window_start:
            continue
        prods = eping_products(item)
        if not prods:
            continue
        symbol = norm_space(item.get("documentSymbol"))
        kind, kind_label = eping_kind(item, today)
        title_orig = norm_space(item.get("titlePlain") or strip_tags(item.get("title")))
        products_txt = norm_space(item.get("productsFreeTextPlain") or strip_tags(item.get("productsFreeText")))
        deadline = (item.get("commentDeadlineDate") or "")[:10] or None
        eif = (item.get("proposedEntryIntoForceDate") or "")[:10] or \
            norm_space(item.get("proposedEntryIntoForceDateText")) or None
        link = norm_space(item.get("linkToNotification")) or eping_view_url(symbol)
        docs = [{"title": "Карточка уведомления в ePing", "url": eping_view_url(symbol)}]
        for i, u in enumerate([x.strip() for x in (item.get("notifiedDocumentLink") or "").split(",") if x.strip()]):
            docs.append({"title": "Текст проекта/меры, файл %d" % (i + 1), "url": u})
        parts = []
        if title_orig:
            parts.append("«%s»" % title_orig[:400])
        if products_txt:
            parts.append("Товары: " + products_txt[:300])
        if deadline:
            parts.append("Замечания принимаются до " + _ru_date(deadline))
        if eif:
            parts.append("Вступление в силу: " + _eif_ru(eif))
        events.append(make_event(
            id="eping:" + iid, type="eping", detected_at=iso(now), published=dist or None,
            markets=src["markets"], products=prods, kind=kind, kind_label=kind_label,
            title="%s: %s — уведомление ВТО %s" % (market_names, kind_label.lower(), symbol),
            summary=". ".join(parts), url=link, docs=docs, source=src["id"], source_name=src["name"],
            symbol=symbol, deadline=deadline, entry_into_force=eif,
        ))
    st["seen"] = sorted(seen, key=lambda x: int(x) if x.isdigit() else 0)[-3000:]
    st["initialized"] = True
    return events, "уведомлений получено: %d" % len(items)


# ---------------------------------------------------------------- проверка: страница ведомства

def check_page(src, st, now):
    _, headers, body = fetch(src["url"], accept="text/html,application/xhtml+xml")
    html_text = decode_html(headers, body)
    _lines, links = parse_page(html_text, src["url"])
    pattern = re.compile(src.get("link_pattern") or r".", re.I)
    current = {}
    for href, text in links:
        if not href.startswith(("http://", "https://")) or not pattern.search(href):
            continue
        text = text[:500]
        if len(text) > len(current.get(href, "")):
            current[href] = text
        else:
            current.setdefault(href, text)
    mode = src.get("mode", "documents")
    keywords = src.get("keywords") or []
    default_products = src.get("products") or list(PRODUCT_HS)
    events = []

    def products_for(text):
        found = [p for p in products_in_text(text) if p in default_products]
        return found or default_products

    if mode == "news":
        seen_list = st.get("seen_urls")
        if seen_list is None:                   # первый запуск: запоминаем, событий нет
            st["seen_urls"] = list(current)[-2000:]
            return events, "ссылок на новости: %d (первая проверка — запомнены)" % len(current)
        seen = set(seen_list)
        for href, text in current.items():
            if href in seen:
                continue
            seen.add(href)
            seen_list.append(href)
            if not keywords_match(text + " " + href, keywords):
                continue
            events.append(make_event(
                id="news:%s:%s" % (src["id"], short_hash(href)), type="news", detected_at=iso(now),
                published=find_date(text), markets=src["markets"], products=products_for(text),
                kind="news", kind_label="Новость ведомства",
                title=text or href, summary="Источник: " + src["name"], url=href,
                source=src["id"], source_name=src["name"]))
        st["seen_urls"] = seen_list[-2000:]
        return events, "ссылок на новости: %d" % len(current)

    # mode == "documents": сравниваем список документов на странице с прошлой проверкой
    previous = st.get("docs")
    if not current and previous:
        # Раньше документы на странице были, а сейчас ни одного — похоже на сбой сайта или новую вёрстку
        raise FetchError("на странице не найдено ссылок на документы — возможно, изменилась вёрстка сайта")
    if previous is None:
        st["docs"] = current
        return events, "документов на странице: %d (первая проверка — запомнены)" % len(current)
    added = [u for u in current if u not in previous]
    removed = [u for u in previous if u not in current]
    renamed = [u for u in current if u in previous and current[u] and previous[u] and current[u] != previous[u]]

    if previous and len(removed) > max(5, 0.6 * len(previous)):
        # Почти всё «исчезло» — скорее всего, сайт поменял вёрстку. Одна запись вместо сотни.
        events.append(make_event(
            id="layout:%s:%s" % (src["id"], short_hash(json.dumps(sorted(current)))), type="page",
            detected_at=iso(now), markets=src["markets"], products=default_products,
            kind="changed", kind_label="Страница источника перестроена",
            title="Страница «%s» сильно изменилась" % src["name"],
            summary="Список документов на странице изменился почти полностью. Нужна ручная проверка.",
            url=src["url"], source=src["id"], source_name=src["name"],
            before=[previous[u] or u for u in removed[:8]], after=[current[u] or u for u in added[:8]]))
        st["docs"] = current
        return events, "документов на странице: %d" % len(current)

    for u in added:
        text = current[u]
        if not keywords_match(text + " " + u, keywords):
            continue
        events.append(make_event(
            id="doc:%s:%s" % (src["id"], short_hash(u + text)), type="new_document", detected_at=iso(now),
            published=find_date(text), markets=src["markets"], products=products_for(text),
            kind="new_document", kind_label="Новый документ",
            title=text or u, summary="Появился на странице «%s»" % src["name"], url=u,
            source=src["id"], source_name=src["name"], before=[], after=[text or u]))
    for u in renamed:
        old, new = previous[u], current[u]
        if not (keywords_match(old + " " + new + " " + u, keywords)):
            continue
        events.append(make_event(
            id="rename:%s:%s" % (src["id"], short_hash(u + new)), type="document_changed", detected_at=iso(now),
            published=find_date(new), markets=src["markets"], products=products_for(old + " " + new),
            kind="document_changed", kind_label="Изменились название или дата документа",
            title=new, summary="Документ по той же ссылке на странице «%s» описан по-новому" % src["name"],
            url=u, source=src["id"], source_name=src["name"], before=[old], after=[new]))
    gone = [u for u in removed if keywords_match((previous.get(u) or "") + " " + u, keywords)]
    if gone:
        events.append(make_event(
            id="removed:%s:%s" % (src["id"], short_hash("|".join(sorted(gone)))), type="document_removed",
            detected_at=iso(now), markets=src["markets"], products=default_products,
            kind="document_removed", kind_label="Документ убран со страницы",
            title="Со страницы «%s» убраны документы: %d" % (src["name"], len(gone)),
            summary="Возможна отмена или замена документа. Нужна проверка.",
            url=src["url"], source=src["id"], source_name=src["name"],
            docs=[{"title": previous[u] or u, "url": u} for u in gone[:10]],
            before=[previous[u] or u for u in gone[:10]], after=[]))
    st["docs"] = current
    return events, "документов на странице: %d" % len(current)


# ---------------------------------------------------------------- проверка: файл (PDF и др.)

def check_file(src, st, now):
    _, headers, body = fetch(src["url"])
    digest = hashlib.sha256(body).hexdigest()
    modified = ""
    for k, v in headers.items():
        if k.lower() == "last-modified":
            modified = v
    events = []
    prev = st.get("sha256")
    if prev and prev != digest:
        events.append(make_event(
            id="file:%s:%s" % (src["id"], digest[:12]), type="file_changed", detected_at=iso(now),
            markets=src["markets"], products=src.get("products") or list(PRODUCT_HS),
            kind="document_changed", kind_label="Файл документа заменён",
            title="Заменён файл: %s" % src["name"],
            summary="По прежней ссылке теперь лежит другой файл. Нужна проверка текста.",
            url=src["url"], source=src["id"], source_name=src["name"],
            before=["размер %s байт%s" % (st.get("size"), ", изменён " + st["modified"] if st.get("modified") else "")],
            after=["размер %s байт%s" % (len(body), ", изменён " + modified if modified else "")]))
    st.update({"sha256": digest, "size": len(body), "modified": modified})
    return events, "размер файла: %d байт" % len(body)


# ---------------------------------------------------------------- сборка данных для сайта

def build_data(baseline, sources, review, state, status, now):
    """Готовит data.json для блока. Документы хранятся один раз в словаре documents,
    а сводки, направления и лента ссылаются на них по номеру (id) — так файл и блок меньше."""
    markets = baseline["markets"]
    products = baseline["products"]
    base_docs = baseline.get("documents", {})
    statuses = baseline.get("statuses", {})
    kinds = baseline.get("kinds", {})
    confirmed = set(review.get("confirmed", []))
    hidden = set(review.get("hidden", []))

    documents = {}
    for doc_id, d in base_docs.items():
        documents[doc_id] = {k: d.get(k) for k in ("title", "url", "issuer", "date", "symbol") if d.get(k)}

    def ids(lst):
        return [i for i in (lst or []) if i in documents]

    known_urls = {d.get("url") for d in base_docs.values() if d.get("url")}
    known_symbols = {d.get("symbol") for d in base_docs.values() if d.get("symbol")}
    # документы, которые уже описаны в подтверждённой истории — их автоматические записи не дублируем
    history_urls, history_symbols = set(), set()
    for h in baseline.get("history", []):
        for i in h.get("docs", []):
            if i in base_docs:
                history_urls.add(base_docs[i].get("url"))
                if base_docs[i].get("symbol"):
                    history_symbols.add(base_docs[i]["symbol"])

    # Лента изменений: подтверждённая история из базы + найденное сборщиком
    changes = []
    for h in baseline.get("history", []):
        changes.append({
            "id": h["id"], "type": "baseline", "published": h.get("date"), "detected_at": None,
            "markets": h.get("markets", []), "products": h.get("products", []),
            "kind": h.get("kind", "changed"), "kind_label": h.get("kind_label", ""),
            "title": h.get("title", ""), "summary": h.get("summary", ""),
            "docs": ids(h.get("docs")), "before": h.get("before", []), "after": h.get("after", []),
            "review": "confirmed",
        })
    for ev in state.get("events", []):
        if ev["id"] in hidden:
            continue
        is_new_item = ev.get("type") in ("new_document", "news", "eping")
        if is_new_item and ((ev.get("url") in history_urls) or (ev.get("symbol") and ev["symbol"] in history_symbols)):
            continue
        auto_known = is_new_item and ((ev.get("url") in known_urls) or
                                      (ev.get("symbol") and ev.get("symbol") in known_symbols))
        item = {k: v for k, v in ev.items() if v not in (None, [], "")}
        item.setdefault("markets", [])
        item.setdefault("products", [])
        item["review"] = "confirmed" if (ev["id"] in confirmed or auto_known) else "pending"
        changes.append(item)

    def sort_key(c):
        return (c.get("published") or (c.get("detected_at") or "")[:10] or "", c.get("detected_at") or "")
    changes.sort(key=sort_key, reverse=True)
    changes = changes[:300]

    src_state = status.get("sources", {})
    src_out = []
    for s in sources:
        ss = src_state.get(s["id"], {})
        src_out.append({
            "id": s["id"], "name": s["name"], "url": s.get("url") or s.get("view_url"),
            "type": s["type"], "markets": s.get("markets", []),
            "last_try": ss.get("last_try"), "last_ok": ss.get("last_ok"), "ok": ss.get("ok"),
            "error": ss.get("error"),
        })
    src_by_market = {}
    for s in src_out:
        for m in s["markets"]:
            src_by_market.setdefault(m, []).append(s["id"])

    directions = []
    for d in baseline["directions"]:
        m, p = d["market"], d["product"]
        summary = [{"text": line["text"], "kind": line.get("kind", "other"),
                    "kind_label": kinds.get(line.get("kind", "other"), ""), "docs": ids(line.get("docs"))}
                   for line in d.get("summary", [])]
        upcoming = [{"text": u["text"], "date": u.get("date"), "docs": ids(u.get("docs"))}
                    for u in d.get("upcoming", [])]
        pending, auto_doc_ids = [], []
        mine = [c for c in changes if c.get("type") != "baseline" and c["review"] == "pending"
                and m in c.get("markets", []) and p in c.get("products", [])]
        for c in mine:
            if c.get("kind") == "planned":
                upcoming.append({"text": c["title"] + (". " + c["summary"] if c.get("summary") else ""),
                                 "date": c.get("published"), "auto": True, "id": c["id"],
                                 "links": c.get("docs") or ([{"title": "Документ", "url": c["url"]}] if c.get("url") else [])})
            else:
                pending.append(c["id"])
            if c.get("type") in ("new_document", "news") and c.get("url"):
                auto_id = "auto:" + c["id"]
                documents[auto_id] = {"title": c["title"], "url": c["url"], "issuer": c.get("source_name"),
                                      "date": c.get("published"), "auto": True}
                auto_doc_ids.append(auto_id)
        changed_urls = {c.get("url") for c in mine if c.get("type") in ("document_changed", "file_changed")}
        removed_urls = {x.get("url") for c in mine if c.get("type") == "document_removed" for x in c.get("docs", [])}
        doc_list = []
        for i in ids(d.get("documents")):
            entry = {"id": i}
            if documents[i].get("url") in changed_urls:
                entry["changed"] = True
            if documents[i].get("url") in removed_urls:
                entry["removed"] = True
            doc_list.append(entry)
        doc_list.extend({"id": i} for i in auto_doc_ids)
        dir_sources = sorted(set(d.get("sources") or src_by_market.get(m, [])))
        last_oks = [s["last_ok"] for s in src_out if s["id"] in dir_sources and s.get("last_ok")]
        directions.append({
            "market": m, "product": p, "status": d.get("status", "unclear"),
            "status_label": statuses.get(d.get("status", "unclear"), ""),
            "summary": summary, "upcoming": upcoming, "pending": pending,
            "documents": doc_list, "sources": dir_sources,
            "checked_at": min(last_oks) if last_oks else None,
        })

    highlights = [{"text": h["text"], "markets": h.get("markets", []), "products": h.get("products", []),
                   "kind": h.get("kind", "other"), "docs": ids(h.get("docs"))}
                  for h in baseline.get("highlights", [])]

    return {
        "schema": 2,
        "generated_at": iso(now),
        "last_run": status.get("last_run"),
        "baseline_updated": baseline.get("updated"),
        "title": baseline.get("title"),
        "origin": baseline.get("origin"),
        "markets": markets, "products": products,
        "statuses": statuses, "kinds": kinds,
        "highlights": highlights,
        "directions": directions,
        "documents": documents,
        "changes": changes,
        "sources": src_out,
    }


def pages_url():
    url = os.environ.get("PAGES_URL", "").strip()
    if url:
        return url.rstrip("/")
    repo = os.environ.get("GITHUB_REPOSITORY", "").strip()
    if "/" in repo:
        owner, name = repo.split("/", 1)
        if name.lower() == "%s.github.io" % owner.lower():
            return "https://%s.github.io" % owner.lower()
        return "https://%s.github.io/%s" % (owner.lower(), name)
    return ""


def render_block(data, data_url, with_snapshot=True):
    """Код блока для MegaGroup. Внутрь кладётся сокращённая копия данных: она покажется,
    если свежий data.json временно не загрузится. Лёгкая версия (with_snapshot=False) — без копии."""
    with open(TEMPLATE_FILE, "r", encoding="utf-8") as f:
        tpl = f.read()
    if with_snapshot:
        compact = dict(data)
        compact["changes"] = data.get("changes", [])[:25]
        keep = {c["id"] for c in compact["changes"]}
        compact["directions"] = [dict(d, pending=[i for i in d.get("pending", []) if i in keep])
                                 for d in data.get("directions", [])]
        snapshot = json.dumps(compact, ensure_ascii=False, separators=(",", ":"))
        snapshot = snapshot.replace("</", "<\\/").replace("\u2028", "\\u2028").replace("\u2029", "\\u2029")
    else:
        snapshot = "null"
    return tpl.replace("__DATA_URL__", data_url or "").replace("__FALLBACK_JSON__", snapshot)


PREVIEW_PAGE = """<!DOCTYPE html>
<html lang="ru">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Фитосанитарные требования — предпросмотр блока</title>
<style>
body{margin:0;background:#f4f5f2;font-family:-apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,Arial,sans-serif;color:#1d2a24}
.pv-wrap{max-width:1100px;margin:0 auto;padding:24px 16px 60px}
.pv-note{font-size:14px;color:#4c5a52;margin:0 0 18px;line-height:1.5}
.pv-note a{color:#1f6b4a}
</style>
</head>
<body>
<div class="pv-wrap">
<p class="pv-note">Предпросмотр блока. Код для MegaGroup: <a href="megagroup-block.txt">megagroup-block.txt</a>
(откройте, выделите всё и скопируйте). Данные: <a href="data.json">data.json</a>.</p>
__BLOCK__
</div>
</body>
</html>
"""


def write_site(data):
    os.makedirs(SITE_DIR, exist_ok=True)
    base = pages_url()
    data_url = (base + "/data.json") if base else ""
    save_json(os.path.join(SITE_DIR, "data.json"), data, pretty=False)
    block = render_block(data, data_url)
    with open(os.path.join(SITE_DIR, "megagroup-block.txt"), "w", encoding="utf-8") as f:
        f.write(block)
    if data_url:
        with open(os.path.join(SITE_DIR, "megagroup-block-light.txt"), "w", encoding="utf-8") as f:
            f.write(render_block(data, data_url, with_snapshot=False))
    with open(os.path.join(SITE_DIR, "index.html"), "w", encoding="utf-8") as f:
        f.write(PREVIEW_PAGE.replace("__BLOCK__", block))
    with open(os.path.join(SITE_DIR, ".nojekyll"), "w") as f:
        f.write("")
    log("Сайт собран в папке site/ (адрес данных: %s)" % (data_url or "не задан — блок покажет сохранённую копию"))


# ---------------------------------------------------------------- главный цикл

def main():
    now = utcnow()
    baseline = load_json(os.path.join(CONFIG_DIR, "baseline.json"), None)
    sources_cfg = load_json(os.path.join(CONFIG_DIR, "sources.json"), {"sources": []})
    review = load_json(os.path.join(CONFIG_DIR, "review.json"), {"confirmed": [], "hidden": []})
    if baseline is None:
        log("Нет файла config/baseline.json")
        return 2
    sources = [s for s in sources_cfg.get("sources", []) if s.get("enabled", True)]
    # state.json — память сборщика (что уже видели); status.json — время и итог проверок
    state = load_json(STATE_FILE, {"version": 1, "sources": {}, "events": []})
    state.setdefault("sources", {})
    state.setdefault("events", [])
    status = load_json(STATUS_FILE, {"sources": {}})
    status.setdefault("sources", {})
    markets_by_id = {m["id"]: m for m in baseline["markets"]}
    known_ids = {e["id"] for e in state["events"]}
    offline = "--offline" in sys.argv     # только пересобрать сайт, без обращения к источникам

    new_events = []
    if not offline:
        started = time.time()
        for src in sources:
            st = state["sources"].setdefault(src["id"], {})
            ss = status["sources"].setdefault(src["id"], {})
            if time.time() - started > TIME_BUDGET:
                log("SKIP %-28s не хватило времени на этот запуск — проверю в следующий раз" % src["id"])
                continue
            ss["last_try"] = iso(now)
            try:
                if src["type"] == "eping":
                    events, note = check_eping(src, st, now, markets_by_id)
                elif src["type"] == "page":
                    events, note = check_page(src, st, now)
                elif src["type"] == "file":
                    events, note = check_file(src, st, now)
                else:
                    raise FetchError("неизвестный тип источника: %s" % src["type"])
                ss.update({"ok": True, "last_ok": iso(now), "error": None, "note": note, "fails": 0})
                fresh = [e for e in events if e["id"] not in known_ids]
                for e in fresh:
                    known_ids.add(e["id"])
                new_events.extend(fresh)
                log("OK   %-28s %s; новых записей: %d" % (src["id"], note, len(fresh)))
            except FetchError as e:
                ss.update({"ok": False, "error": str(e), "fails": int(ss.get("fails") or 0) + 1})
                log("FAIL %-28s %s" % (src["id"], e))
            except Exception as e:  # ошибка в одном источнике не должна останавливать остальные
                ss.update({"ok": False, "error": "%s: %s" % (type(e).__name__, e),
                           "fails": int(ss.get("fails") or 0) + 1})
                log("FAIL %-28s %s: %s" % (src["id"], type(e).__name__, e))
        status["last_run"] = iso(now)

    # убрать из памяти источники, которых больше нет в настройках
    active = {s["id"] for s in sources}
    state["sources"] = {k: v for k, v in state["sources"].items() if k in active}
    status["sources"] = {k: v for k, v in status["sources"].items() if k in active}
    state["events"] = (new_events + state["events"])[:MAX_EVENTS]
    if not offline:
        save_json(STATE_FILE, state)
        save_json(STATUS_FILE, status)

    data = build_data(baseline, sources, review, state, status, now)
    write_site(data)
    log("Готово: новых записей %d, всего в ленте %d." % (len(new_events), len(data["changes"])))
    return 0


if __name__ == "__main__":
    sys.exit(main())
