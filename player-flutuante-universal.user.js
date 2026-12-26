// ==UserScript==
// @name         Player Flutuante Universal (Sticky Mini-Player)
// @namespace    https://github.com/Fabricio1949/player-flutuante-universal
// @version      1.13.6
// @description  Transforma vídeos estáticos, embeds e players antigos (JW Player, iframes, HTML5) em miniatura flutuante ao rolar a página. Arrastável e redimensionável. Roda também dentro de iframes para medir o vídeo real e cortar bordas pretas.
// @author       Fabricio1949
// @homepageURL  https://github.com/Fabricio1949/player-flutuante-universal
// @supportURL   https://github.com/Fabricio1949/player-flutuante-universal/issues
// @updateURL    https://raw.githubusercontent.com/Fabricio1949/player-flutuante-universal/main/player-flutuante-universal.user.js
// @downloadURL  https://raw.githubusercontent.com/Fabricio1949/player-flutuante-universal/main/player-flutuante-universal.user.js
// @match        *://*/*
// @grant        none
// @run-at       document-idle
// ==/UserScript==

(function() {
    'use strict';

    // Sites que já têm mini player próprio (o nativo é melhor): o script não faz nada neles
    // quando são a página principal. Mas incorporados (embed) em outro site — ex.: vídeo
    // do YouTube ancorado numa notícia — quem flutua é a página de fora, e o agente
    // dentro do iframe precisa rodar para encolher os controles gigantes do embed.
    // Para incluir outro site, adicione o domínio aqui.
    if (window.top === window.self &&
        /(^|\.)(youtube\.com|youtube-nocookie\.com|twitch\.tv|netflix\.com)$/i.test(location.hostname)) return;

    // true = mostra no console (F12) a nota de cada candidato e o que o corte automático detectou
    // (dica: no console, escolha o contexto do iframe no seletor "top" para ver os logs de dentro dele)
    const DEBUG = false;

    // Celular/tablet (toque) usa barra maior e botões mais fáceis de acertar com o dedo
    const IS_TOUCH = window.matchMedia('(pointer: coarse)').matches;

    // Configurações da miniatura
    const CONFIG = {
        width: IS_TOUCH ? Math.round(Math.min(360, window.innerWidth * 0.65)) : 360, // largura inicial (px)
        margin: 12,              // distância inicial da borda (px)
        barHeight: IS_TOUCH ? 44 : 22,   // altura da barrinha de controle (px)
        btnWidth: IS_TOUCH ? 60 : 28,    // largura dos botões da barra (px)
        minWidth: IS_TOUCH ? 150 : 200,  // menor largura permitida ao redimensionar
        minScore: 15,            // nota mínima para um vídeo ser considerado o principal
        zIndex: '2147483647',
        minOriginalWidth: 250    // Ignora vídeos minúsculos (ex: ícones animados/banners)
    };

    // Corte automático das faixas pretas (letterbox/pillarbox) embutidas na imagem do vídeo.
    // Só funciona em <video> cujo quadro o navegador deixa ler (blob/MSE ou mesmo domínio)
    // e em navegadores com suporte a "object-view-box" (Chrome, Edge, Brave, Opera, Safari recente).
    const AUTOCROP = {
        enabled: true,
        onlyDark: true,    // só corta se a cor das bordas for escura (evita cortar fundo branco/colorido de estúdio)
        darkMax: 45,       // brilho máximo (0-255) para a borda ser considerada "preta"
        tolerance: 40,     // diferença de cor aceita em relação ao fundo (soma de R+G+B)
        fill: 0.97,        // fração da linha/coluna que precisa ter a cor do fundo para ser descartada
        maxSamples: 12,    // quantos quadros analisar por vídeo (junta os resultados: cena escura não corta demais)
        minCut: 0.015      // ignora cortes menores que 1,5% do quadro
    };
    const SUPPORTS_VIEWBOX = !!(window.CSS && CSS.supports && CSS.supports('object-view-box', 'inset(0)'));
    // Botões extras do site sobre o vídeo (ver hideExtraButtons). Declarados
    // aqui em cima porque o agente de iframe roda antes do resto do script.
    const EXTRA_WORDS = /(denunci|report|compartilh|share|download|baixar|favorit|telegram|whatsapp|discord|doar|donate|premium|assinar|subscribe|cadastr|watermark|logo|popup|promo|anunci|advert|sponsor|publicidade|propaganda|epis[oó]dio anterior|pr[oó]ximo epis[oó]dio|prev(ious)?[-_ ]?episode|next[-_ ]?episode)/i;
    const CONTROL_WORDS = /(play|pause|volume|mute|fullscreen|tela[- ]cheia|settings|configura|quality|qualidade|subtitle|legenda|caption|seek|progress|timeline|scrub|buffer|speed|velocidade|picture|control|toolbar|jw[-_]|vjs[-_]|plyr|flowplayer|clappr|big[-_ ]play|replay|rewind|forward|skip[-_ ]intro|pular[-_ ]abertura)/i;
    const hiddenExtras = new Map(); // elemento -> style original
    const scaledControls = new Map(); // elemento -> {style, dims originais}
    const scaledOverlays = new Map(); // overlay -> {style, w, h, full}
    const cropData = new WeakMap(); // video -> { l, t, r, b, samples, blocked, lastTime }
    const probeCanvas = document.createElement('canvas');
    const probeCtx = probeCanvas.getContext('2d', { willReadFrequently: true });

    // Dentro de um iframe o script não faz miniatura: só mede o vídeo e avisa a página de fora
    if (window.top !== window.self) {
        runFrameAgent();
        return;
    }

    const frameInfo = new WeakMap(); // iframe -> { ratio } (proporção real do vídeo lá dentro)

    let activeTarget = null;
    let placeholder = null;
    let bar = null;
    let isManuallyClosed = false;
    let originalStyles = '';
    let originalInnerStyles = null; // Map elemento -> style original da mídia interna
    let movedToBody = false;        // o player foi levado para o <body> enquanto flutua
    let isDragging = false;         // arrastando/redimensionando agora
    let playerCB = null;            // ancestral que prende o position:fixed do player
    let barCB = null;               // idem para a barrinha
    let lastCBCheck = 0;
    let lastScrollAt = 0;
    let lastInnerW = window.innerWidth;
    let lastInnerH = window.innerHeight;
    let anchorGuardTimer = null;
    let savedOverflowAnchor = null;
    let ratioAnim = null;           // animação suave de correção de proporção
    let pendingActivation = false;  // esperando um instante para ver se o site faz o próprio mini player
    const styledRoots = new WeakSet();

    // Posição/tamanho atuais da miniatura (lembrados enquanto a página estiver aberta)
    let state = null; // { left, top, width, height, ratio }

    // CSS: o player usa variáveis (--us-l, --us-t, --us-w, --us-h) que o script atualiza
    const styleSheet = document.createElement('style');
    styleSheet.textContent = `
        .us-floating-player.us-floating-player {
            position: fixed !important;
            /* Sem isto, sites com "transition: all" no player/container fazem a
               caixa do vídeo animar atrás da barra ao arrastar/redimensionar. */
            transition: none !important;
            animation: none !important;
            overflow-anchor: none !important;
            left: var(--us-l) !important;
            top: var(--us-t) !important;
            right: auto !important;
            bottom: auto !important;
            width: var(--us-w) !important;
            height: var(--us-h) !important;
            max-width: none !important;
            max-height: none !important;
            min-width: 0 !important;
            min-height: 0 !important;
            z-index: ${CONFIG.zIndex} !important;
            box-shadow: 0 10px 30px rgba(0, 0, 0, 0.75) !important;
            border-radius: 0 0 8px 8px !important;
            overflow: hidden !important;
            background: #000 !important;
            margin: 0 !important;
            padding: 0 !important;
            transform: none !important;
        }
        .us-floating-player video,
        .us-floating-player iframe,
        .us-floating-player object,
        .us-floating-player embed {
            transition: none !important;
            animation: none !important;
            width: 100% !important;
            height: 100% !important;
            max-width: 100% !important;
            max-height: 100% !important;
            object-fit: contain !important;
        }
        .us-floating-player video,
        video.us-floating-player {
            object-view-box: var(--us-view, none) !important;
        }
        #us-floating-bar {
            position: fixed;
            height: ${CONFIG.barHeight}px;
            display: none;
            align-items: center;
            background: rgba(20, 20, 20, 0.9);
            border-radius: 8px 8px 0 0;
            z-index: ${CONFIG.zIndex};
            opacity: ${IS_TOUCH ? 0.92 : 0.45};
            transition: opacity 0.2s ease !important;
            animation: none !important;
            user-select: none;
            -webkit-user-select: none;
            font-family: Arial, sans-serif;
            color: #fff;
            font-size: ${IS_TOUCH ? 18 : 12}px;
            touch-action: none;
            overscroll-behavior: none;
        }
        #us-floating-bar:hover { opacity: 1; }
        #us-floating-bar > div {
            touch-action: none;
            height: 100%;
            display: flex;
            align-items: center;
            justify-content: center;
        }
        #us-bar-resize {
            width: ${CONFIG.btnWidth}px;
            cursor: nwse-resize;
        }
        #us-bar-drag {
            flex: 1;
            cursor: move;
        }
        #us-bar-close {
            width: ${CONFIG.btnWidth}px;
            cursor: pointer;
        }
        #us-bar-close:hover { background: #e50914; border-radius: 0 8px 0 0; }
        #us-bar-resize:hover { background: rgba(255,255,255,0.2); border-radius: 8px 0 0 0; }
    `;
    document.head.appendChild(styleSheet);

    // ---------- Posição e tamanho ----------

    // Mantém a miniatura inteira dentro da tela
    function clampState() {
        const maxW = window.innerWidth - 10;
        state.width = Math.max(CONFIG.minWidth, Math.min(state.width, maxW));
        const maxH = window.innerHeight - CONFIG.barHeight - 10;
        if (state.width / state.ratio > maxH) state.width = maxH * state.ratio;
        state.height = state.width / state.ratio;
        state.left = Math.max(0, Math.min(state.left, window.innerWidth - state.width));
        state.top = Math.max(CONFIG.barHeight, Math.min(state.top, window.innerHeight - state.height));
    }

    // Converte coordenadas da tela para coordenadas locais de um elemento cujo
    // position:fixed está preso a um ancestral com transform/filter/etc.
    // (o ancestral vira o "containing block": fixed passa a ser relativo a ele
    // e anda junto com a rolagem se não compensarmos o deslocamento dele).
    function localCoords(cb, left, top, width, height) {
        if (!cb) return { left, top, width, height };
        const r = cb.getBoundingClientRect();
        const cs = window.getComputedStyle(cb);
        const bl = parseFloat(cs.borderLeftWidth) || 0;
        const bt = parseFloat(cs.borderTopWidth) || 0;
        const sx = cb.offsetWidth ? (r.width / cb.offsetWidth) || 1 : 1;
        const sy = cb.offsetHeight ? (r.height / cb.offsetHeight) || 1 : 1;
        return {
            left: (left - r.left - bl * sx) / sx,
            top: (top - r.top - bt * sy) / sy,
            width: width / sx,
            height: height / sy
        };
    }

    const lastApplied = {};
    function setVar(el, name, value) {
        if (lastApplied[name] !== value) {
            lastApplied[name] = value;
            el.style.setProperty(name, value);
        }
    }
    // Propriedade inline com !important. Necessário porque a folha do script
    // perde para regras do site com especificidade maior (ex.: seletor com ID
    // do tipo "#player .tab-video iframe { width:100% !important; height:100% !important }"):
    // nesse caso o iframe flutuante virava do tamanho da tela inteira (retrato)
    // e o vídeo 16:9 lá dentro ganhava faixas pretas enormes em cima/embaixo.
    // Inline !important vence qualquer regra externa !important do autor.
    function setImportant(el, name, value) {
        const key = 'imp:' + name;
        if (lastApplied[key] !== value) {
            lastApplied[key] = value;
            el.style.setProperty(name, value, 'important');
        }
    }

    // Aplica a posição/tamanho no player e na barrinha
    function applyLayout() {
        if (!activeTarget || !state) return;
        clampState();
        const pc = localCoords(playerCB, state.left, state.top, state.width, state.height);
        setVar(activeTarget, '--us-l', pc.left + 'px');
        setVar(activeTarget, '--us-t', pc.top + 'px');
        setVar(activeTarget, '--us-w', pc.width + 'px');
        setVar(activeTarget, '--us-h', pc.height + 'px');
        const c = effectiveCrop(videoOf(activeTarget));
        setVar(activeTarget, '--us-view', c
            ? `inset(${c.t * 100}% ${c.r * 100}% ${c.b * 100}% ${c.l * 100}%)`
            : 'none');
        // Geometria também inline !important (ver setImportant): é isto que
        // garante o tamanho da miniatura mesmo contra CSS forte do site.
        setImportant(activeTarget, 'position', 'fixed');
        setImportant(activeTarget, 'left', pc.left + 'px');
        setImportant(activeTarget, 'top', pc.top + 'px');
        setImportant(activeTarget, 'right', 'auto');
        setImportant(activeTarget, 'bottom', 'auto');
        setImportant(activeTarget, 'width', pc.width + 'px');
        setImportant(activeTarget, 'height', pc.height + 'px');
        setImportant(activeTarget, 'min-width', '0');
        setImportant(activeTarget, 'min-height', '0');
        setImportant(activeTarget, 'max-width', 'none');
        setImportant(activeTarget, 'max-height', 'none');
        setImportant(activeTarget, 'margin', '0');
        setImportant(activeTarget, 'transform', 'none');
        setImportant(activeTarget, 'transition', 'none');
        setImportant(activeTarget, 'animation', 'none');
        setImportant(activeTarget, 'z-index', CONFIG.zIndex);
        const bc = localCoords(barCB, state.left, state.top - CONFIG.barHeight,
                               state.width, CONFIG.barHeight);
        bar.style.setProperty('position', 'fixed', 'important');
        bar.style.setProperty('left', bc.left + 'px', 'important');
        bar.style.setProperty('top', bc.top + 'px', 'important');
        bar.style.setProperty('width', bc.width + 'px', 'important');
        bar.style.setProperty('height', CONFIG.barHeight + 'px', 'important');
        bar.style.setProperty('z-index', CONFIG.zIndex, 'important');
        scheduleCompact();
    }

    // Ao redimensionar/mover, os controles acompanham no próximo frame
    // (antes só atualizavam no intervalo de 1,5s, com atraso visível).
    let compactQueued = false;
    function scheduleCompact() {
        if (compactQueued || !activeTarget) return;
        compactQueued = true;
        requestAnimationFrame(() => {
            compactQueued = false;
            if (!activeTarget) return;
            cleanAndCompact(activeTarget);
            postFloat(activeTarget, true);
        });
    }

    // Arrasto genérico com "pointer capture" (funciona mesmo sobre iframes).
    // pointermove é coalescido por requestAnimationFrame: mouses de alta taxa
    // disparam centenas de eventos/s e aplicar layout em todos só gera jank.
    function makeDraggable(handle, onStart, onMove) {
        handle.addEventListener('pointerdown', (e) => {
            if (e.button !== 0) return;
            e.preventDefault();
            handle.setPointerCapture(e.pointerId);
            const startX = e.clientX;
            const startY = e.clientY;
            const snapshot = onStart();
            isDragging = true;
            cancelRatioAnim();
            let pending = null;
            let rafId = 0;
            const flush = () => {
                rafId = 0;
                if (pending) {
                    onMove(snapshot, pending[0], pending[1]);
                    pending = null;
                }
            };
            const move = (ev) => {
                ev.preventDefault(); // arrastar a miniatura não rola a página junto
                pending = [ev.clientX - startX, ev.clientY - startY];
                if (!rafId) rafId = requestAnimationFrame(flush);
            };
            const up = (ev) => {
                if (rafId) cancelAnimationFrame(rafId);
                flush(); // posição final exata, sem esperar o próximo frame
                isDragging = false;
                try { handle.releasePointerCapture(ev.pointerId); } catch (_) {}
                handle.removeEventListener('pointermove', move);
                handle.removeEventListener('pointerup', up);
                handle.removeEventListener('pointercancel', up);
            };
            handle.addEventListener('pointermove', move);
            handle.addEventListener('pointerup', up);
            handle.addEventListener('pointercancel', up);
        });
    }

    // Cria a barrinha de controle (fica ACIMA do vídeo, sem cobrir os botões do player)
    function createBar() {
        if (bar) return;
        bar = document.createElement('div');
        bar.id = 'us-floating-bar';
        bar.innerHTML = `
            <div id="us-bar-resize" title="Arraste para redimensionar">⤡</div>
            <div id="us-bar-drag" title="Arraste para mover">⠿ mover</div>
            <div id="us-bar-close" title="Fechar miniatura">✕</div>
        `;
        document.body.appendChild(bar);

        // Fechar
        bar.querySelector('#us-bar-close').addEventListener('click', () => {
            isManuallyClosed = true;
            deactivateFloating();
        });

        // Mover
        makeDraggable(
            bar.querySelector('#us-bar-drag'),
            () => ({ left: state.left, top: state.top }),
            (snap, dx, dy) => {
                state.left = snap.left + dx;
                state.top = snap.top + dy;
                applyLayout();
            }
        );

        // Redimensionar (puxa pelo canto superior esquerdo; o canto inferior direito fica fixo)
        makeDraggable(
            bar.querySelector('#us-bar-resize'),
            () => ({ ...state }),
            (snap, dx) => {
                const newW = Math.max(CONFIG.minWidth, Math.min(snap.width - dx, window.innerWidth - 10));
                const newH = newW / snap.ratio;
                state.width = newW;
                state.height = newH;
                state.left = snap.left + snap.width - newW;
                state.top = snap.top + snap.height - newH;
                applyLayout();
            }
        );
    }

    // ---------- Detecção do player ----------

    // Palavras que indicam anúncio em id/class (com limite de palavra: não pega "download", "header"...)
    const AD_WORDS = /(^|[^a-z])(ad|ads|adv|advert|advertisement|adslot|adunit|banner|sponsor|sponsored|publicidade|propaganda|taboola|outbrain|teads|outstream|adsbygoogle)([^a-z]|$)/i;

    // Domínios de iframes que são anúncio
    const AD_HOSTS = ['doubleclick', 'googlesyndication', 'googleadservices', 'adnxs', 'adsystem',
        'amazon-adsystem', 'taboola', 'outbrain', 'teads', 'criteo', 'pubmatic', 'rubiconproject',
        'smartadserver', 'adform', 'moatads', 'imasdk', '2mdn', 'adsrvr', 'openx', 'connatix',
        'primis', 'spotx', 'springserve'];

    // Domínios de players de vídeo conhecidos
    const PLAYER_HOSTS = ['youtube.com', 'youtube-nocookie.com', 'youtu.be', 'vimeo.com', 'dailymotion.com',
        'jwplatform.com', 'jwplayer.com', 'twitch.tv', 'streamable.com', 'facebook.com/plugins/video',
        'wistia', 'vidyard', 'brightcove', 'mediadelivery.net'];

    // Iframes incorporados que NÃO são player de vídeo: mapa interativo
    // (localização de tribunal/empresa no rodapé da página), post de rede
    // social embutido na notícia (bônus ilustrativo, com legenda e UI da
    // rede) e tabela/gráfico interativo (Flourish, Datawrapper etc.).
    // Flutuar isso só atrapalha e ainda rouba o lugar do vídeo
    // principal da página.
    const NON_VIDEO_EMBED = /(google\.[a-z.]+\/maps|maps\.google|openstreetmap\.org\/export\/embed|mapbox\.com|bing\.com\/maps|instagram\.com\/(p|reel|tv)\/[^/]+\/embed|platform\.twitter\.com|twitter\.com\/widgets|x\.com\/widgets|facebook\.com\/plugins\/post|threads\.net\/@[^/]+\/post|flo\.uri\.sh|flourish\.studio|datawrapper|infogram\.com|public\.tableau\.com)/i;

    function attrText(el) {
        const cls = typeof el.className === 'string' ? el.className : '';
        return (el.id || '') + ' ' + cls;
    }

    // O elemento (ou algum pai próximo) parece ser um espaço de anúncio?
    function isAdContext(el) {
        let cur = el;
        for (let i = 0; i < 6 && cur && cur !== document.body; i++) {
            if (AD_WORDS.test(attrText(cur)) ||
                cur.hasAttribute('data-ad-slot') ||
                cur.hasAttribute('data-google-query-id')) return true;
            cur = cur.parentElement;
        }
        return false;
    }

    // Já está flutuando por conta do próprio site (anúncio sticky, player do site)?
    function hasFixedAncestor(el) {
        let cur = el;
        for (let i = 0; i < 5 && cur && cur !== document.body; i++) {
            if (window.getComputedStyle(cur).position === 'fixed') return true;
            cur = cur.parentElement;
        }
        return false;
    }

    // Dá uma nota ao elemento: quanto maior, mais provável de ser o vídeo principal
    function scoreMedia(el) {
        const rect = el.getBoundingClientRect();
        if (rect.width < CONFIG.minOriginalWidth || rect.height < 140) return -Infinity;

        const cs = window.getComputedStyle(el);
        if (cs.visibility === 'hidden' || cs.display === 'none' || parseFloat(cs.opacity) === 0) return -Infinity;
        if (hasFixedAncestor(el)) return -Infinity;

        // Tamanho: vídeo principal costuma ser o maior da página (até +60)
        let score = Math.min((rect.width * rect.height) / (400 * 225), 3) * 20;

        if (el.tagName === 'VIDEO') {
            const playing = !el.paused && !el.ended;
            const hasControls = el.controls ||
                !!el.closest('.jwplayer, .video-js, .plyr, .flowplayer, [class*="vjs"]');
            if (playing) score += 25;
            if (hasControls) score += 15;
            // Vídeo vazio (capa/poster ainda sem fonte, ex.: player da BBC
            // na home): não é um vídeo assistível, não flutua.
            if (!playing && el.readyState === 0 && !el.currentSrc &&
                !el.getAttribute('src') && !el.querySelector('source')) {
                score -= 60;
            }
            if (playing && !el.muted && el.volume > 0) score += 20;   // com som = raramente anúncio
            const dur = el.duration;
            if (dur === Infinity) score += 10;                        // transmissão ao vivo
            else if (isFinite(dur) && dur > 120) score += 25;         // vídeo longo
            else if (isFinite(dur) && dur <= 45) score -= 25;         // vídeo curto = típico de anúncio
            if (playing && el.loop) score -= 25;                      // anúncios tocam em loop
            if (playing && el.muted && !hasControls) score -= 20;     // mudo, sem controles, tocando sozinho
        } else if (el.tagName === 'IFRAME') {
            const src = (el.src || el.getAttribute('data-src') || '').toLowerCase();
            if (AD_HOSTS.some(h => src.includes(h))) return -Infinity;
            if (NON_VIDEO_EMBED.test(src)) return -Infinity;
            // Título do iframe denuncia mapa mesmo com src genérico
            // (ex.: "Localização do ... no Google Maps").
            const title = (el.getAttribute('title') || '').toLowerCase();
            if (/\b(mapa|maps|localiza[çc][ãa]o|location)\b/.test(title) &&
                !PLAYER_HOSTS.some(h => src.includes(h))) return -Infinity;
            if (PLAYER_HOSTS.some(h => src.includes(h))) score += 35;
            else if (/player|video|embed|stream/.test(src)) score += 10;
            if (el.hasAttribute('allowfullscreen')) score += 10;
            const ratio = rect.width / rect.height;
            // Formato de vídeo (16:9). Quadrado/retrato em iframe de host
            // desconhecido costuma ser post embutido, não player: penalidade
            // forte para o tamanho grande não ganhar sozinho do vídeo real.
            score += (ratio >= 1.5 && ratio <= 2.0) ? 10 : -35;
            // O agente dentro do iframe achou um vídeo de verdade lá
            // dentro: prova mais forte que host conhecido ou formato.
            // Sem isto, player de host desconhecido e proporção fora do
            // 16:9 (ex.: 375x181) ficava abaixo da nota mínima e nunca
            // flutuava.
            const fi = frameInfo.get(el);
            if (fi && fi.hasVideo) score += 50;
        } else {
            score += 10; // object/embed (players antigos)
        }

        if (isAdContext(el)) score -= 60;
        return score;
    }

    // Sobe do <video> até o pai que acompanha o tamanho dele (mantém os controles do player,
    // mas não pega blocos grandes cheios de margem)
    function getBestContainer(el) {
        if (el.tagName !== 'VIDEO') return el;
        const r = el.getBoundingClientRect();
        let best = el;
        for (let i = 0; i < 6; i++) {
            // Atravessa shadow roots: players como o da BBC (smp-toucan-player)
            // têm o <video> num shadow root e os controles em outro; parar no
            // vídeo fazia a miniatura flutuar sem controle nenhum.
            const p = parentOrHost(best);
            if (!p || p === document.body || p === document.documentElement) break;
            const pr = p.getBoundingClientRect();
            if (pr.width > r.width * 1.1 + 10 || pr.height > r.height * 1.25 + 40) break;
            if (pr.width < r.width * 0.9 || pr.height < r.height * 0.9) break; // pai colapsado (ex: display: contents)
            best = p;
        }
        return best;
    }

    function videoOf(target) {
        if (!target) return null;
        if (target.tagName === 'VIDEO') return target;
        return collectMedia(target, []).find(m => m.tagName === 'VIDEO') || null;
    }

    // ---------- Corte automático das bordas pretas ----------

    // Corte atual do vídeo (frações 0-1 de cada lado) ou null se não há o que cortar
    function effectiveCrop(v) {
        if (!AUTOCROP.enabled || !SUPPORTS_VIEWBOX || !v) return null;
        const d = cropData.get(v);
        if (!d || d.samples === 0) return null;
        if (Math.max(d.l, d.t, d.r, d.b) < AUTOCROP.minCut) return null;
        return d;
    }

    // Analisa um quadro: acha a cor dominante da moldura e quanto dela se estende para dentro.
    // Retorna { l, t, r, b } (frações), null (quadro todo da mesma cor: ignorar) ou 'blocked'.
    function analyzeFrame(video) {
        const vw = video.videoWidth, vh = video.videoHeight;
        const W = 160, H = Math.max(16, Math.round(W * vh / vw));
        probeCanvas.width = W;
        probeCanvas.height = H;
        let data;
        try {
            probeCtx.drawImage(video, 0, 0, W, H);
            data = probeCtx.getImageData(0, 0, W, H).data;
        } catch (e) {
            return 'blocked'; // vídeo de outro domínio sem CORS: o navegador não deixa ler os pixels
        }

        // 1) Cor dominante na moldura externa (2px de espessura)
        const buckets = new Map();
        const ringPixel = (x, y) => {
            const i = (y * W + x) * 4;
            const r = data[i], g = data[i + 1], b = data[i + 2];
            const key = (r >> 4) * 256 + (g >> 4) * 16 + (b >> 4);
            const e = buckets.get(key) || { n: 0, r: 0, g: 0, b: 0 };
            e.n++; e.r += r; e.g += g; e.b += b;
            buckets.set(key, e);
        };
        for (let y = 0; y < H; y++) {
            for (let x = 0; x < W; x++) {
                if (x < 2 || y < 2 || x >= W - 2 || y >= H - 2) ringPixel(x, y);
            }
        }
        let top1 = null;
        buckets.forEach(e => { if (!top1 || e.n > top1.n) top1 = e; });
        const bgR = top1.r / top1.n, bgG = top1.g / top1.n, bgB = top1.b / top1.n;

        const zero = { l: 0, t: 0, r: 0, b: 0 };
        const brightness = 0.299 * bgR + 0.587 * bgG + 0.114 * bgB;
        if (AUTOCROP.onlyDark && brightness > AUTOCROP.darkMax) return zero;

        // 2) Varre de cada lado para dentro enquanto a linha/coluna for da cor do fundo
        const isBg = (x, y) => {
            const i = (y * W + x) * 4;
            return Math.abs(data[i] - bgR) + Math.abs(data[i + 1] - bgG) + Math.abs(data[i + 2] - bgB) <= AUTOCROP.tolerance;
        };
        const rowIsBg = y => {
            let n = 0;
            for (let x = 0; x < W; x++) if (isBg(x, y)) n++;
            return n >= W * AUTOCROP.fill;
        };
        let top = 0;
        while (top < H && rowIsBg(top)) top++;
        if (top >= H) return null; // quadro inteiro da cor do fundo (ex: fade/tela preta)
        let bottom = 0;
        while (bottom < H - top - 1 && rowIsBg(H - 1 - bottom)) bottom++;

        const colIsBg = x => {
            let n = 0;
            const rows = H - top - bottom;
            for (let y = top; y < H - bottom; y++) if (isBg(x, y)) n++;
            return n >= rows * AUTOCROP.fill;
        };
        let left = 0;
        while (left < W && colIsBg(left)) left++;
        let right = 0;
        while (right < W - left - 1 && colIsBg(W - 1 - right)) right++;

        // folga de 1px (antialias/compressão na borda)
        top = Math.max(0, top - 1); bottom = Math.max(0, bottom - 1);
        left = Math.max(0, left - 1); right = Math.max(0, right - 1);

        const res = { l: left / W, t: top / H, r: right / W, b: bottom / H };
        // Segurança: nunca deixar menos da metade do quadro
        if (1 - res.l - res.r < 0.5 || 1 - res.t - res.b < 0.5) return zero;
        return res;
    }

    // Analisa um quadro do vídeo e junta ao resultado anterior (união = corte conservador).
    // Retorna true se o corte mudou.
    function sampleCrop(v) {
        if (!AUTOCROP.enabled || !SUPPORTS_VIEWBOX) return false;
        if (!v || v.readyState < 2 || !v.videoWidth || !v.videoHeight) return false;

        let d = cropData.get(v);
        if (!d) {
            d = { l: 0, t: 0, r: 0, b: 0, samples: 0, blocked: false, lastTime: -1 };
            cropData.set(v, d);
        }
        if (d.blocked || d.samples >= AUTOCROP.maxSamples) return false;
        if (v.currentTime === d.lastTime) return false; // mesmo quadro de antes (pausado)
        d.lastTime = v.currentTime;

        const res = analyzeFrame(v);
        if (res === 'blocked') {
            d.blocked = true;
            if (DEBUG) console.log('[Player Flutuante] corte automático indisponível (vídeo bloqueado por CORS):', v);
            return false;
        }
        if (!res) return false;

        if (d.samples === 0) {
            Object.assign(d, res);
        } else {
            d.l = Math.min(d.l, res.l); d.t = Math.min(d.t, res.t);
            d.r = Math.min(d.r, res.r); d.b = Math.min(d.b, res.b);
        }
        d.samples++;
        if (DEBUG) console.log('[Player Flutuante] corte', d.samples, {
            l: d.l.toFixed(3), t: d.t.toFixed(3), r: d.r.toFixed(3), b: d.b.toFixed(3) });
        return true;
    }

    function autoCropSample() {
        const v = videoOf(activeTarget || mediaCache);
        if (sampleCrop(v) && activeTarget) applyLayout();
    }

    // Proporção da imagem do vídeo já sem as bordas cortadas (sem limites)
    function pictureRatio(v) {
        const c = effectiveCrop(v);
        const w = v.videoWidth * (c ? 1 - c.l - c.r : 1);
        const h = v.videoHeight * (c ? 1 - c.t - c.b : 1);
        return w / h;
    }

    // ---------- Limpeza de botões extras sobre o vídeo ----------
    // Muitos sites colocam botões próprios dentro da caixa do player
    // (denunciar, compartilhar, baixar, logo, anúncio...). Eles não somem
    // como os controles do player e, na miniatura, um botão de tamanho fixo
    // pode tampar boa parte do vídeo. Enquanto flutua, escondemos esses
    // extras (só na miniatura; restaura ao voltar) e preservamos os
    // controles de verdade (play, volume, tela cheia, legendas etc.).
    function elementLabel(el) {
        return ((el.textContent || '').slice(0, 120) + ' ' +
                (el.getAttribute && (el.getAttribute('aria-label') || '')) + ' ' +
                (el.getAttribute && (el.getAttribute('title') || '')) + ' ' +
                attrText(el) + ' ' +
                (el.getAttribute && (el.getAttribute('href') || ''))).trim();
    }
    function overlaps(a, b) {
        const x = Math.max(0, Math.min(a.right, b.right) - Math.max(a.left, b.left));
        const y = Math.max(0, Math.min(a.bottom, b.bottom) - Math.max(a.top, b.top));
        return x * y;
    }
    // root: onde procurar (documento do iframe ou container na página).
    // areaRect: retângulo do vídeo/miniatura que os extras estão tampando.
    function hideExtraButtons(root, areaRect) {
        if (!root || !areaRect || areaRect.width < 50 || areaRect.height < 50) return 0;
        let hidden = 0;
        const candidates = root.querySelectorAll(
            'button, a, [role="button"], input[type="button"], [onclick], ' +
            '[class*="btn"], [class*="button"]');
        candidates.forEach(el => {
            if (hiddenExtras.has(el)) return;
            if (el.querySelector && el.querySelector('video, iframe, button, a, [role="button"]')) return;
            const r = el.getBoundingClientRect();
            if (r.width < 8 || r.height < 8) return;
            const cs = window.getComputedStyle(el);
            if (cs.display === 'none' || cs.visibility === 'hidden' || parseFloat(cs.opacity) === 0) return;
            const overlap = overlaps(r, areaRect);
            if (overlap < r.width * r.height * 0.5) return; // não está sobre o vídeo
            const label = elementLabel(el);
            // "Pular anúncio/abertura" é útil mesmo na miniatura: preserva.
            if (/(pular|skip)/i.test(label)) return;
            const isExtra = EXTRA_WORDS.test(label);
            const isControl = CONTROL_WORDS.test(label);
            const areaShare = overlap / (areaRect.width * areaRect.height);
            // Esconde se é extra conhecido, ou se é um botão grande tampando a
            // miniatura sem ser controle do player (ex.: ~40% da área).
            if (!isExtra && (isControl || areaShare < 0.10)) return;
            if (isControl && !isExtra && areaShare < 0.25) return;
            hiddenExtras.set(el, el.getAttribute('style') || '');
            el.style.setProperty('display', 'none', 'important');
            el.style.setProperty('visibility', 'hidden', 'important');
            hidden++;
            if (DEBUG) console.log('[Player Flutuante] botão extra escondido:', label.slice(0, 80), el);
        });
        // Overlays não clicáveis (logo/marca d'água/anúncio) sobre o vídeo
        root.querySelectorAll('div, span, img, a').forEach(el => {
            if (hiddenExtras.has(el)) return;
            if (el.querySelector && el.querySelector('video, iframe, button')) return;
            const label = attrText(el);
            const text = (el.textContent || '').trim();
            const isDomainMark = /^[a-z0-9-]+\.(org|com|net|io|biz|tv|me)(\.[a-z]{2})?$/i.test(text);
            if (!isDomainMark &&
                !/(watermark|logo|anunci|advert|sponsor|publicidade|propaganda|promo)/i.test(label)) return;
            const r = el.getBoundingClientRect();
            if (r.width < 8 || r.height < 8) return;
            if (overlaps(r, areaRect) < r.width * r.height * 0.5) return;
            hiddenExtras.set(el, el.getAttribute('style') || '');
            el.style.setProperty('display', 'none', 'important');
            hidden++;
        });
        return hidden;
    }
    function restoreExtraButtons() {
        hiddenExtras.forEach((style, el) => {
            if (style) el.setAttribute('style', style);
            else el.removeAttribute('style');
        });
        hiddenExtras.clear();
        restoreCompactControls();
    }

    // ---------- Controles compactos na miniatura ----------
    // Os botões/barra de progresso vêm do servidor do player, mas quem
    // desenha é o navegador: o userscript roda dentro do iframe e pode
    // sobrescrever o CSS localmente enquanto flutua. Sem isto, os controles
    // ficam no tamanho padrão (pensado p/ player grande) e tampam a
    // miniatura. Exceção: controles nativos do <video controls> vivem num
    // Shadow DOM fechado do navegador e não dá pra redimensionar por CSS.
    function controlScale(areaWidth) {
        // 244px (celular) -> 0.62 | 360px -> 0.75 | 480px+ -> 1 (sem mexer)
        return Math.max(0.62, Math.min(1, areaWidth / 480));
    }
    function scaleElement(el, factor, areaRect, isBar) {
        let rec = scaledControls.get(el);
        if (!rec) {
            const cs = window.getComputedStyle(el);
            const r = el.getBoundingClientRect();
            rec = {
                style: el.getAttribute('style') || '',
                w: r.width, h: r.height,
                font: parseFloat(cs.fontSize) || 0,
                pad: [cs.paddingTop, cs.paddingRight, cs.paddingBottom, cs.paddingLeft]
                    .map(v => parseFloat(v) || 0),
                mar: [cs.marginTop, cs.marginRight, cs.marginBottom, cs.marginLeft]
                    .map(v => parseFloat(v) || 0),
                pos: cs.position,
                // Botão centralizado (play grande): o offset é 50% e não
                // pode encolher como px, senão sai do centro.
                centered: Math.abs((r.left + r.right) / 2 - (areaRect.left + areaRect.right) / 2) < areaRect.width * 0.08 &&
                          Math.abs((r.top + r.bottom) / 2 - (areaRect.top + areaRect.bottom) / 2) < areaRect.height * 0.12,
                off: [cs.left, cs.top, cs.right, cs.bottom]
                    .map(v => (v === 'auto' ? null : parseFloat(v)))
            };
            scaledControls.set(el, rec);
        }
        const set = (prop, px) => {
            if (px > 0) el.style.setProperty(prop, Math.max(1, px * factor) + 'px', 'important');
        };
        // Barra de progresso/controle ocupa a largura toda: só afina a altura.
        if (!isBar && rec.w < areaRect.width * 0.5) {
            set('width', rec.w);
            set('min-width', rec.w);
        }
        set('height', rec.h);
        set('min-height', rec.h);
        set('font-size', rec.font);
        set('padding-top', rec.pad[0]);
        set('padding-right', rec.pad[1]);
        set('padding-bottom', rec.pad[2]);
        set('padding-left', rec.pad[3]);
        // Margem negativa centraliza botão grande (play central): encolhe
        // junto, senão o botão menor sai do centro.
        if (rec.mar) {
            ['margin-top', 'margin-right', 'margin-bottom', 'margin-left'].forEach((p, i) => {
                if (rec.mar[i]) el.style.setProperty(p, (rec.mar[i] * factor) + 'px', 'important');
            });
        }
        if (rec.centered && (rec.pos === 'absolute' || rec.pos === 'fixed')) {
            el.style.setProperty('left', `calc(50% - ${rec.w * factor / 2}px)`, 'important');
            el.style.setProperty('top', `calc(50% - ${rec.h * factor / 2}px)`, 'important');
            el.style.setProperty('right', 'auto', 'important');
            el.style.setProperty('bottom', 'auto', 'important');
            ['margin-top', 'margin-right', 'margin-bottom', 'margin-left'].forEach(p =>
                el.style.setProperty(p, '0px', 'important'));
        }
        // Offsets também encolhem, senão o botão encolhido fica na posição
        // do player grande (cortado na borda / barra no meio da miniatura).
        if (!rec.centered && rec.off && (rec.pos === 'absolute' || rec.pos === 'fixed')) {
            // Só escala o lado da âncora (o offset menor): escalar top E
            // bottom de uma barra ancorada embaixo a descola do fundo.
            const [l, t, r, b] = rec.off;
            const setOff = (prop, v) => {
                if (v !== null && !isNaN(v)) {
                    el.style.setProperty(prop, (v * factor) + 'px', 'important');
                }
            };
            if (l !== null && r !== null && Math.abs(l - r) > 2) {
                if (l < r) { setOff('left', l); el.style.setProperty('right', 'auto', 'important'); }
                else { setOff('right', r); el.style.setProperty('left', 'auto', 'important'); }
            } else { setOff('left', l); setOff('right', r); }
            if (t !== null && b !== null && Math.abs(t - b) > 2) {
                if (t < b) { setOff('top', t); el.style.setProperty('bottom', 'auto', 'important'); }
                else { setOff('bottom', b); el.style.setProperty('top', 'auto', 'important'); }
            } else { setOff('top', t); setOff('bottom', b); }
        }
        el.querySelectorAll && el.querySelectorAll('svg, img').forEach(icon => {
            let irec = scaledControls.get(icon);
            if (!irec) {
                const ir = icon.getBoundingClientRect();
                irec = { style: icon.getAttribute('style') || '', w: ir.width, h: ir.height,
                         font: 0, pad: [0, 0, 0, 0] };
                scaledControls.set(icon, irec);
            }
            if (irec.w > 0) icon.style.setProperty('width', Math.max(1, irec.w * factor) + 'px', 'important');
            if (irec.h > 0) icon.style.setProperty('height', Math.max(1, irec.h * factor) + 'px', 'important');
        });
    }
    // Escala o overlay inteiro do player (botões + progresso + posições)
    // com transform: tudo encolhe proporcionalmente, sem cortar nas bordas
    // nem deixar a barra de progresso no meio da miniatura — que é o que
    // acontece ao encolher cada botão isolado mantendo os offsets originais.
    function scaleOverlays(root, areaRect, factor) {
        const candidates = [];
        // div/section e também web components de controles (ex.:
        // <smp-video-layout part="controls"> da BBC), que são o overlay
        // inteiro do player mas não são div.
        root.querySelectorAll('div, section, [part]').forEach(el => {
            if (el.querySelector('video, iframe')) return;
            if (collectMedia(el, []).length) return;
            const rec = scaledOverlays.get(el);
            if (rec) { // já escalado: mantém (geometria atual é a visual)
                candidates.push({ el, r: { width: rec.w, height: rec.h }, full: rec.full,
                                  topBar: rec.topBar, controlCount: 999 });
                return;
            }
            const r = rec ? { width: rec.w, height: rec.h,
                              left: areaRect.left, top: areaRect.top,
                              right: areaRect.left + rec.w, bottom: areaRect.top + rec.h }
                          : el.getBoundingClientRect();
            if (r.width < areaRect.width * 0.8) return;
            const full = r.height >= areaRect.height * 0.8;
            const bottomBar = !full && r.height <= areaRect.height * 0.65 &&
                Math.abs(r.bottom - areaRect.bottom) < areaRect.height * 0.25;
            // Barra superior (ex.: .ytp-chrome-top do embed do YouTube, com
            // legendas/configurações): mesma lógica da inferior, ancorada
            // no topo. Sem isto só a barra de baixo encolhia.
            const topBar = !full && !bottomBar && r.height <= areaRect.height * 0.65 &&
                Math.abs(r.top - areaRect.top) < areaRect.height * 0.25;
            if (!full && !bottomBar && !topBar) return;
            if (overlaps(r, areaRect) < r.width * r.height * 0.5) return;
            const controlSel =
                'button, [role="button"], [class*="btn"], [class*="button"], ' +
                '[class*="icon"], [class*="control"], [aria-label], ' +
                '[class*="progress"], [class*="seek"], [class*="slider"], input[type="range"]';
            let controlCount = el.querySelectorAll(controlSel).length;
            if (el.shadowRoot) {
                collectRoots(el).forEach(r2 => {
                    if (r2 !== el) controlCount += r2.querySelectorAll(controlSel).length;
                });
            }
            if (controlCount < 2) return;
            candidates.push({ el, r, full, topBar, controlCount });
        });
        // Overlay de tela cheia (ex.: .jw-controls, com ícones centrais +
        // barra inferior) tem prioridade sobre a barra interna sozinha:
        // escalar só a barra deixava ícones centrais e progresso fora.
        const fulls = candidates.filter(c => c.full);
        // Entre overlays de tela cheia aninhados, o que contém mais
        // controles (ex.: .jw-controls, não só a área dos ícones centrais).
        const chosen = fulls.length
            ? [fulls.slice().sort((a, b) =>
                (b.controlCount || 0) - (a.controlCount || 0))[0]]
            : candidates.filter(c =>
                !candidates.some(o => o !== c && c.el.contains(o.el)));
        // Overlay que deixou de ser o escolhido: desfaz p/ não somar escalas.
        scaledOverlays.forEach((rec, el) => {
            // Só desfaz overlays desta raiz (controles podem estar em
            // shadow roots diferentes do mesmo player).
            if (el.getRootNode() === root && !chosen.some(c => c.el === el)) {
                if (rec.style) el.setAttribute('style', rec.style);
                else el.removeAttribute('style');
                scaledOverlays.delete(el);
            }
        });
        chosen.forEach(({ el, r, full, topBar }) => {
            let rec = scaledOverlays.get(el);
            if (!rec) {
                rec = { style: el.getAttribute('style') || '',
                        w: r.width, h: r.height, full, topBar: !!topBar,
                        wRatio: r.width / areaRect.width,
                        leftOff: r.left - areaRect.left,
                        topOff: r.top - areaRect.top,
                        bottomOff: areaRect.bottom - r.bottom };
                scaledOverlays.set(el, rec);
            }
            // Recalcula a partir do tamanho ATUAL da miniatura (não do
            // tamanho de quando flutuou): redimensionar atualiza na hora.
            const layoutW = areaRect.width * rec.wRatio / factor;
            const layoutH = rec.full ? areaRect.height / factor : rec.h;
            el.style.setProperty('box-sizing', 'border-box', 'important');
            el.style.setProperty('width', layoutW + 'px', 'important');
            el.style.setProperty('height', layoutH + 'px', 'important');
            // Âncora explícita: overlay ancorado embaixo (ex.: .media-control
            // do Clappr/G1) crescia para cima ao aumentar a altura de layout
            // e a barra de progresso ia parar no topo da miniatura.
            if (rec.full || rec.topBar) {
                el.style.setProperty('left', rec.leftOff + 'px', 'important');
                el.style.setProperty('top', rec.topOff + 'px', 'important');
                el.style.setProperty('right', 'auto', 'important');
                el.style.setProperty('bottom', 'auto', 'important');
            } else {
                el.style.setProperty('left', rec.leftOff + 'px', 'important');
                el.style.setProperty('bottom', rec.bottomOff + 'px', 'important');
                el.style.setProperty('right', 'auto', 'important');
                el.style.setProperty('top', 'auto', 'important');
            }
            el.style.setProperty('transform', `scale(${factor})`, 'important');
            el.style.setProperty('transform-origin',
                (rec.full || rec.topBar) ? '0 0' : '0 100%', 'important');
        });
        return chosen.length;
    }
    function compactControls(root, areaRect) {
        if (!root || !areaRect || areaRect.width < 50) return 0;
        // Overlay inteiro já escalado numa raiz ancestral (ex.: o
        // <smp-video-layout> da BBC): não encolher os botões de novo
        // dentro do shadow root dele, senão desproporciona tudo.
        for (const el of scaledOverlays.keys()) {
            if (el.getRootNode() !== root &&
                overlaps(el.getBoundingClientRect(), areaRect) >
                    areaRect.width * areaRect.height * 0.8) return 1;
        }
        const factor = controlScale(areaRect.width);
        if (factor >= 0.99) { restoreCompactControls(); return 0; }
        // Overlay inteiro primeiro: se achou, ele já resolve botões, barra
        // de progresso e posições de uma vez.
        // Desfaz escala individual anterior p/ não somar com a do overlay.
        if (scaledControls.size && scaledOverlays.size === 0) {
            scaledControls.forEach((rec, el) => {
                if (rec.style) el.setAttribute('style', rec.style);
                else el.removeAttribute('style');
            });
            scaledControls.clear();
        }
        if (scaleOverlays(root, areaRect, factor) > 0) {
            // Botões avulsos fora do overlay escalado (ex.: o play central
            // grande do embed) ainda encolhem individualmente; os de dentro
            // do overlay já encolheram com ele e ficam de fora.
            root.querySelectorAll('button, [role="button"]').forEach(el => {
                if (hiddenExtras.has(el)) return;
                for (const ov of scaledOverlays.keys()) {
                    if (ov === el || ov.contains(el)) return;
                }
                const r = el.getBoundingClientRect();
                if (r.width < 24 || r.height < 24 || r.width > 160 || r.height > 160) return;
                if (overlaps(r, areaRect) < r.width * r.height * 0.5) return;
                const label = elementLabel(el);
                if (!CONTROL_WORDS.test(label) || EXTRA_WORDS.test(label)) return;
                scaleElement(el, factor, areaRect, false);
            });
            return 1;
        }
        let n = 0;
        const bars = root.querySelectorAll(
            '.vjs-control-bar, .jw-controlbar, .plyr__controls, .fp-controls, ' +
            '.clappr-controls, .media-control, [class*="control-bar"], ' +
            '[class*="controlbar"], [class*="controls"], [class*="toolbar"]');
        const barSet = new Set(bars);
        bars.forEach(bar => {
            const r = bar.getBoundingClientRect();
            if (r.width < 30 || r.height < 8 || r.height > areaRect.height * 0.6) return;
            if (overlaps(r, areaRect) < r.width * r.height * 0.3) return;
            scaleElement(bar, factor, areaRect, true);
            n++;
        });
        root.querySelectorAll('button, [role="button"], input[type="range"]').forEach(el => {
            if (hiddenExtras.has(el)) return;
            const r = scaledControls.has(el)
                ? { width: scaledControls.get(el).w, height: scaledControls.get(el).h,
                    left: areaRect.left, top: areaRect.top,
                    right: areaRect.left + scaledControls.get(el).w,
                    bottom: areaRect.top + scaledControls.get(el).h }
                : el.getBoundingClientRect();
            if (r.width < 8 || r.height < 8 || r.width > 160 || r.height > 160) return;
            const inBar = [...barSet].some(bar => bar.contains(el));
            const label = elementLabel(el);
            if (!inBar && !CONTROL_WORDS.test(label)) return;
            if (EXTRA_WORDS.test(label)) return;
            scaleElement(el, factor, areaRect, el.type === 'range');
            n++;
        });
        // Barra de progresso avulsa (fora de barra de controles conhecida)
        root.querySelectorAll('[class*="progress"], [class*="seek"], [class*="timeline"], [class*="scrub"]').forEach(el => {
            if (el.querySelector && el.querySelector('video, iframe')) return;
            const r = el.getBoundingClientRect();
            if (r.width < 40 || r.height < 3 || r.height > areaRect.height * 0.4) return;
            if (overlaps(r, areaRect) < r.width * r.height * 0.3) return;
            scaleElement(el, factor, areaRect, true);
            n++;
        });
        return n;
    }
    function restoreCompactControls() {
        scaledControls.forEach((rec, el) => {
            if (rec.style) el.setAttribute('style', rec.style);
            else el.removeAttribute('style');
        });
        scaledControls.clear();
        scaledOverlays.forEach((rec, el) => {
            if (rec.style) el.setAttribute('style', rec.style);
            else el.removeAttribute('style');
        });
        scaledOverlays.clear();
    }

    // ---------- Agente dentro de iframes ----------
    // Mede o vídeo do iframe, corta as bordas pretas (quando a miniatura está ativa) e informa a
    // proporção real para a página principal, que é quem controla o tamanho da miniatura.
    function runFrameAgent() {
        let floating = false;
        // Proporção do painel do player quando ele NÃO acompanha o tamanho
        // do iframe (ex.: PoWa/Arc com vídeo vertical: painel fixo 16:9 no
        // topo). Sem isto, a página de fora dimensiona a miniatura pela
        // proporção intrínseca do vídeo (vertical), o painel continua
        // 16:9 no topo e o resto da miniatura vira faixa preta gigante.
        let paneRatio = null;

        function mainVideo() {
            let best = null, bestArea = 200 * 110;
            collectMedia(document, []).forEach(e => {
                if (e.tagName !== 'VIDEO' || !e.videoWidth) return;
                const r = e.getBoundingClientRect();
                if (r.width * r.height > bestArea) { bestArea = r.width * r.height; best = e; }
            });
            return best;
        }

        function post(msg) {
            try { window.parent.postMessage(Object.assign({ __usfp: 1 }, msg), '*'); } catch (e) {}
        }

        function tick() {
            const v = mainVideo();
            // Botões extras do site dentro do iframe (denunciar etc.): somem
            // só enquanto a miniatura está ativa; voltam ao restaurar.
            if (floating) {
                const area = v ? v.getBoundingClientRect()
                    : { left: 0, top: 0, right: innerWidth, bottom: innerHeight,
                        width: innerWidth, height: innerHeight };
                hideExtraButtons(document, area);
                compactControls(document, area);
            } else {
                restoreExtraButtons();
            }
            if (!v) return;
            sampleCrop(v);
            const c = effectiveCrop(v);
            if (floating && c) {
                v.style.setProperty('object-view-box',
                    `inset(${c.t * 100}% ${c.r * 100}% ${c.b * 100}% ${c.l * 100}%)`, 'important');
                v.__usfpApplied = true;
            } else if (v.__usfpApplied) {
                v.style.removeProperty('object-view-box');
                v.__usfpApplied = false;
            }
            // Se flutuando o elemento do vídeo não preenche o iframe, o
            // painel do player tem proporção própria: é ela que a
            // miniatura deve ter. Trava (latch) até restaurar, senão ao
            // voltar ao tamanho do painel o vídeo preenche de novo e a
            // proporção intrínseca faria a miniatura oscilar.
            if (floating) {
                const vr = v.getBoundingClientRect();
                if (vr.width > 50 && vr.height > 50 &&
                    (vr.height < innerHeight * 0.85 || vr.width < innerWidth * 0.85)) {
                    paneRatio = vr.width / vr.height;
                }
            } else {
                paneRatio = null;
            }
            const ratio = paneRatio || pictureRatio(v);
            if (DEBUG) console.log('[Player Flutuante/frame] proporção', ratio.toFixed(3), 'flutuando:', floating, v);
            post({ type: 'info', ratio, hasVideo: true });
        }

        window.addEventListener('message', (e) => {
            const d = e.data;
            if (!d || d.__usfp !== 1) return;
            if (e.source === window.parent && d.type === 'float') {
                floating = !!d.on;
                // repassa para iframes aninhados
                collectMedia(document, []).forEach(el => {
                    if (el.tagName !== 'IFRAME') return;
                    try { el.contentWindow.postMessage({ __usfp: 1, type: 'float', on: floating }, '*'); } catch (_) {}
                });
                tick();
            } else if (e.source !== window.parent && d.type === 'info' && typeof d.ratio === 'number' && !mainVideo()) {
                post({ type: 'info', ratio: d.ratio, hasVideo: !!d.hasVideo }); // iframe aninhado: repassa para cima
            }
        });
        document.addEventListener('loadedmetadata', tick, true);
        document.addEventListener('playing', tick, true);
        // Redimensionar a miniatura muda o viewport deste iframe: atualiza
        // os controles no mesmo frame, sem esperar o intervalo.
        let tickQueued = false;
        const queueTick = () => {
            if (tickQueued) return;
            tickQueued = true;
            requestAnimationFrame(() => { tickQueued = false; tick(); });
        };
        window.addEventListener('resize', queueTick);
        if (window.ResizeObserver && document.documentElement) {
            new ResizeObserver(queueTick).observe(document.documentElement);
        }
        // Player que recria os controles (troca de episódio, anúncio etc.):
        // revarre logo depois, em vez de só no intervalo.
        let mutTimer = null;
        if (window.MutationObserver && document.body) {
            new MutationObserver(() => {
                if (!floating) return;
                clearTimeout(mutTimer);
                mutTimer = setTimeout(tick, 250);
            }).observe(document.body, { childList: true, subtree: true });
        }
        setInterval(tick, 600);
        tick();
    }

    function postFloat(el, on) {
        if (!el) return;
        const frames = el.tagName === 'IFRAME' ? [el]
            : [...el.querySelectorAll('iframe')];
        frames.forEach(f => {
            try { f.contentWindow.postMessage({ __usfp: 1, type: 'float', on }, '*'); } catch (e) {}
        });
    }

    // Proporção real do vídeo (já sem as faixas pretas, se o corte automático achou alguma)
    function getRatio(target) {
        if (target.tagName === 'IFRAME') {
            const fi = frameInfo.get(target);
            if (fi) return Math.max(0.56, Math.min(2.4, fi.ratio));
        }
        const v = videoOf(target);
        if (v && v.videoWidth > 0 && v.videoHeight > 0) {
            // Painel fixo que não acompanha a miniatura (vídeo vertical em
            // painel 16:9): vale a proporção do elemento, não a intrínseca.
            const vr = v.getBoundingClientRect();
            const tr = target.getBoundingClientRect();
            if (activeTarget === target && vr.width > 50 && vr.height > 50 &&
                (vr.height < tr.height * 0.85 || vr.width < tr.width * 0.85)) {
                return Math.max(0.56, Math.min(2.4, vr.width / vr.height));
            }
            return Math.max(0.56, Math.min(2.4, pictureRatio(v)));
        }
        const r = target.getBoundingClientRect();
        const ratio = r.width / r.height;
        return (ratio >= 1.25 && ratio <= 2.4) ? ratio : 16 / 9;
    }

    function cancelRatioAnim() {
        if (ratioAnim) {
            cancelAnimationFrame(ratioAnim);
            ratioAnim = null;
        }
    }

    // Se o vídeo carregou depois e a proporção mudou (ex.: o corte automático
    // achou as bordas pretas), corrige deslizando em ~240ms em vez de dar um
    // salto seco de dezenas de px. Ancora a borda mais perto: embaixo mantém
    // a base, em cima mantém o topo.
    function refreshRatio() {
        if (!activeTarget || !state || isDragging) return;
        const r = getRatio(activeTarget);
        if (Math.abs(r - state.ratio) / state.ratio <= 0.02) return;
        cancelRatioAnim();
        const fromRatio = state.ratio;
        const anchorBottom = state.top >= window.innerHeight / 2;
        const bottom = state.top + state.height;
        const top0 = state.top;
        const t0 = performance.now();
        const DURATION = 240;
        const step = (now) => {
            if (!activeTarget || !state) { ratioAnim = null; return; }
            const k = Math.min(1, (now - t0) / DURATION);
            const e = 1 - Math.pow(1 - k, 3);
            state.ratio = fromRatio + (r - fromRatio) * e;
            state.height = state.width / state.ratio;
            state.top = anchorBottom ? bottom - state.height : top0;
            applyLayout();
            ratioAnim = k < 1 ? requestAnimationFrame(step) : null;
        };
        ratioAnim = requestAnimationFrame(step);
    }

    // Sobe um nível, atravessando shadow roots
    function parentOrHost(el) {
        return el.parentElement || (el.parentNode && el.parentNode.host) || null;
    }

    // Reúne vídeos/iframes da página, inclusive dentro de shadow roots abertos
    function collectMedia(root, out) {
        // O próprio elemento pode ser o host do shadow DOM que contém o
        // vídeo (ex.: .powa-shadow do player Arc/Estadão): sem isto ele
        // era tratado como overlay de controles e escalado inteiro,
        // vídeo junto, deixando faixa preta na miniatura.
        if (root.shadowRoot) collectMedia(root.shadowRoot, out);
        root.querySelectorAll('video, iframe, object, embed').forEach(e => out.push(e));
        root.querySelectorAll('*').forEach(e => {
            if (e.shadowRoot) collectMedia(e.shadowRoot, out);
        });
        return out;
    }

    // Raízes pesquisáveis do alvo: ele próprio + shadow roots internos
    // (controles de players em web components moram lá dentro).
    function collectRoots(root, out) {
        out = out || [];
        if (!out.includes(root)) out.push(root);
        if (root.shadowRoot) collectRoots(root.shadowRoot, out);
        root.querySelectorAll && root.querySelectorAll('*').forEach(e => {
            if (e.shadowRoot) collectRoots(e.shadowRoot, out);
        });
        return out;
    }

    function cleanAndCompact(target) {
        if (!target) return;
        const area = target.getBoundingClientRect();
        collectRoots(target).forEach(root => {
            hideExtraButtons(root, area);
            compactControls(root, area);
        });
    }

    // O CSS da miniatura precisa existir também dentro do shadow root do vídeo
    function ensureStyleIn(root) {
        if (root === document || styledRoots.has(root)) return;
        root.appendChild(styleSheet.cloneNode(true));
        styledRoots.add(root);
    }

    // Ancestral com transform/filter/etc. "prende" o position:fixed dentro dele
    // (vira o containing block). Retorna esse ancestral ou null.
    function findContainingBlock(el) {
        let cur = parentOrHost(el);
        while (cur) {
            const cs = window.getComputedStyle(cur);
            if ((cs.transform && cs.transform !== 'none') ||
                (cs.perspective && cs.perspective !== 'none') ||
                (cs.filter && cs.filter !== 'none') ||
                (cs.backdropFilter && cs.backdropFilter !== 'none') ||
                /transform|perspective|filter/.test(cs.willChange || '') ||
                /paint|layout|strict|content/.test(cs.contain || '')) return cur;
            if (cur === document.documentElement) break;
            cur = parentOrHost(cur);
        }
        return null;
    }

    function containsIframe(target) {
        return target.tagName === 'IFRAME' ||
            collectMedia(target, []).some(m => m.tagName === 'IFRAME');
    }

    // Recalcula os containing blocks do player e da barra. Se um ancestral
    // ganhou transform/filter DEPOIS da ativação (classe de rolagem, menu,
    // animação do site), o fixed passaria a andar junto com a página:
    // sem iframe dentro, move o player para o <body>; com iframe (mover
    // recarregaria o vídeo) ou ancestral sendo body/html, compensa o
    // deslocamento em applyLayout.
    function updateContainingBlocks() {
        if (!activeTarget) return;
        let cb = findContainingBlock(activeTarget);
        if (cb && cb !== document.body && cb !== document.documentElement &&
            !containsIframe(activeTarget) && !movedToBody) {
            moveElement(activeTarget, () => document.body.appendChild(activeTarget));
            movedToBody = true;
            cb = findContainingBlock(activeTarget);
        }
        playerCB = cb;
        barCB = bar ? findContainingBlock(bar) : null;
    }

    // Mover um elemento de lugar pausa vídeos: guarda quais tocavam e retoma
    function moveElement(target, doMove) {
        const videos = target.tagName === 'VIDEO' ? [target]
            : collectMedia(target, []).filter(m => m.tagName === 'VIDEO');
        const playing = videos.filter(v => !v.paused && !v.ended);
        doMove();
        playing.forEach(v => {
            const p = v.play();
            if (p && p.catch) p.catch(() => {});
        });
    }

    // O próprio site já faz (ou está fazendo) mini player/sticky para este vídeo?
    const NATIVE_MINI_WORDS = /(^|[^a-z])(sticky|stuck|floating|mini-?player|minimized|minimised|docked)([^a-z]|$)/i;
    function siteHandlesFloating(el, active) {
        let cur = el;
        for (let i = 0; i < 6 && cur && cur !== document.body; i++) {
            const text = attrText(cur).replace(/us-floating-player/g, '');
            if (NATIVE_MINI_WORDS.test(text)) return true;
            // Enquanto flutuamos, o próprio elemento está "fixed" por nossa causa: ignora ele
            if (!(active && cur === el)) {
                const pos = window.getComputedStyle(cur).position;
                if (pos === 'fixed') return true;
                if (pos === 'sticky' && i <= 2) return true;
            }
            cur = parentOrHost(cur);
        }
        return false;
    }

    // Procura o principal player de vídeo da página (escolhe o de maior nota)
    let mediaCache = null;
    let mediaCacheTime = 0;
    function findMainMedia() {
        const now = Date.now();
        if (now - mediaCacheTime < 1000 && (!mediaCache || mediaCache.isConnected)) return mediaCache;

        let best = null;
        let bestScore = CONFIG.minScore;
        collectMedia(document, []).forEach(el => {
            const s = scoreMedia(el);
            if (DEBUG && s > -Infinity) console.log('[Player Flutuante] nota', Math.round(s), el);
            if (s > bestScore) { best = el; bestScore = s; }
        });

        mediaCache = best ? getBestContainer(best) : null;
        mediaCacheTime = now;
        if (DEBUG && best) console.log('[Player Flutuante] escolhido:', best);
        return mediaCache;
    }

    // ---------- Ativar / desativar ----------

    // Ao virar fixed, o scroll anchoring do Chrome pode "corrigir" a rolagem
    // pela altura do vídeo e a página dá um salto. Desliga durante a
    // ativação/restauração e religa logo depois.
    function guardScrollAnchor() {
        if (!document.body) return;
        if (savedOverflowAnchor === null) {
            savedOverflowAnchor = document.body.style.overflowAnchor || '';
        }
        document.body.style.overflowAnchor = 'none';
        clearTimeout(anchorGuardTimer);
        anchorGuardTimer = setTimeout(() => {
            if (savedOverflowAnchor !== null && document.body) {
                document.body.style.overflowAnchor = savedOverflowAnchor;
                savedOverflowAnchor = null;
            }
        }, 800);
    }

    // Ativa o modo miniatura
    function activateFloating(target) {
        if (activeTarget === target || isManuallyClosed) return;
        guardScrollAnchor();

        const rect = target.getBoundingClientRect();
        if (rect.width === 0 || rect.height === 0) return;

        activeTarget = target;
        originalStyles = target.getAttribute('style') || '';

        // Cria um espaço fantasma exatamente do tamanho do vídeo para a página não "pular"
        placeholder = document.createElement('div');
        placeholder.style.width = rect.width + 'px';
        placeholder.style.height = rect.height + 'px';
        placeholder.style.display = window.getComputedStyle(target).display === 'inline' ? 'inline-block' : 'block';
        placeholder.style.visibility = 'hidden';
        target.parentNode.insertBefore(placeholder, target);

        // Primeira vez: canto inferior direito. Depois: lembra onde você deixou.
        const ratio = getRatio(target);
        if (!state) {
            const w = CONFIG.width;
            const h = w / ratio;
            state = {
                left: window.innerWidth - w - CONFIG.margin,
                top: window.innerHeight - h - CONFIG.margin,
                width: w,
                height: h,
                ratio: ratio
            };
        } else {
            state.ratio = ratio;
        }

        createBar();
        movedToBody = false;
        const cb = findContainingBlock(target);
        if (cb && cb !== document.body && cb !== document.documentElement &&
            !containsIframe(target)) {
            // Ancestral transformado prenderia o fixed; mover p/ o body resolve.
            // Com iframe dentro NÃO move: mover um iframe no DOM o recarrega.
            moveElement(target, () => document.body.appendChild(target));
            movedToBody = true;
        } else {
            ensureStyleIn(target.getRootNode());
            collectRoots(target).forEach(r => ensureStyleIn(r));
        }
        updateContainingBlocks();
        target.classList.add('us-floating-player');
        // Mídia dentro de um container: mesmo problema de especificidade pode
        // fazer o vídeo/iframe interno ignorar width/height:100% da folha do
        // script. Fixa inline !important e restaura ao desativar.
        originalInnerStyles = new Map();
        if (target.tagName !== 'VIDEO' && target.tagName !== 'IFRAME') {
            collectMedia(target, []).forEach(m => {
                originalInnerStyles.set(m, m.getAttribute('style') || '');
                m.style.setProperty('width', '100%', 'important');
                m.style.setProperty('height', '100%', 'important');
                m.style.setProperty('max-width', '100%', 'important');
                m.style.setProperty('max-height', '100%', 'important');
                m.style.setProperty('transition', 'none', 'important');
                m.style.setProperty('animation', 'none', 'important');
                if (m.tagName === 'VIDEO') m.style.setProperty('object-fit', 'contain', 'important');
            });
        }
        bar.style.setProperty('display', 'flex', 'important');
        applyLayout();
        // Botões extras dentro do container (quando o alvo não é o iframe)
        cleanAndCompact(target);
        postFloat(target, true);
    }

    // Restaura o vídeo para o lugar original
    function deactivateFloating() {
        if (!activeTarget) return;
        guardScrollAnchor();
        cancelRatioAnim();

        postFloat(activeTarget, false);
        restoreExtraButtons();
        activeTarget.classList.remove('us-floating-player');
        if (originalStyles) {
            activeTarget.setAttribute('style', originalStyles);
        } else {
            activeTarget.removeAttribute('style');
        }
        if (originalInnerStyles) {
            originalInnerStyles.forEach((style, m) => {
                if (style) m.setAttribute('style', style);
                else m.removeAttribute('style');
            });
            originalInnerStyles = null;
        }

        if (movedToBody) {
            const t = activeTarget;
            if (placeholder && placeholder.parentNode) {
                moveElement(t, () => placeholder.parentNode.insertBefore(t, placeholder));
            } else {
                t.remove(); // o lugar original sumiu (o site recriou a página)
            }
            movedToBody = false;
        }

        if (placeholder && placeholder.parentNode) {
            placeholder.parentNode.removeChild(placeholder);
        }

        if (bar) {
            bar.style.setProperty('display', 'none', 'important');
        }

        activeTarget = null;
        placeholder = null;
        playerCB = null;
        barCB = null;
        for (const k in lastApplied) delete lastApplied[k];
    }

    // Espera um instante e confirma que o site não criou o próprio mini player antes de flutuar
    function scheduleActivation(media) {
        if (pendingActivation) return;
        pendingActivation = true;
        setTimeout(() => {
            pendingActivation = false;
            if (activeTarget || isManuallyClosed || !media.isConnected) return;
            const r = media.getBoundingClientRect();
            const stillOut = r.bottom < (r.height * 0.4) || r.top > window.innerHeight;
            if (!stillOut) return;
            if (siteHandlesFloating(media, false)) {
                if (DEBUG) console.log('[Player Flutuante] o site já cuida do mini player:', media);
                return;
            }
            activateFloating(media);
        }, 400);
    }

    // Monitora a rolagem da página
    function checkScroll() {
        const media = activeTarget || findMainMedia();
        if (!media) return;

        // O site criou o próprio mini player enquanto o nosso estava ativo? Cede o lugar a ele
        if (activeTarget && siteHandlesFloating(activeTarget, true)) {
            if (DEBUG) console.log('[Player Flutuante] cedendo para o mini player do site:', activeTarget);
            deactivateFloating();
            isManuallyClosed = true; // só volta ao normal quando o vídeo reaparecer na tela
            return;
        }

        if (activeTarget) {
            const now = Date.now();
            if (now - lastCBCheck > 350) {
                lastCBCheck = now;
                updateContainingBlocks();
            }
            // Preso a um ancestral: o deslocamento dele muda a cada rolagem
            if (playerCB || barCB) applyLayout();
        }

        // Se já está flutuando, verifica pela posição do placeholder se o usuário voltou ao topo
        const referenceElement = placeholder || media;
        const rect = referenceElement.getBoundingClientRect();

        // Considera fora da tela quando mais de 60% do player sumiu para cima ou para baixo
        const isOutOfView = rect.bottom < (rect.height * 0.4) || rect.top > window.innerHeight;

        if (isOutOfView) {
            if (!isManuallyClosed && !activeTarget) scheduleActivation(media);
        } else {
            // Voltou para a posição original do vídeo: restaura e reseta o botão fechar
            isManuallyClosed = false;
            deactivateFloating();
        }
    }

    // Otimização de performance no evento de scroll
    let ticking = false;
    window.addEventListener('scroll', () => {
        lastScrollAt = Date.now();
        // Preso a um ancestral transformado: compensa já no evento de scroll,
        // senão a miniatura fica um frame atrás da rolagem (saltinhos).
        if (activeTarget && (playerCB || barCB)) applyLayout();
        if (!ticking) {
            window.requestAnimationFrame(() => {
                checkScroll();
                ticking = false;
            });
            ticking = true;
        }
    }, { passive: true });

    // Se a janela mudar de tamanho, mantém a miniatura dentro da tela.
    // Mudança só de altura é típica da barra de URL do celular aparecendo/
    // sumindo ao rolar: se a miniatura estava ancorada embaixo, ela acompanha
    // a base em vez de ser clampada e ficar flutuando longe dela depois.
    window.addEventListener('resize', () => {
        const w = window.innerWidth;
        const h = window.innerHeight;
        const dW = w - lastInnerW;
        const dH = h - lastInnerH;
        if (activeTarget && state && (dW || dH)) {
            const gapBottom = lastInnerH - (state.top + state.height);
            if (dH && gapBottom >= -2 && gapBottom <= 60) state.top += dH;
            const gapRight = lastInnerW - (state.left + state.width);
            if (dW && gapRight >= -2 && gapRight <= 60) state.left += dW;
        }
        lastInnerW = w;
        lastInnerH = h;
        applyLayout();
    });

    // Recebe dos iframes a proporção real do vídeo (e do corte de bordas) que eles medem
    window.addEventListener('message', (e) => {
        const d = e.data;
        if (!d || d.__usfp !== 1 || d.type !== 'info') return;
        if (typeof d.ratio !== 'number' || !(d.ratio > 0.3 && d.ratio < 4)) return;
        let frame = [activeTarget, mediaCache].find(x => x && x.tagName === 'IFRAME' && x.contentWindow === e.source);
        if (!frame) frame = collectMedia(document, []).find(x => x.tagName === 'IFRAME' && x.contentWindow === e.source);
        if (!frame) return;
        frameInfo.set(frame, { ratio: d.ratio, hasVideo: !!d.hasVideo });
        if (frame === activeTarget) refreshRatio();
    });

    // Verifica periodicamente caso o player seja carregado dinamicamente (AJAX/SPA).
    // Durante arrasto não faz trabalho pesado; logo após rolar, adia a varredura
    // completa de mídia (querySelectorAll('*') + getComputedStyle) p/ não dar
    // jank na rolagem — a ativação já é disparada pelo evento de scroll.
    setInterval(() => {
        if (isDragging) return;
        if (!activeTarget && Date.now() - lastScrollAt < 250) return;
        checkScroll();
        autoCropSample();
        refreshRatio();
        // Site pode inserir o botão extra depois que já flutuou: revarre.
        if (activeTarget) {
            cleanAndCompact(activeTarget);
        }
        postFloat(activeTarget, true);
    }, 1500);
})();
