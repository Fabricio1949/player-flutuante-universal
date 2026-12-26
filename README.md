# Player Flutuante Universal (Sticky Mini-Player)

Userscript para Tampermonkey que transforma o vídeo da página em uma miniatura
flutuante ao rolar a página, para continuar assistindo enquanto lê os
comentários ou o restante do texto. A miniatura é arrastável e
redimensionável, com barrinha própria para mover, redimensionar e fechar.

Funciona com vídeos HTML5, embeds em iframe e players comuns da web
(JW Player, Video.js, Plyr, Clappr e outros), inclusive players aninhados
em mais de um iframe.

## Instalação

1. Instale a extensão [Tampermonkey](https://www.tampermonkey.net/) no navegador.
2. Abra o link do script:
   https://raw.githubusercontent.com/Fabricio1949/player-flutuante-universal/main/player-flutuante-universal.user.js
3. O Tampermonkey abre a tela de instalação; confirme em **Instalar**.

Como o script declara `@updateURL`/`@downloadURL` apontando para este
repositório, o Tampermonkey consegue verificar e baixar versões novas
publicadas aqui.

## Como funciona

- Ao rolar a página e o vídeo sair da tela, ele vira uma miniatura flutuante
  no canto, com uma barrinha no topo.
- Arraste pela barrinha para mover; arraste pelo canto dela para
  redimensionar; o **×** fecha a miniatura até o vídeo voltar à tela.
- Ao voltar para a posição original do vídeo, ele retorna ao lugar.
- Enquanto flutua, botões extras do site dentro do player (denunciar,
  compartilhar, marca d'água, episódio anterior/próximo etc.) são escondidos
  e os controles do player são reduzidos proporcionalmente ao tamanho da
  miniatura, acompanhando o redimensionamento em tempo real.
- Vídeos ainda não carregados (só a capa, sem dar play) não flutuam.
- Sites com miniplayer próprio melhor (YouTube, Twitch, Netflix) são
  ignorados.

## Versão atual

**v1.13.6** — ver o histórico de commits deste repositório para as mudanças
de cada versão.
