# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Packing coloring of zero-saturated subcubic graphs at local girth four

## Original statement

    Show that every finite simple undirected zero-saturated subcubic graph $G$ with $g_3(G)=4$ admits a $(1,2,2,4)$-packing coloring. In other words, there is a coloring $c\colon V(G)\to\{1,2,3,4\}$ such that any two distinct vertices of color $i$ are at graph distance strictly greater than $s_i$, where $(s_1,s_2,s_3,s_4)=(1,2,2,4)$. The two labels with threshold two are distinct colors. Color classes may be empty, and the distance between vertices in different connected components is infinite.

## Source or original work

    Ayman El Zein and Maidoun Mortada, first version of their 2026 preprint. Table One on page four, first entry in the Conjectured column for zero-saturated subcubic graphs.

## Definitions and assumptions

    Subcubic means that every vertex has degree at most three. Zero-saturated means that no two vertices of degree three are adjacent. The local girth $g(v)$ is the length of a shortest cycle containing $v$, or $\infty$ if no cycle contains $v$. Use the displayed definition $g_3(G)=\max\{g(v)\mid d_G(v)=3\}$ on page three. The equality $g_3(G)=4$ means that every vertex of degree three lies on a triangle or a cycle of length four, and at least one vertex of degree three lies on a cycle of length four and no triangle. There is no connectedness hypothesis or exceptional graph.
