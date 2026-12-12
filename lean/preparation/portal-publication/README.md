# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Combinatorial interpretation of magic coefficients for sums augmented by a unit cube

## Original statement

    Let $G$ be any finite bipartite graph with $m$ left vertices and $n$ right vertices, and let $y=(y_1,\ldots,y_m)\in\mathbb{Z}_{\ge 0}^{m}$. Put $Q=P_G(y)+[0,1]^n$. Its Ehrhart polynomial has the magic expansion
    
    $$\operatorname{Ehr}(Q,t)=\sum_{i=0}^{n}c_i\,t^i(1+t)^{n-i}.$$
    
    Give a direct, natural combinatorial interpretation of $n!c_i$ for every $0\le i\le n$, by specifying finite objects from the graph and its weights and a statistic whose value-$i$ fiber has size $n!c_i$.

## Source or original work

    Warut Thawinrak. Preorder-Filter Polytopes, Lattice-Point Enumeration, Magic Positivity, and Beyond. arXiv preprint, version one, posted December 8, 2026. DOI 10.48550/arXiv.2612.13314. Section Six, Problem Six dot Four, the cube augmentation clause on page twenty-five.

## Definitions and assumptions

    Write $[d]=\{1,\ldots,d\}$ and let $I_a\subseteq[n]$ be the neighborhood of left vertex $a\in[m]$. For the coordinate unit vectors $e_j$, put $\Delta_I^0=\operatorname{conv}(\{0\}\cup\{e_j:j\in I\})$ and $P_G(y)=\sum_{a\in[m]}y_a\Delta_{I_a}^0$, with Minkowski addition. The unit weight case is the paper's $P_G$. Repeating each left vertex $a$ exactly $y_a$ times gives the same polytope in that unit weight notation. The cube makes $Q$ full dimensional, and $\operatorname{Ehr}(Q,t)=|tQ\cap\mathbb{Z}^n|$ for every nonnegative integer $t$.
    
    The Lean target encodes a specific counting model. Choose nonnegative integer demands $k_a$ such that $\sum_{a\in B}k_a\le\left|\bigcup_{a\in B}I_a\right|$ for every $B\subseteq[m]$. Partition $n$ distinct labels into a named block of size $k_a$ for each left vertex and one block for the remaining labels. Choose a permutation in every block. In the block of $a$, each cycle of length $s$ independently receives one of $y_a$ colors and a mark in $\{1,\ldots,s\}$. Fixed points are cycles of length one. The remaining block contributes zero and carries no decorations. The statistic is the sum of the marks. The target identifies the coefficient of degree $i$ in the finite generating polynomial of this statistic with $n!c_i$.
