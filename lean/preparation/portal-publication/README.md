# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The Upper Detour Different-Distance Bound for Hamiltonian Graphs (Alsinai–Ahmed, Conjecture 4.1)

## Original statement

    Show that every Hamiltonian graph \(G\) of order \(n\ge 5\) satisfies \(\mathrm{DD}_{D}(G)\le \max\{2,\lfloor n/3\rfloor\}\).

## Source or original work

    Ammar Alsinai and Hanan Ahmed, Detour different-distance sets in graphs, arXiv:2611.26653v1, 17 November 2026. DOI 10.48550/arXiv.2611.26653. §4, Conjecture 4.1, p. 13. Introduction and Definition 1.1, pp. 1–2. Theorems 1.5 (p. 2), 2.1(ii) (p. 3), and 3.10 (p. 12).

## Definitions and assumptions

    Let \(G\) be a finite simple connected graph with \(n=|V(G)|\ge 5\) and a cycle containing every vertex. The geodesic distance \(d(u,v)\) is the shortest path length, and the detour distance \(D(u,v)\) is the longest simple path length, measured in edges, with \(D(u,u)=0\). A detour different-distance (DDD) set is a set \(\varnothing\ne S\subsetneq V(G)\) such that for every \(w\notin S\) and distinct \(u,v\in S\), \(D(w,u)\ne D(w,v)\). It is maximal under inclusion if no DDD set properly contains it. The upper number \(\mathrm{DD}_{D}(G)\) is the maximum order of such maximal sets, and the lower number \(\mathrm{dd}_{D}(G)\) is the minimum.
