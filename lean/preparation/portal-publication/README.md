# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Does flag completion preserve normality? (Benedetti–Menara, Question 9.1)

## Original statement

    Let \(\Delta\) be a finite normal pure simplicial complex of dimension \(d-1\) on \(n\) vertices. Let \(k\) be an integer with \(2\le k\le d-2\). Suppose that \(\Delta\) satisfies \((G_k)\), meaning that it has no minimal nonface \(M\) with \(3\le |M|\le d-k\). Let \(\widehat{\Delta}\) be the flag completion of \(\Delta\), the clique complex of its \(1\)-skeleton, and suppose that \(\widehat{\Delta}\) is pure of dimension \(d-1\).
    
    Must \(\widehat{\Delta}\) be normal?

## Source or original work

    Bruno Benedetti and Giuliamaria Menara, Diameter bounds for complexes that are close to flag or close to normal, arXiv:2611.08071v1 (2026). §9, Question 9.1 (p. 21). Main Theorem A and the gap condition are on p. 2. Normality is defined on p. 1.

## Definitions and assumptions

    A pure complex of dimension \(d-1\) has a facet, and every facet has \(d\) vertices. Its dual graph has the facets as vertices and joins distinct facets whose intersection has \(d-1\) vertices. Normality means that for every face, including the empty face, the facets containing that face induce a connected subgraph of the dual graph. A minimal nonface is a set of vertices that is not a face and all of whose proper subsets are faces. The gap condition is vacuous at \(k=d-2\).
