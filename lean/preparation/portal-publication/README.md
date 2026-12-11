# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Orthogonal Italian squares with at least one non-Latin member

## Original statement

    For every integer $n\ge 5$, do there exist two orthogonal Italian squares of order $n$, at least one of which is not a Latin square?

## Source or original work

    Alena Ernst, Stefano Lia, Cian O’Brien, John Sheekey and Jens Zumbrägel, Generalising Latin square orthogonality and Frobenius-König with alternating sign matrices (2026). Section 8, Problem 8.1, first clause (not both Latin), printed page 26.

## Definitions and assumptions

    Write $[n]=\{1,\ldots,n\}$. Represent an Italian square of order $n$ by its alternating sign hypermatrix $A=(a_{ijk})_{i,j,k\in[n]}$. The coefficient $a_{ijk}$ is the sign of symbol $k$ in cell $(i,j)$, or zero if the symbol is absent. The entries belong to $\{-1,0,1\}$. In every line obtained by fixing any two indices and varying the third in increasing order, the nonzero entries form a nonempty alternating sequence beginning and ending with $+1$.
    
    An Italian square is a Latin square exactly when its hypermatrix has no entry equal to $-1$. In that case each line has exactly one $+1$, so each cell contains one symbol and each symbol occurs exactly once in each row and column.
    
    Two Italian squares with hypermatrices $A=(a_{ijk})$ and $B=(b_{ijk})$ are orthogonal if
    $$
    \sum_{i=1}^{n}\sum_{j=1}^{n} a_{ijk} b_{ij\ell}=1
    \qquad(k,\ell\in[n]).
    $$
    Thus the inner product condition is required for every pair of symbol planes, one from each square.
