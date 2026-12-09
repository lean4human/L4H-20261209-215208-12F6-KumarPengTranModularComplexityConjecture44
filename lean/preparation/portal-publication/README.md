# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kumar–Peng–Tran Conjecture 4.4 on the third-most inefficient base modulo odd m

## Original statement

    For every odd natural number $m\ge 3$, the conjecture asserts that at most two unit bases $s\in(\mathbb{Z}/m\mathbb{Z})^\times$ satisfy $E(m,2)<E(m,s)$. Thus base $2$ is among the three most inefficient individual unit bases.

## Source or original work

    Aarya Kumar, Siyu Peng and Vincent Tran, “Integer Complexity Generalizations in Various Rings”, arXiv:2211.04379v1 (2022), Section 4, Conjecture 4.4, p. 29.

## Definitions and assumptions

    An expression is built from occurrences of $x$ using only addition, multiplication and parentheses. For a unit $s$ modulo $m$ and any residue $r\in\mathbb{Z}/m\mathbb{Z}$, let $\|r\|_s$ be the least number of occurrences of $x$ in an expression evaluating to $r$ when $x=s$. Define the inefficiency by
    $$E(m,s)=\max_{r\in\mathbb{Z}/m\mathbb{Z}}\|r\|_s.$$
    For odd $m\ge 3$, the residue $2$ is a unit. The ranking counts individual unit bases with strictly greater inefficiency, as in the fixed TrureTuring declaration.
