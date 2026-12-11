# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Gallardo–Rahavandrainy Conjecture 3.1 on exact binary polynomial Collatz lengths

## Original statement

    Work in $\mathbb{F}_2[x]$ and set $M_1=x^2+x+1$. For a nonzero polynomial $S$, let $v_x(S)$ and $v_{x+1}(S)$ be the multiplicities of the factors $x$ and $x+1$. Its odd part is
    $$
    \operatorname{odd}(S)=\frac{S}{x^{v_x(S)}(x+1)^{v_{x+1}(S)}}.
    $$
    For a nonzero starting polynomial $A$, put $A_0=A$ and $A_1=\operatorname{odd}(A)$. For every $k\ge 1$, set
    $$
    A_{2k}=1+M_1 A_{2k-1},\qquad A_{2k+1}=\operatorname{odd}(A_{2k}).
    $$
    The length of the odd subsequence is the number of terms from $A_1$ through the first occurrence of $1$, including that occurrence.
    
    Prove that for every pair of integers $r\ge 1$ and $0\le j\le 2^{r-1}-1$, the odd subsequence starting from $A=M_1^{2^r-j}+1$ has length $j+1$.

## Source or original work

    Luis H. Gallardo and Olivier Rahavandrainy, A variant of Collatz’s Conjecture over Binary Polynomials, arXiv:2510.07530v1 (2025), Section 3.1, Conjecture 3.1, page 9. The recurrence is on pages 3–4, and the examples on page 9 show how length is counted.

## Definitions and assumptions

    The coefficients are in $\mathbb{F}_2$. The parameters $r$ and $j$ are integers with $r\ge 1$ and $0\le j\le 2^{r-1}-1$. The starting polynomial is $A=M_1^{2^r-j}+1$.
