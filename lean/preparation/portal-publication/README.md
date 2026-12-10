# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Haoming Wang's Conjecture 5.3 on orthogonal quasi-prime matrix decomposition

## Original statement

    Let the scalar field $K$ be either $\mathbb{R}$ or $\mathbb{C}$, with $A^*$ denoting transpose or conjugate transpose, respectively. An $m\times n$ matrix is **semi-prime** if $\min(m,n)$ is prime. For $A\in K^{m\times n}$, define its left inverse condition to mean that $m\le n$ and there is a matrix $B\in K^{m\times m}$ such that $BA=[I_m\;0]$. Define its right inverse condition to mean that $n\le m$ and there is a matrix $C\in K^{n\times n}$ such that $AC=\begin{pmatrix}I_n\\0\end{pmatrix}$. The matrix $A$ is **quasi-invertible** if exactly one of these two conditions holds. A matrix is **quasi-prime** if it is a product of two quasi-invertible semi-prime matrices. Two square matrices $X,Y$ of the same order are orthogonal if $XY^*=X^*Y=0$.
    
    Determine whether, for each of these scalar fields, every $n\times n$ matrix $A$ with even natural number $n>2$ can be expressed as $A=X+Y$, where $X$ and $Y$ are orthogonal quasi-prime matrices.

## Source or original work

    Haoming Wang, Factorization of a prime matrix in even blocks, arXiv:2408.00627v1 (1 August 2024), §5, printed p. 8, Definitions 5.1–5.2 and Conjecture 5.3. DOI: 10.48550/arXiv.2408.00627.

## Definitions and assumptions

    The scalar field is implicit in the source. The formalization covers real and complex matrices. Matrix orders are natural numbers, with $n>2$ even for the target. The rectangular inverse conditions are the padded identity equations printed between Definitions 5.1 and 5.2. The factor dimensions in each quasi-prime factorization may be chosen independently, and orthogonality requires both adjoint products to vanish.
