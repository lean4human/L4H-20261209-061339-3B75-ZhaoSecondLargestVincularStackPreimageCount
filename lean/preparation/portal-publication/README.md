# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Second-largest preimage count of the 1-23 stack-sorting map (Zhao’s Conjecture 5.2)

## Original statement

    For every integer $n\ge 3$, the second-largest distinct value of
    $$
    f_n(\pi)=\left|\mathrm{SC}_{1\underline{23}}^{-1}(\pi)\right|,
    \qquad \pi\in\mathfrak{S}_n,
    $$
    is $2^{n-3}$. Equivalently, $2^{n-3}$ is attained and there is exactly one distinct attained value strictly greater than it.

## Source or original work

    William Zhao posed the second-largest-value assertion in the first sentence of Conjecture 5.2 of Stack-sorting with Stacks Avoiding Vincular Patterns (arXiv:2410.17057v1, 19 October 2024), Section 5, p. 20.

## Definitions and assumptions

    Let $\mathfrak{S}_n$ be the permutations of $\{1,\ldots,n\}$ in one-line notation. A word $a$ contains the vincular pattern $1\underline{23}$ if some indices $i<j<j+1$ satisfy $a_i<a_j<a_{j+1}$. The entries playing $2$ and $3$ occupy consecutive positions.
    
    The map $\mathrm{SC}_{1\underline{23}}$ reads the input from left to right, starting with an empty stack. Push the next entry when the resulting stack, read from top to bottom, avoids $1\underline{23}$. Otherwise pop the stack top to the output and try the same entry again. After consuming the input, pop the remaining entries to the output. The preimage count at $\pi$ counts inputs from $\mathfrak{S}_n$ that produce $\pi$. An output with no preimages has count zero.
