# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Girard–Gour Conjecture on Deterministic PPT Monotonicity of Two-Qubit Binegativity

## Original statement

    Let $\rho$ be a two-qubit density matrix. Write $\Gamma=\mathrm{id}_A\otimes T_B$ for transposition on the second qubit in the computational basis. For a Hermitian matrix $X$, write $X_-$ for its positive semidefinite negative part, with $X=X_+-X_-$. The binegativity is
    
    $$
    N_2(\rho)=\operatorname{Tr}\bigl[(\Gamma(\rho))_-\bigr]+2\operatorname{Tr}\bigl[(\Gamma((\Gamma(\rho))_-))_-\bigr].
    $$
    
    Girard and Gour conjectured that $N_2(\mathcal E(\rho))\le N_2(\rho)$ for every such $\rho$ and every deterministic PPT channel $\mathcal E$ from two qubits to two qubits. Does this inequality hold?

## Source or original work

    Mark W. Girard and Gilad Gour, The binegativity of two qubits, arXiv:1701.02724v3 (2017), DOI 10.48550/arXiv.1701.02724. Introduction, p. 1, Eq. (1) and paragraphs #p4.2–#p4.3, including the displayed inequality. This entry concerns the PPT clause.

## Definitions and assumptions

    Both the input and the output Hilbert spaces are $\mathbb C^2\otimes\mathbb C^2$. The state satisfies $\rho\succeq 0$ and $\operatorname{Tr}(\rho)=1$. A PPT channel is a complex-linear map $\mathcal E\colon M_4(\mathbb C)\to M_4(\mathbb C)$ that is completely positive and trace preserving and for which $\Gamma\circ\mathcal E\circ\Gamma$ is completely positive. Complete positivity requires $\mathrm{id}_{M_k(\mathbb C)}\otimes\mathcal E$ to preserve positive semidefiniteness for every positive integer $k$. The inequality concerns the output state with outcomes discarded.
