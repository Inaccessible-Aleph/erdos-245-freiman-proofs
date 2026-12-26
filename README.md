# Erdős Problem 245 (Lower Bound `2`): Lean 4 Formalization

Machine-checked Lean 4 (`v4.36.0` / Mathlib `v4.36.0`) formalization of
`Erdos245.erdos_245.variants.two` from `google-deepmind/formal-conjectures`:

> For any infinite set $A \subseteq \mathbb{N}$ of asymptotic density zero
> ($|A \cap \{1, \dots, N\}| = o(N)$),
> $$\limsup_{N \to \infty} \frac{|(A + A) \cap \{1, \dots, N\}|}{|A \cap \{1, \dots, N\}|} \ge 2.$$

## Module Layout

- `Erdos245FreimanProofs/MannFinite.lean`: Exact finite `+1` form of Mann's theorem (Mann 1942;
  Dyson 1945) via Dyson's $e$-transform with minimal active shift $e \in A$.
- `Erdos245FreimanProofs/ZeroDensitySubseq.lean`: Shift reduction to $0 \in B$ and record-minimum
  subsequence extraction for $g(m) = (2|B \cap [0, m]| - 1)/(m + 1)$.
- `Erdos245FreimanProofs/Two/Challenge.lean`: Verbatim upstream theorem statement (imports only
  `Mathlib`).
- `Erdos245FreimanProofs/Two/Solution.lean`: Complete sorry-free proof of
  `Erdos245.erdos_245.variants.two`.
