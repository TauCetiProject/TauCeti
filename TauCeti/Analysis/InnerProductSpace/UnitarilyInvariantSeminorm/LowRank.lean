/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.EigenvalueInequalities.Lidskii.SingularValues
public import TauCeti.Analysis.InnerProductSpace.SingularValues.SpanProjection

/-!
# Mirsky's theorem: best low-rank approximation in unitarily invariant seminorms

Let `T : E →ₗ[𝕜] F` be a linear map between finite-dimensional inner product spaces, with
singular values `σ₀ ≥ σ₁ ≥ ⋯` (zero-based, zero from the rank on) and right singular basis
`(vᵢ)`, and let `Pₖ` be the orthogonal projection onto the span of `v₀, …, v_{k-1}`. The map
`T ∘ Pₖ` is the truncated singular value expansion `∑_{i < k} σᵢ uᵢ ⊗ vᵢ` of `T`. This file shows
that it is a best approximation of `T` by maps of rank at most `k` in **every** unitarily
invariant seminorm simultaneously (Mirsky):

  `N (T - T ∘ Pₖ) ≤ N (T - S)` whenever `dim (range S) ≤ k`.

The singular values of the error `T - T ∘ Pₖ` are the tail `σ_k, σ_{k+1}, …` of those of `T`
(`LinearMap.singularValues_sub_comp_rightSingularBasis_starProjection`). On the other side, `S` has
vanishing singular values from index `k` on, so Lidskii's inequality for singular values
(`LinearMap.sum_abs_singularValues_sub_le_kyFanSum`) over the indices `k, …, k + r - 1` bounds
`σ_k(T) + ⋯ + σ_{k+r-1}(T)` by the Ky Fan `r`-sum of `T - S`. Hence the Ky Fan sums of
`T - T ∘ Pₖ` are dominated by those of `T - S`, and Fan dominance
(`TauCeti.UnitarilyInvariantSeminorm.map_le_of_kyFanSum_le`) concludes. The spectral norm, the
Frobenius norm, the Schatten norms and the Ky Fan norms are all unitarily invariant, so this one
statement contains the Eckart–Young theorems for each of them.

## Main results

* `LinearMap.kyFanSum_sub_comp_rightSingularBasis_starProjection_le`: the Ky Fan sums of
  `T - T ∘ Pₖ` are at most those of `T - S` for every `S` of rank at most `k`.
* `TauCeti.UnitarilyInvariantSeminorm.map_sub_comp_rightSingularBasis_starProjection_le`:
  **Mirsky's theorem**, `N (T - T ∘ Pₖ) ≤ N (T - S)` for every unitarily invariant seminorm `N`.
* `TauCeti.UnitarilyInvariantSeminorm.isLeast_rankApproximation`: the least value of
  `N (T - S)` over the maps `S` of rank at most `k` is attained at `S = T ∘ Pₖ`.

## References

* L. Mirsky, *Symmetric gauge functions and unitarily invariant norms*, Quart. J. Math. Oxford
  Ser. (2) **11** (1960), 50–59, Theorem 3.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, second edition, Cambridge University Press,
  2013, Theorem 7.4.9.1.
* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997, Theorem IV.3.4
  (Lidskii's inequality for singular values) and Theorem IV.2.2 (Fan dominance).
-/

public section

open Module Finset

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **Ky Fan domination of the truncation error.** For the orthogonal projection `Pₖ` onto the
span of the first `k` right singular vectors of `T` and any `S` of rank at most `k`, every Ky Fan
sum of `T - T ∘ Pₖ` is at most the corresponding Ky Fan sum of `T - S`. -/
theorem kyFanSum_sub_comp_rightSingularBasis_starProjection_le (T : E →ₗ[𝕜] F)
    {S : E →ₗ[𝕜] F} {k : ℕ} (hS : finrank 𝕜 (range S) ≤ k) (r : ℕ) :
    (T - T ∘ₗ (T.rightSingularBasis.spanIndices {j | (j : ℕ) < k}).starProjection.toLinearMap
      ).kyFanSum r ≤ (T - S).kyFanSum r := by
  have h := T.sum_abs_singularValues_sub_le_kyFanSum S (Ico k (k + r))
  rw [Nat.card_Ico, Nat.add_sub_cancel_left] at h
  refine le_trans (le_of_eq ?_) h
  rw [kyFanSum_def, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [singularValues_sub_comp_rightSingularBasis_starProjection,
    S.singularValues_eq_zero_iff_le_finrank_range.2 (by omega), sub_zero,
    abs_of_nonneg (T.singularValues_nonneg _)]

end LinearMap

namespace TauCeti.UnitarilyInvariantSeminorm

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **Mirsky's theorem.** Truncating the singular value expansion of `T` after `k` terms gives a
best approximation of rank at most `k` in every unitarily invariant seminorm: for the orthogonal
projection `Pₖ` onto the span of the first `k` right singular vectors of `T` and any `S` of rank
at most `k`, `N (T - T ∘ Pₖ) ≤ N (T - S)`. -/
theorem map_sub_comp_rightSingularBasis_starProjection_le (N : UnitarilyInvariantSeminorm 𝕜 E F)
    (T : E →ₗ[𝕜] F) {S : E →ₗ[𝕜] F} {k : ℕ} (hS : finrank 𝕜 (LinearMap.range S) ≤ k) :
    N (T - T ∘ₗ (T.rightSingularBasis.spanIndices {j | (j : ℕ) < k}).starProjection.toLinearMap) ≤
      N (T - S) :=
  N.map_le_of_kyFanSum_le (T.kyFanSum_sub_comp_rightSingularBasis_starProjection_le hS)

/-- **Mirsky's theorem, as a minimum.** For every unitarily invariant seminorm `N`, the least value
of `N (T - S)` over the maps `S` of rank at most `k` is attained at the truncated singular value
expansion `T ∘ Pₖ`, for `Pₖ` the orthogonal projection onto the span of the first `k` right
singular vectors of `T`. -/
theorem isLeast_rankApproximation (N : UnitarilyInvariantSeminorm 𝕜 E F)
    (T : E →ₗ[𝕜] F) (k : ℕ) :
    IsLeast {t | ∃ S : E →ₗ[𝕜] F, finrank 𝕜 (LinearMap.range S) ≤ k ∧ t = N (T - S)}
      (N (T -
        T ∘ₗ (T.rightSingularBasis.spanIndices {j | (j : ℕ) < k}).starProjection.toLinearMap)) :=
  ⟨⟨_, T.finrank_range_comp_rightSingularBasis_starProjection_le k, rfl⟩, by
    rintro _ ⟨S, hS, rfl⟩
    exact N.map_sub_comp_rightSingularBasis_starProjection_le T hS⟩

end TauCeti.UnitarilyInvariantSeminorm
