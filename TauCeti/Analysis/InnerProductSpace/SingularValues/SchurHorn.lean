/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.SchurHorn
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Schur–Horn inequalities for singular values

For a linear map `A : E →ₗ[𝕜] F` and an orthonormal basis `e` of `E`, the diagonal entries
`‖A eᵢ‖ ^ 2` of the Gram operator `A† A` are majorized by its eigenvalues `σᵢ(A) ^ 2`.
Thus `∑ᵢ ‖A eᵢ‖ ^ p` is at most `∑ᵢ σᵢ(A) ^ p` for `2 ≤ p` and at least this sum for `0 ≤ p ≤ 2`.

## Main results

* `LinearMap.sum_map_sq_norm_apply_le_sum_map_sq_singularValues`,
  `LinearMap.sum_norm_apply_rpow_le_sum_singularValues_rpow`,
  `LinearMap.sum_singularValues_rpow_le_sum_norm_apply_rpow`.

## References

* B. Simon, *Trace Ideals and Their Applications*, second edition, AMS, 2005, §§1.4 and 2.3.
* C. A. McCarthy, *cₚ*, Israel J. Math. **5** (1967), 249–271.
-/

public section

open Module (finrank)

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

namespace LinearMap

variable {ι : Type*} [Fintype ι]

/-- The Schur–Horn inequality for the diagonal entries `‖A eᵢ‖ ^ 2` of the Gram operator `A† A`
and a function `φ` that is convex on a set `s` containing the squares `σᵢ(A) ^ 2` of the singular
values. For instance `s = [0, ∞)` for every `A`, or `s = (0, ∞)` for injective `A`. -/
theorem sum_map_sq_norm_apply_le_sum_map_sq_singularValues (A : E →ₗ[𝕜] F)
    (e : OrthonormalBasis ι 𝕜 E) {n : ℕ} (hn : finrank 𝕜 E = n) {s : Set ℝ} {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ s φ) (hs : ∀ i : Fin n, A.singularValues i ^ 2 ∈ s) :
    ∑ i, φ (‖A (e i)‖ ^ 2) ≤ ∑ i : Fin n, φ (A.singularValues i ^ 2) := by
  have h := A.isSymmetric_adjoint_comp_self.sum_map_re_inner_apply_self_le_sum_map_eigenvalues hn e
    hφ fun i ↦ A.sq_singularValues_fin hn i ▸ hs i
  simpa only [comp_apply, adjoint_inner_left, inner_self_eq_norm_sq, ← A.sq_singularValues_fin hn]
    using h

/-- For `2 ≤ p`, the `p`-th powers of the norms of the values of `A` on an orthonormal basis sum to
at most the sum of the `p`-th powers of its singular values. -/
theorem sum_norm_apply_rpow_le_sum_singularValues_rpow (A : E →ₗ[𝕜] F)
    (e : OrthonormalBasis ι 𝕜 E) {n : ℕ} (hn : finrank 𝕜 E = n) {p : ℝ} (hp : 2 ≤ p) :
    ∑ i, ‖A (e i)‖ ^ p ≤ ∑ i : Fin n, A.singularValues i ^ p := by
  simpa only [Real.sq_rpow_div_two (norm_nonneg _),
    Real.sq_rpow_div_two (A.singularValues_nonneg _)] using
    A.sum_map_sq_norm_apply_le_sum_map_sq_singularValues e hn
      (convexOn_rpow (p := p / 2) (by linarith)) fun _ ↦ sq_nonneg _

/-- For `0 ≤ p ≤ 2`, the `p`-th powers of the norms of the values of `A` on an orthonormal basis
sum to at least the sum of the `p`-th powers of its singular values. -/
theorem sum_singularValues_rpow_le_sum_norm_apply_rpow (A : E →ₗ[𝕜] F)
    (e : OrthonormalBasis ι 𝕜 E) {n : ℕ} (hn : finrank 𝕜 E = n) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 2) :
    ∑ i : Fin n, A.singularValues i ^ p ≤ ∑ i, ‖A (e i)‖ ^ p := by
  have h := A.sum_map_sq_norm_apply_le_sum_map_sq_singularValues e hn
    (Real.concaveOn_rpow (p := p / 2) (by linarith) (by linarith)).neg fun _ ↦ sq_nonneg _
  simpa only [Pi.neg_apply, Real.sq_rpow_div_two (norm_nonneg _),
    Real.sq_rpow_div_two (A.singularValues_nonneg _), Finset.sum_neg_distrib, neg_le_neg_iff]
    using h

end LinearMap
