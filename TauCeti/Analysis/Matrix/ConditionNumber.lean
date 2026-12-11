/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SingularValues.Least
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Normed.Ring.StableSequence

/-!
# The spectral condition number of a matrix

For the scoped `ℓ²` operator norm (`Matrix.Norms.L2Operator`), the condition number
`κ(A) = ‖A‖ ‖A⁻¹‖` (`TauCeti.conditionNumber`) of a square matrix of order `N` is the ratio
`σ₀ / σ_(N-1)` of its largest and smallest singular values, the singular values of
`Matrix.toEuclideanLin A` being indexed from zero in decreasing order
(`Matrix.conditionNumber_eq_singularValues_div`). This is how the sensitivity of a linear system
`A x = b` to perturbations is read off the singular value decomposition.

The identity needs no invertibility hypothesis. At a singular matrix both sides are `0`: the
condition number of a non-unit is `0`, and so is the least singular value. For the empty matrix
both sides are `0` as well.

## Main results

* `Matrix.l2_opNorm_inv_eq_inv_minimalStretch`: the `ℓ²` operator norm of the inverse is the
  reciprocal of the least singular value, `‖A⁻¹‖ = ℓ(A)⁻¹`, for every square matrix.
* `Matrix.conditionNumber_eq_singularValues_div`: `κ(A) = σ₀ / σ_(N-1)`.
* `Matrix.l2_opNorm_inv_le_inv_of_forall_mul_norm_le` and
  `Matrix.isUnit_det_of_forall_mul_norm_le`: a matrix with `c ‖v‖ ≤ ‖A v‖` for all `v`, `c > 0`,
  is invertible with `‖A⁻¹‖ ≤ c⁻¹`.
* `Matrix.mul_norm_le_norm_toEuclideanLin_of_le_dotProduct_mulVec`: a real matrix, symmetric or
  not, with `c (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A *ᵥ ξ)` for all `ξ` satisfies `c ‖v‖ ≤ ‖A v‖`.

## References

* L. N. Trefethen and D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Lecture 12, (12.16).
-/

public section

namespace Matrix

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator

/-- The Euclidean operator norm of the matrix inverse is the reciprocal of the minimal
stretch, the least singular value. This also holds for singular matrices, whose nonsingular
inverse is defined to be zero and whose minimal stretch is zero, and for empty matrices, where
both sides are zero. -/
theorem l2_opNorm_inv_eq_inv_minimalStretch (A : Matrix n n 𝕜) :
    ‖A⁻¹‖ = A.toEuclideanLin.minimalStretch⁻¹ := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [norm_of_subsingleton A⁻¹, A.toEuclideanLin.minimalStretch_of_subsingleton, _root_.inv_zero]
  by_cases hdet : IsUnit A.det
  · let e : EuclideanSpace 𝕜 n ≃ₗ[𝕜] EuclideanSpace 𝕜 n :=
      LinearEquiv.ofLinearMap A.toEuclideanLin (A⁻¹).toEuclideanLin
        (by rw [← toLpLin_mul_same 2, A.mul_nonsing_inv hdet, toLpLin_one])
        (by rw [← toLpLin_mul_same 2, A.nonsing_inv_mul hdet, toLpLin_one])
    have he : (e : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n) = A.toEuclideanLin := by
      simp only [e, LinearEquiv.toLinearMap_ofLinearMap]
    have hinv : LinearMap.toContinuousLinearMap (e.symm : EuclideanSpace 𝕜 n →ₗ[𝕜] _) =
        toEuclideanCLM (n := n) (𝕜 := 𝕜) A⁻¹ := by
      apply ContinuousLinearMap.coe_injective
      rw [LinearMap.coe_toContinuousLinearMap, coe_toEuclideanCLM_eq_toEuclideanLin]
      simp only [e, LinearEquiv.symm_ofLinearMap, LinearEquiv.toLinearMap_ofLinearMap]
    have h := LinearMap.minimalStretch_mul_norm_symm e
    rw [he, hinv, l2_opNorm_toEuclideanCLM] at h
    exact eq_inv_of_mul_eq_one_right h
  · have hinj : ¬Function.Injective A.toEuclideanLin := by
      rw [injective_toEuclideanLin_iff, mulVec_injective_iff_isUnit, isUnit_iff_isUnit_det]
      exact hdet
    rw [A.nonsing_inv_apply_not_isUnit hdet, norm_zero,
      A.toEuclideanLin.minimalStretch_eq_zero_of_not_injective hinj, _root_.inv_zero]

/-- The spectral condition number `‖A‖ ‖A⁻¹‖` of a square matrix of order `N` is the ratio
`σ₀ / σ_(N-1)` of its largest and smallest singular values. For a singular matrix both sides are
`0`. -/
theorem conditionNumber_eq_singularValues_div (A : Matrix n n 𝕜) :
    TauCeti.conditionNumber A =
      A.toEuclideanLin.singularValues 0 /
        A.toEuclideanLin.singularValues (Fintype.card n - 1) := by
  rw [TauCeti.conditionNumber_def, ← nonsing_inv_eq_ringInverse, l2_opNorm_eq_singularValues_zero,
    l2_opNorm_inv_eq_inv_minimalStretch, LinearMap.minimalStretch_def, finrank_euclideanSpace,
    div_eq_mul_inv]

/-- A square matrix that stretches every vector by at least `c > 0` has an inverse of Euclidean
operator norm at most `c⁻¹`. -/
theorem l2_opNorm_inv_le_inv_of_forall_mul_norm_le (A : Matrix n n 𝕜) {c : ℝ} (hc : 0 < c)
    (h : ∀ v : EuclideanSpace 𝕜 n, c * ‖v‖ ≤ ‖A.toEuclideanLin v‖) : ‖A⁻¹‖ ≤ c⁻¹ := by
  rw [l2_opNorm_inv_eq_inv_minimalStretch]
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [A.toEuclideanLin.minimalStretch_of_subsingleton, _root_.inv_zero]
    exact inv_nonneg.2 hc.le
  · exact inv_anti₀ hc ((A.toEuclideanLin.le_minimalStretch_iff).2 h)

/-- A square matrix that stretches every vector by at least `c > 0` is invertible. -/
theorem isUnit_det_of_forall_mul_norm_le (A : Matrix n n 𝕜) {c : ℝ} (hc : 0 < c)
    (h : ∀ v : EuclideanSpace 𝕜 n, c * ‖v‖ ≤ ‖A.toEuclideanLin v‖) : IsUnit A.det := by
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit, ← injective_toEuclideanLin_iff,
    injective_iff_map_eq_zero]
  intro v hv
  have := h v
  rw [hv, norm_zero] at this
  exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right this hc)

/-- A real square matrix whose quadratic form satisfies `c (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A *ᵥ ξ)` for every
`ξ` stretches every vector of Euclidean space by at least `c`. No symmetry of `A` is assumed. -/
theorem mul_norm_le_norm_toEuclideanLin_of_le_dotProduct_mulVec {A : Matrix n n ℝ} {c : ℝ}
    (h : ∀ ξ : n → ℝ, c * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A *ᵥ ξ)) (v : EuclideanSpace ℝ n) :
    c * ‖v‖ ≤ ‖A.toEuclideanLin v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have key : c * ‖v‖ ^ 2 ≤ ‖v‖ * ‖A.toEuclideanLin v‖ := by
    calc c * ‖v‖ ^ 2 = c * (v.ofLp ⬝ᵥ v.ofLp) := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      _ ≤ v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := h v.ofLp
      _ = inner ℝ v (A.toEuclideanLin v) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_toLpLin,
            dotProduct_comm]
      _ ≤ ‖v‖ * ‖A.toEuclideanLin v‖ := real_inner_le_norm _ _
  nlinarith

end Matrix
