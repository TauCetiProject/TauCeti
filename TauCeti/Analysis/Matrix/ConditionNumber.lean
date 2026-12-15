/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SingularValues.Least
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Normed.Ring.StableSequence
import TauCeti.Analysis.InnerProductSpace.Coercive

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

A real square matrix whose quadratic form is bounded below by `c ‖ξ‖²`, `c > 0`, has an inverse
of `ℓ²` operator norm at most `c⁻¹`, whether or not it is symmetric
(`Matrix.l2_opNorm_inv_le_inv_of_le_dotProduct_mulVec`).

## Main results

* `Matrix.l2_opNorm_inv_eq_inv_minimalStretch`: the `ℓ²` operator norm of the inverse is the
  reciprocal of the least singular value, `‖A⁻¹‖ = ℓ(A)⁻¹`, for every square matrix.
* `Matrix.conditionNumber_eq_singularValues_div`: `κ(A) = σ₀ / σ_(N-1)`.
* `Matrix.l2_opNorm_inv_le_inv_of_le_dotProduct_mulVec`: a real matrix with
  `c ‖ξ‖² ≤ ξ ⬝ᵥ (A *ᵥ ξ)` for all `ξ`, and `c > 0`, has `‖A⁻¹‖ ≤ c⁻¹`; no symmetry of `A` is
  assumed.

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

omit [RCLike 𝕜] in
/-- A real square matrix whose quadratic form is bounded below, `c ‖ξ‖² ≤ ξ ⬝ᵥ (A *ᵥ ξ)` with
`c > 0`, has an inverse of `ℓ²` operator norm at most `c⁻¹`. No symmetry of `A` is required. -/
theorem l2_opNorm_inv_le_inv_of_le_dotProduct_mulVec {A : Matrix n n ℝ} {c : ℝ} (hc : 0 < c)
    (hA : ∀ ξ : EuclideanSpace ℝ n, c * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (A *ᵥ ξ)) : ‖A⁻¹‖ ≤ c⁻¹ := by
  rw [l2_opNorm_inv_eq_inv_minimalStretch]
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [LinearMap.minimalStretch_of_subsingleton, hc.le]
  refine inv_anti₀ hc ((LinearMap.le_minimalStretch_iff _).mpr fun ξ ↦ ?_)
  exact (toEuclideanLin A).toContinuousLinearMap.mul_norm_le_norm_apply_of_coercive
    (fun z ↦ by simpa [real_inner_comm] using
      (hA z).trans_eq (inner_toEuclideanLin_toLp_eq_dotProduct_mulVec A z.ofLp).symm) ξ

end Matrix
