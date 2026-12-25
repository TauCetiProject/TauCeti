/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Matrix.Polar.Stiefel.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Gram
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Polar.Shampoo
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Real.Sqrt
import TauCeti.LinearAlgebra.Matrix.Trace.Hermitian
import TauCeti.LinearAlgebra.Matrix.Trace.TransposeMul

/-!
# Distance from the base point to the Stiefel polar retraction

Let `X` be a real matrix with orthonormal columns, `Z` tangent at `X` (that is,
`Xᵀ * Z + Zᵀ * X = 0`), and `R` the polar factor of `X + Z`, the polar retraction of `Z`.
The retraction moves `X` by at most the length of the step: `‖R - X‖ ≤ ‖Z‖` in Frobenius
norm. Together with the quadratic bound on `R - X - Z`, this is what is needed to pull a
cost with Lipschitz gradient back from the Stiefel manifold to its tangent spaces with an
explicit constant.

The distance is computed exactly. Writing `sᵢ` for the singular values of `Z`,
`tr(Xᵀ R) = ∑ᵢ (1 + sᵢ²)^(-1/2)` and hence `‖R - X‖² = 2 ∑ᵢ (1 - (1 + sᵢ²)^(-1/2))`, the
sums running over the column indices. For the trace, write `R = (X + Z) N` with
`N = ((X + Z)ᵀ (X + Z))^(-1/2)`, so that `Xᵀ R = (1 + Xᵀ Z) N`; the term `tr(Xᵀ Z N)`
vanishes because `Xᵀ Z` is skew-symmetric and `N` is symmetric, and the eigenvalues of `N`
are the inverse singular values `(1 + sᵢ²)^(-1/2)` of `X + Z`. The bound then follows
termwise from `2 (1 - (1 + s²)^(-1/2)) ≤ s²`.

## References

* N. Boumal, *An Introduction to Optimization on Smooth Manifolds*, Cambridge University
  Press, 2023, §7.3, (7.23) and (7.24), for the polar retraction on the Stiefel manifold.
* N. Boumal, P.-A. Absil and C. Cartis, *Global rates of convergence for nonconvex
  optimization on manifolds*, IMA J. Numer. Anal. 39 (2019), Appendix B, where a bound
  `‖R - X‖ ≤ α ‖Z‖` enters the pullback constant.
-/

public section

open scoped Matrix.Norms.Frobenius InnerProductSpace

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (X : Matrix m n ℝ) {Z : Matrix m n ℝ}

/-- The trace pairing of a point `X` of the Stiefel manifold with the polar retraction
`R` of a tangent step `Z` is the sum of the inverse singular values `(1 + sᵢ²)^(-1/2)`
of `X + Z`, over the column indices. -/
theorem trace_transpose_mul_polarFactor_add_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0) :
    (Xᵀ * (X + Z).polarFactor).trace =
      ∑ i ∈ Finset.range (Fintype.card n),
        (√(1 + (toEuclideanLin Z).singularValues i ^ 2))⁻¹ := by
  have hH := isHermitian_conjTranspose_mul_self (X + Z)
  set N := cfc (fun t ↦ (√t)⁻¹) ((X + Z)ᴴ * (X + Z)) with hN
  have hN' : N.IsHermitian := (cfc_predicate (fun t ↦ (√t)⁻¹) ((X + Z)ᴴ * (X + Z))).isHermitian
  have hS : (Xᵀ * Z)ᴴ = -(Xᵀ * Z) := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose,
      eq_neg_of_add_eq_zero_right hZ]
  -- The skew-symmetric part `Xᵀ Z` pairs to zero with the symmetric `N`.
  have hskew : (Xᵀ * Z * N).trace = 0 := by
    rw [trace_mul_comm]
    simpa using hN'.re_trace_mul_eq_zero_of_conjTranspose_eq_neg hS
  rw [← (X + Z).mul_cfc_inv_sqrt_eq_polarFactor, ← hN, ← Matrix.mul_assoc, Matrix.mul_add, hX,
    Matrix.add_mul, Matrix.one_mul, trace_add, hskew, add_zero, hH.trace_cfc_eq_sum_eigenvalues₀,
    Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eigenvalues₀_conjTranspose_mul_self_eq_sq_singularValues,
    Real.sqrt_sq (LinearMap.singularValues_nonneg _ _),
    X.singularValues_toEuclideanLin_add_of_tangent hX hZ i.isLt, RCLike.ofReal_real_eq_id, id_eq]

/-- The squared Frobenius distance from a point `X` of the Stiefel manifold to the polar
retraction of a tangent step `Z` is `2 ∑ᵢ (1 - (1 + sᵢ²)^(-1/2))`, where the `sᵢ` are the
singular values of `Z` and `i` runs over the column indices. -/
theorem frobenius_norm_polarFactor_add_sub_sq_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0) :
    ‖(X + Z).polarFactor - X‖ ^ 2 =
      2 * ∑ i ∈ Finset.range (Fintype.card n),
        (1 - (√(1 + (toEuclideanLin Z).singularValues i ^ 2))⁻¹) := by
  have hR := X.transpose_polarFactor_add_mul_self_eq_one_of_tangent hX hZ
  have hRn : ‖(X + Z).polarFactor‖ ^ 2 = Fintype.card n := by
    rw [← re_trace_conjTranspose_mul_self, conjTranspose_eq_transpose_of_trivial, hR, trace_one,
      RCLike.re_to_real]
  have hXn : ‖X‖ ^ 2 = Fintype.card n := by
    rw [← re_trace_conjTranspose_mul_self, conjTranspose_eq_transpose_of_trivial, hX, trace_one,
      RCLike.re_to_real]
  have hinner : ⟪(X + Z).polarFactor, X⟫_ℝ = ∑ i ∈ Finset.range (Fintype.card n),
      (√(1 + (toEuclideanLin Z).singularValues i ^ 2))⁻¹ := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      trace_transpose_mul_comm, X.trace_transpose_mul_polarFactor_add_of_tangent hX hZ]
  rw [norm_sub_sq_real, hRn, hXn, hinner, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one]
  ring

/-- **The polar retraction moves a point by at most the step.** If `X` has orthonormal
columns and `Z` is tangent at `X`, the polar factor `R` of `X + Z` satisfies
`‖R - X‖ ≤ ‖Z‖` in Frobenius norm. -/
theorem frobenius_norm_polarFactor_add_sub_le_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0) :
    ‖(X + Z).polarFactor - X‖ ≤ ‖Z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [X.frobenius_norm_polarFactor_add_sub_sq_of_tangent hX hZ,
    Z.frobenius_norm_sq_eq_sum_sq_singularValues_of_min_le (min_le_right _ _), Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ Real.two_mul_one_sub_inv_sqrt_one_add_sq_le_sq _

end Matrix
