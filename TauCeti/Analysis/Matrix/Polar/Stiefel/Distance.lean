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
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.Real.Sqrt
import TauCeti.LinearAlgebra.Matrix.Gram.Stiefel
import TauCeti.LinearAlgebra.Matrix.Trace.Hermitian

/-!
# How far the Stiefel polar retraction moves the base point

Let `X` be a real matrix with orthonormal columns, let `Z` satisfy `Xᵀ * Z + Zᵀ * X = 0`, and let
`R` be the polar factor of `X + Z`. Writing `sᵢ` for the singular values of `Z`, this file
computes the trace pairing of `X` with `R`,

`tr (Xᵀ R) = ∑ᵢ 1 / √(1 + sᵢ²)`,

and hence the exact squared Frobenius distance

`‖R - X‖² = 2 ∑ᵢ (1 - 1 / √(1 + sᵢ²))`,

the sums running over the indices below the column dimension. Since `2 (1 - 1 / √(1 + s²)) ≤ s²`
for every real `s`,
the retraction moves `X` by at most the length of the tangent step: `‖R - X‖ ≤ ‖Z‖` in the
Frobenius norm, with no restriction on the size of `Z`. Together with the quadratic remainder
`‖R - X - Z‖ ≤ ‖Z‖² / 2` this is what bounds the pullback of a smooth cost through the
retraction.

The computation writes `R = (X + Z) (1 + Zᵀ Z)^(-1/2)` (Boumal, §7.3, (7.24)), so that
`Xᵀ R = (1 + Xᵀ Z) (1 + Zᵀ Z)^(-1/2)`. The trace of the skew-symmetric `Xᵀ Z` against the
symmetric inverse square root vanishes, and the eigenvalues of `(1 + Zᵀ Z)^(-1/2)` are the
numbers `1 / √(1 + sᵢ²)`.

## References

* N. Boumal, *An Introduction to Optimization on Smooth Manifolds*, §7.3, equations
  (7.23) and (7.24).
* N. Boumal, P.-A. Absil and C. Cartis, *Global rates of convergence for nonconvex optimization on
  manifolds*, IMA J. Numer. Anal. 39 (2019), Appendix B, where a bound `‖R - X‖ ≤ α ‖Z‖` enters
  the pullback constant.
-/

public section

open scoped Matrix.Norms.Frobenius MatrixOrder

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (X : Matrix m n ℝ) {Z : Matrix m n ℝ}

/-- The trace pairing of the base point with the polar retraction of a Stiefel tangent step is the
sum of the numbers `1 / √(1 + σᵢ(Z)²)` below the column dimension. -/
theorem trace_transpose_mul_polarFactor_add_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0) :
    (Xᵀ * (X + Z).polarFactor).trace =
      ∑ i ∈ Finset.range (Fintype.card n), (√(1 + (toEuclideanLin Z).singularValues i ^ 2))⁻¹ := by
  have hinj := X.add_mulVec_injective_of_tangent hX hZ
  have hpd := PosDef.conjTranspose_mul_self (X + Z) hinj
  -- the inverse square root of the Gram matrix, in the functional calculus
  have hinv : (CFC.sqrt ((X + Z)ᴴ * (X + Z)))⁻¹ =
      cfc (fun t ↦ (√t)⁻¹) ((X + Z)ᴴ * (X + Z)) := by
    rw [nonsing_inv_eq_ringInverse, CFC.sqrt_eq_real_sqrt _ hpd.posSemidef.nonneg, cfcₙ_eq_cfc,
      cfc_inv Real.sqrt _ fun t ht ↦ (Real.sqrt_pos.2 (hpd.isStrictlyPositive.spectrum_pos ht)).ne']
  -- the skew-symmetric part `Xᵀ Z` contributes nothing to the trace
  have hskew : (Xᵀ * Z)ᴴ = -(Xᵀ * Z) := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]
    exact eq_neg_of_add_eq_zero_right hZ
  have h₀ := IsHermitian.re_trace_mul_eq_zero_of_conjTranspose_eq_neg
    (isHermitian_inv_sqrt ((X + Z)ᴴ * (X + Z))) hskew
  rw [RCLike.re_to_real, trace_mul_comm] at h₀
  rw [(X + Z).polarFactor_eq_mul_inv_sqrt_of_mulVec_injective hinj, ← Matrix.mul_assoc,
    Matrix.mul_add, hX, Matrix.add_mul, Matrix.one_mul, trace_add, h₀, add_zero, hinv,
    (isHermitian_conjTranspose_mul_self _).trace_cfc_eq_sum_eigenvalues₀,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eigenvalues₀_conjTranspose_mul_self_eq_sq_singularValues,
    Real.sqrt_sq (LinearMap.singularValues_nonneg _ _),
    X.singularValues_toEuclideanLin_add_of_tangent hX hZ i.isLt, RCLike.ofReal_real_eq_id, id]

/-- The squared Frobenius distance from the base point to the polar retraction of a Stiefel
tangent step is `2 ∑ᵢ (1 - 1 / √(1 + σᵢ(Z)²))`, summed below the column dimension. -/
theorem frobenius_norm_polarFactor_add_sub_sq_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0) :
    ‖(X + Z).polarFactor - X‖ ^ 2 =
      2 * ∑ i ∈ Finset.range (Fintype.card n),
        (1 - (√(1 + (toEuclideanLin Z).singularValues i ^ 2))⁻¹) := by
  have hnorm {Y : Matrix m n ℝ} (hY : Yᵀ * Y = 1) : ‖Y‖ ^ 2 = Fintype.card n := by
    rw [← re_trace_conjTranspose_mul_self, conjTranspose_eq_transpose_of_trivial, hY, trace_one,
      RCLike.re_to_real]
  rw [norm_sub_sq_real, hnorm (X.transpose_polarFactor_add_mul_self_eq_one_of_tangent hX hZ),
    hnorm hX, real_inner_comm, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial, X.trace_transpose_mul_polarFactor_add_of_tangent hX hZ,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_one]
  ring

/-- The polar retraction of a Stiefel tangent step moves the base point by at most the Frobenius
norm of the tangent vector, whatever its size. -/
theorem frobenius_norm_polarFactor_add_sub_le_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0) :
    ‖(X + Z).polarFactor - X‖ ≤ ‖Z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [X.frobenius_norm_polarFactor_add_sub_sq_of_tangent hX hZ, Finset.mul_sum,
    Z.frobenius_norm_sq_eq_sum_sq_singularValues_of_min_le (min_le_right _ _)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  -- with `t = √(1 + s²) ≥ 1`, the bound `2 (1 - 1 / t) ≤ t² - 1` holds since `t (t + 1) ≥ 2`
  set s := (toEuclideanLin Z).singularValues i
  have ht : √(1 + s ^ 2) * (√(1 + s ^ 2))⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  nlinarith [Real.one_le_sqrt_one_add_sq s, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + s ^ 2),
    inv_pos.2 (by positivity : 0 < √(1 + s ^ 2))]

end Matrix
