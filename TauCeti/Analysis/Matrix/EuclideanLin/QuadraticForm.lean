/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-!
# Quadratic forms of real matrices on Euclidean space

`Matrix.euclideanQuadForm A x` is `⟪x, A x⟫`, the real-valued evaluation of the quadratic form
of a real square matrix at a vector of Euclidean space (Mathlib's `Matrix.toQuadraticForm'` is the
corresponding bundled `QuadraticForm` on coordinate vectors). This file provides its coordinate
formula, its linearity in the matrix and homogeneity in the vector, continuity, measurability, and
positivity properties, and the stretch bound `c ‖v‖ ≤ ‖A v‖` that a lower bound
`c (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A *ᵥ ξ)` on the quadratic form gives for any real square matrix, symmetric or
not (`Matrix.mul_norm_le_norm_toEuclideanLin_of_le_dotProduct_mulVec`). These formulas support
centering identities for finite samples and Gaussian likelihood calculations. It also defines
`Matrix.variance A x = ⟪x, A² x⟫ - ⟪x, A x⟫²` (`Matrix.variance_def`), the variance of the
observable `A` in the state `x`: a purely algebraic expression, which reads as a quantum variance
when `x` is a unit vector and `A` is Hermitian.

For a symmetric real matrix, `Matrix.IsSymm.abs_dotProduct_mulVec_le` turns an absolute
bound on the quadratic form into a bound on the associated bilinear form.

For a `2 × 2` real matrix `V`, `Matrix.inner_inv_toEuclideanLin_fin_two` writes the form
`⟪y, V⁻¹ y⟫` of the inverse through the entries of `V` and `det V`. For a Hermitian `V` with
`det V ≠ 0`, `Matrix.IsHermitian.inner_inv_toEuclideanLin_mul_det_fin_two` gives
`⟪y, V⁻¹ y⟫ det V = y₀² V₁₁ - 2 y₀ y₁ V₀₁ + y₁² V₀₀`.

## References

* T. W. Anderson, *An Introduction to Multivariate Statistical Analysis*, 3rd ed., Wiley, 2003,
  Lemma 3.2.2, p. 69.

Adapted from B. Braams, `lean-CKSD` (https://github.com/bjbraams/lean-CKSD).
-/

public section

open InnerProductSpace
open scoped RealInnerProductSpace

namespace Matrix

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The quadratic form `x ↦ xᵀ A x` of a real square matrix on Euclidean space. -/
noncomputable def euclideanQuadForm (A : Matrix d d ℝ) (x : EuclideanSpace ℝ d) : ℝ :=
  ⟪x, toEuclideanCLM (𝕜 := ℝ) A x⟫

/-- The quadratic form of a matrix is the inner product of a vector with its image. -/
theorem euclideanQuadForm_def (A : Matrix d d ℝ) (x : EuclideanSpace ℝ d) :
    euclideanQuadForm A x = ⟪x, toEuclideanCLM (𝕜 := ℝ) A x⟫ :=
  (rfl)

/-- Variance `euclideanQuadForm (A ^ 2) x - (euclideanQuadForm A x) ^ 2` of a real square
matrix at a vector of Euclidean space. Evaluates the algebraic formula without normalizing `x`;
its quantum-mechanical interpretation requires `x` to be a unit vector and `A` to be Hermitian. -/
noncomputable def variance (A : Matrix d d ℝ) (x : EuclideanSpace ℝ d) : ℝ :=
  euclideanQuadForm (A ^ 2) x - (euclideanQuadForm A x) ^ 2

/-- `A.variance x = euclideanQuadForm (A ^ 2) x - (euclideanQuadForm A x) ^ 2`. -/
theorem variance_def (A : Matrix d d ℝ) (x : EuclideanSpace ℝ d) :
    variance A x = euclideanQuadForm (A ^ 2) x - (euclideanQuadForm A x) ^ 2 :=
  (rfl)

/-- The quadratic form of a matrix on coordinates. -/
theorem euclideanQuadForm_eq_dotProduct (A : Matrix d d ℝ) (x : EuclideanSpace ℝ d) :
    euclideanQuadForm A x = x.ofLp ⬝ᵥ A *ᵥ x.ofLp :=
  inner_toEuclideanCLM A x x

/-- The quadratic form of a matrix vanishes at zero. -/
@[simp]
theorem euclideanQuadForm_zero_right (A : Matrix d d ℝ) : euclideanQuadForm A 0 = 0 := by
  simp [euclideanQuadForm_def]

/-- The quadratic form of the identity matrix is the squared norm. -/
@[simp]
theorem euclideanQuadForm_one (x : EuclideanSpace ℝ d) : euclideanQuadForm 1 x = ‖x‖ ^ 2 := by
  simp [euclideanQuadForm_def]

/-- The quadratic form of the zero matrix vanishes. -/
@[simp]
theorem euclideanQuadForm_zero_left (x : EuclideanSpace ℝ d) : euclideanQuadForm 0 x = 0 := by
  simp [euclideanQuadForm_eq_dotProduct]

/-- The quadratic form is additive in the matrix. -/
@[simp]
theorem euclideanQuadForm_add (A B : Matrix d d ℝ) (x : EuclideanSpace ℝ d) :
    euclideanQuadForm (A + B) x = euclideanQuadForm A x + euclideanQuadForm B x := by
  simp [euclideanQuadForm_eq_dotProduct, add_mulVec, dotProduct_add]

/-- The quadratic form of the negated matrix is the negated quadratic form. -/
@[simp]
theorem euclideanQuadForm_neg (A : Matrix d d ℝ) (x : EuclideanSpace ℝ d) :
    euclideanQuadForm (-A) x = -euclideanQuadForm A x := by
  simp [euclideanQuadForm_eq_dotProduct, neg_mulVec]

/-- The quadratic form of a difference of matrices is the difference of the quadratic forms. -/
@[simp]
theorem euclideanQuadForm_sub (A B : Matrix d d ℝ) (x : EuclideanSpace ℝ d) :
    euclideanQuadForm (A - B) x = euclideanQuadForm A x - euclideanQuadForm B x := by
  simp [euclideanQuadForm_eq_dotProduct, sub_mulVec, dotProduct_sub]

/-- The quadratic form is homogeneous in the matrix. -/
@[simp]
theorem euclideanQuadForm_smul (c : ℝ) (A : Matrix d d ℝ) (x : EuclideanSpace ℝ d) :
    euclideanQuadForm (c • A) x = c * euclideanQuadForm A x := by
  simp [euclideanQuadForm_def, real_inner_smul_right]

/-- The quadratic form is homogeneous of degree two in the vector. -/
@[simp]
theorem euclideanQuadForm_smul_right (A : Matrix d d ℝ) (c : ℝ) (x : EuclideanSpace ℝ d) :
    euclideanQuadForm A (c • x) = c ^ 2 * euclideanQuadForm A x := by
  simp only [euclideanQuadForm_def, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

/-- The quadratic form is even in the vector. -/
@[simp]
theorem euclideanQuadForm_neg_right (A : Matrix d d ℝ) (x : EuclideanSpace ℝ d) :
    euclideanQuadForm A (-x) = euclideanQuadForm A x := by
  simp [euclideanQuadForm_def]

/-- The quadratic form of a matrix is continuous. -/
@[fun_prop]
theorem continuous_euclideanQuadForm (A : Matrix d d ℝ) :
    Continuous (euclideanQuadForm A) :=
  continuous_id.inner (toEuclideanCLM (𝕜 := ℝ) A).continuous

/-- The quadratic form of a matrix is measurable. -/
@[fun_prop]
theorem measurable_euclideanQuadForm (A : Matrix d d ℝ) :
    Measurable (euclideanQuadForm A) :=
  (continuous_euclideanQuadForm A).measurable

/-- The quadratic form of the inverse of a `2 × 2` real matrix:
`⟪y, V⁻¹ y⟫ = (y₀² V₁₁ - y₀ y₁ (V₀₁ + V₁₀) + y₁² V₀₀) / det V`. Both sides are `0` when
`det V = 0`. -/
theorem inner_inv_toEuclideanLin_fin_two (V : Matrix (Fin 2) (Fin 2) ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    ⟪y, (V⁻¹).toEuclideanLin y⟫ =
      (y 0 ^ 2 * V 1 1 - y 0 * y 1 * (V 0 1 + V 1 0) + y 1 ^ 2 * V 0 0) / V.det := by
  rw [inv_def, Ring.inverse_eq_inv', adjugate_fin_two]
  simp only [Fin.isValue, smul_of, smul_cons, smul_eq_mul, mul_neg, smul_empty,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ofLp_toLpLin, mulVec, of_apply, cons_val',
    cons_val_fin_one, Fin.sum_univ_two, cons_val_zero, cons_val_one, Pi.star_apply, star_trivial,
    neg_mul]
  ring

/-- For a Hermitian `2 × 2` real matrix `V` with `det V ≠ 0`,
`⟪y, V⁻¹ y⟫ det V = y₀² V₁₁ - 2 y₀ y₁ V₀₁ + y₁² V₀₀`. -/
theorem IsHermitian.inner_inv_toEuclideanLin_mul_det_fin_two {V : Matrix (Fin 2) (Fin 2) ℝ}
    (hV : V.IsHermitian) (hd : V.det ≠ 0) (y : EuclideanSpace ℝ (Fin 2)) :
    ⟪y, (V⁻¹).toEuclideanLin y⟫ * V.det =
      y 0 ^ 2 * V 1 1 - 2 * y 0 * y 1 * V 0 1 + y 1 ^ 2 * V 0 0 := by
  have hs : V 1 0 = V 0 1 := by simpa using (hV.apply 1 0).symm
  rw [inner_inv_toEuclideanLin_fin_two, hs, div_mul_cancel₀ _ hd]
  ring

/-- The quadratic form of a positive semidefinite matrix is nonnegative. -/
theorem PosSemidef.euclideanQuadForm_nonneg {A : Matrix d d ℝ} (hA : A.PosSemidef)
    (x : EuclideanSpace ℝ d) : 0 ≤ euclideanQuadForm A x := by
  rw [euclideanQuadForm_eq_dotProduct]
  simpa using hA.dotProduct_mulVec_nonneg x.ofLp

/-- The quadratic form of a positive definite matrix is positive away from zero. -/
theorem PosDef.euclideanQuadForm_pos {A : Matrix d d ℝ} (hA : A.PosDef) {x : EuclideanSpace ℝ d}
    (hx : x ≠ 0) : 0 < euclideanQuadForm A x := by
  rw [euclideanQuadForm_eq_dotProduct]
  simpa using hA.dotProduct_mulVec_pos (x := x.ofLp) fun h ↦ hx (WithLp.ofLp_injective 2 h)

/-- The quadratic form of a positive definite matrix vanishes only at zero. -/
theorem PosDef.euclideanQuadForm_eq_zero_iff {A : Matrix d d ℝ} (hA : A.PosDef)
    {x : EuclideanSpace ℝ d} : euclideanQuadForm A x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by_contra fun hx ↦ (hA.euclideanQuadForm_pos hx).ne' h, by rintro rfl; simp⟩

/-- A real square matrix whose quadratic form satisfies `c (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A *ᵥ ξ)` for every
`ξ` stretches every vector of Euclidean space by at least `c`. No symmetry of `A` is assumed. -/
theorem mul_norm_le_norm_toEuclideanLin_of_le_dotProduct_mulVec {A : Matrix d d ℝ} {c : ℝ}
    (h : ∀ ξ : d → ℝ, c * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A *ᵥ ξ)) (v : EuclideanSpace ℝ d) :
    c * ‖v‖ ≤ ‖A.toEuclideanLin v‖ := by
  rw [← coe_toEuclideanCLM_eq_toEuclideanLin (𝕜 := ℝ), ContinuousLinearMap.coe_coe]
  refine (toEuclideanCLM (𝕜 := ℝ) A).mul_norm_le_norm_apply_of_coercive (fun z ↦ ?_) v
  simpa [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq, dotProduct, mul_comm,
    ← pow_two] using h z.ofLp

open scoped Matrix.Norms.L2Operator in
/-- For a symmetric real matrix, an absolute quadratic bound yields the corresponding
bilinear bound. -/
theorem IsSymm.abs_dotProduct_mulVec_le {A : Matrix d d ℝ} {Λ : ℝ} (hA : A.IsSymm)
    (h : ∀ ξ : EuclideanSpace ℝ d, |A.toQuadraticForm' ξ| ≤ Λ * ‖ξ‖ ^ 2)
    (η ξ : EuclideanSpace ℝ d) : |η ⬝ᵥ (A *ᵥ ξ)| ≤ Λ * ‖η‖ * ‖ξ‖ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  have hΛ : 0 ≤ Λ :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h ξ)) (by positivity)
  have hn : ‖A‖ ≤ Λ := (isHermitian_iff_isSymm.mpr hA).l2_opNorm_le_of_forall_abs_re_inner_le hΛ
    fun x ↦ by
      rw [re_inner_toEuclideanLin_self_eq_re_star_dotProduct_mulVec]
      simpa only [RCLike.re_to_real, star_trivial, toQuadraticForm'_apply] using h x
  have hbil : |η ⬝ᵥ (A *ᵥ ξ)| ≤ ‖η‖ * ‖A‖ * ‖ξ‖ := by
    simpa [Real.norm_eq_abs] using norm_star_dotProduct_mulVec_le_l2_opNorm A η.ofLp ξ.ofLp
  exact hbil.trans (by rw [mul_comm Λ]; gcongr)

end Matrix
