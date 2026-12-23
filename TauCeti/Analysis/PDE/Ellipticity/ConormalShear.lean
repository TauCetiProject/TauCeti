/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Transvection
public import TauCeti.Analysis.PDE.Ellipticity.BilinearForm
import TauCeti.Analysis.InnerProductSpace.Reflection

/-!
# The conormal shear vector of a matrix

For a matrix `A` and a normal `ν` with `⟪ν, A ν⟫ ≠ 0`, the conormal shear vector
`s = A ν / ⟪ν, A ν⟫ - ν / ‖ν‖²` is orthogonal to `ν`, and the shear `x ↦ x - ⟪s, x⟫ ν` makes
the form `(ξ, η) ↦ ξᵀ A η` of a symmetric `A` invariant under the reflection in `ν⊥`. For an
elliptic matrix with constants `λ, Λ`, `‖ν‖ ‖s‖ ≤ Λ / λ`.

This is the change of variables that reduces boundary estimates for a constant symmetric matrix
at a flat boundary to the case of a matrix compatible with the odd reflection.

## Main declarations

* `TauCeti.PDE.conormalShearVector`: the conormal shear vector `A ν / ⟪ν, A ν⟫ - ν / ‖ν‖²`.
* `TauCeti.PDE.inner_conormalShearVector_right_eq_zero`: it is orthogonal to `ν`.
* `TauCeti.PDE.norm_mul_norm_conormalShearVector_le`: for elliptic `A`, `‖ν‖ ‖s‖ ≤ Λ / λ`.
* `TauCeti.PDE.norm_transvectionL_conormalShearVector_right_le` and its variants: for elliptic
  `A`, the shear along `s`, its inverse and their transposes have norm at most `1 + Λ / λ`.
* `TauCeti.PDE.matrixBilinearForm_transvectionL_conormalShearVector_reflection`: for symmetric
  `A`, the sheared form is invariant under the reflection in `ν⊥`.

The same invariance for the constant matrix `A` pulled back by a map whose derivative is the shear
is `TauCeti.PDE.matrixBilinearForm_pullbackPrincipal_reflection_of_fderiv_eq`, in
`TauCeti.Analysis.PDE.EnergyForm.ChangeOfVariables`.
-/

public section

noncomputable section

open InnerProductSpace Matrix

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **conormal shear vector** of a matrix `A` and a normal `ν`:
`s = A ν / ⟪ν, A ν⟫ - ν / ‖ν‖²`. It is orthogonal to `ν`, and the shear along it carries the
conormal direction `A ν` to a multiple of `ν`. -/
def conormalShearVector (A : Matrix ι ι ℝ) (ν : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (matrixBilinearForm A ν ν)⁻¹ • toEuclideanCLM (𝕜 := ℝ) A ν - (‖ν‖ ^ 2)⁻¹ • ν

/-- The inner product with the conormal shear vector:
`⟪s, x⟫ = xᵀ A ν / νᵀ A ν - ⟪ν, x⟫ / ‖ν‖²`. -/
theorem inner_conormalShearVector (A : Matrix ι ι ℝ) (ν x : EuclideanSpace ℝ ι) :
    ⟪conormalShearVector A ν, x⟫_ℝ =
      (matrixBilinearForm A ν ν)⁻¹ * matrixBilinearForm A x ν - (‖ν‖ ^ 2)⁻¹ * ⟪ν, x⟫_ℝ := by
  rw [conormalShearVector, inner_sub_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
    RCLike.conj_to_real, real_inner_comm, inner_toEuclideanCLM, matrixBilinearForm_apply,
    matrixBilinearForm_apply]

/-- For `νᵀ A ν ≠ 0`, the conormal shear vector is orthogonal to `ν`. -/
theorem inner_conormalShearVector_right_eq_zero {A : Matrix ι ι ℝ} {ν : EuclideanSpace ℝ ι}
    (hq : matrixBilinearForm A ν ν ≠ 0) :
    ⟪ν, conormalShearVector A ν⟫_ℝ = 0 := by
  have hν : ν ≠ 0 := by rintro rfl; simp at hq
  rw [real_inner_comm, inner_conormalShearVector, real_inner_self_eq_norm_sq,
    inv_mul_cancel₀ hq, inv_mul_cancel₀ (by positivity), sub_self]

/-- For `λ > 0`, `ν ≠ 0` and `λ ‖ξ‖² ≤ ξᵀ A ξ` for all `ξ`, the form `νᵀ A ν` is positive. -/
theorem matrixBilinearForm_self_pos {A : Matrix ι ι ℝ} {ν : EuclideanSpace ℝ ι} {lam : ℝ}
    (hlam : 0 < lam) (hν : ν ≠ 0)
    (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) :
    0 < matrixBilinearForm A ν ν := by
  have h := hA ν
  rw [toQuadraticForm'_apply, ← matrixBilinearForm_apply] at h
  exact lt_of_lt_of_le (by have := norm_pos_iff.2 hν; positivity) h

omit [DecidableEq ι] in
/-- An upper bound `|νᵀ A ν| ≤ Λ ‖ν‖ ‖ν‖` at a vector `ν ≠ 0` forces `0 ≤ Λ`. -/
theorem nonneg_of_abs_dotProduct_mulVec_le {A : Matrix ι ι ℝ} {ν : EuclideanSpace ℝ ι}
    {Lam : ℝ} (hν : ν ≠ 0) (hA' : |ν ⬝ᵥ (A *ᵥ ν)| ≤ Lam * ‖ν‖ * ‖ν‖) : 0 ≤ Lam := by
  have hν' : 0 < ‖ν‖ := norm_pos_iff.2 hν
  nlinarith [(abs_nonneg _).trans hA', mul_pos hν' hν']

/-- For `λ ‖ξ‖² ≤ ξᵀ A ξ` and `|ηᵀ A ξ| ≤ Λ ‖η‖ ‖ξ‖` with `λ > 0`, the conormal shear vector
`s` of `A` and `ν ≠ 0` satisfies `‖ν‖ ‖s‖ ≤ Λ / λ`. -/
theorem norm_mul_norm_conormalShearVector_le {A : Matrix ι ι ℝ} {ν : EuclideanSpace ℝ ι}
    {lam Lam : ℝ} (hlam : 0 < lam) (hν : ν ≠ 0)
    (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hA' : ∀ η ξ : EuclideanSpace ℝ ι, |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖) :
    ‖ν‖ * ‖conormalShearVector A ν‖ ≤ Lam / lam := by
  set s := conormalShearVector A ν
  have hν' : 0 < ‖ν‖ := norm_pos_iff.2 hν
  have hq : lam * ‖ν‖ ^ 2 ≤ matrixBilinearForm A ν ν := by
    simpa [matrixBilinearForm_apply, toQuadraticForm'_apply] using hA ν
  have hq0 := matrixBilinearForm_self_pos hlam hν hA
  -- `‖s‖² β(ν, ν) = β(s, ν)`, since `s ⊥ ν`.
  have hss : ‖s‖ ^ 2 * matrixBilinearForm A ν ν = matrixBilinearForm A s ν := by
    have hsν : ⟪ν, s⟫_ℝ = 0 := inner_conormalShearVector_right_eq_zero hq0.ne'
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [inner_conormalShearVector]
    rw [hsν, mul_zero, sub_zero]
    field_simp
  have hβ : matrixBilinearForm A s ν ≤ Lam * ‖s‖ * ‖ν‖ := by
    rw [matrixBilinearForm_apply]
    exact (le_abs_self _).trans (hA' s ν)
  have h1 : ‖s‖ * (‖s‖ * (lam * ‖ν‖ ^ 2)) ≤ ‖s‖ * (Lam * ‖ν‖) := by
    calc ‖s‖ * (‖s‖ * (lam * ‖ν‖ ^ 2)) ≤ ‖s‖ ^ 2 * matrixBilinearForm A ν ν := by
          rw [← mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_left hq (sq_nonneg _)
      _ ≤ ‖s‖ * (Lam * ‖ν‖) := by rw [hss]; linarith
  have hLam := nonneg_of_abs_dotProduct_mulVec_le hν (hA' ν ν)
  rcases eq_or_lt_of_le (norm_nonneg s) with hs | hs
  · rw [← hs, mul_zero]; exact div_nonneg hLam hlam.le
  have h2 : ‖s‖ * (lam * ‖ν‖ ^ 2) ≤ Lam * ‖ν‖ := le_of_mul_le_mul_left h1 hs
  rw [le_div_iff₀ hlam]
  nlinarith [h2, hν']

/-- For `λ ‖ξ‖² ≤ ξᵀ A ξ` and `|ηᵀ A ξ| ≤ Λ ‖η‖ ‖ξ‖` with `λ > 0` and `ν ≠ 0`, the shear
`x ↦ x + ⟪ν, x⟫ s` along the conormal shear vector `s` has norm at most `1 + Λ / λ`. -/
theorem norm_transvectionL_conormalShearVector_right_le {A : Matrix ι ι ℝ}
    {ν : EuclideanSpace ℝ ι} {lam Lam : ℝ} (hlam : 0 < lam) (hν : ν ≠ 0)
    (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hA' : ∀ η ξ : EuclideanSpace ℝ ι, |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖) :
    ‖transvectionL ν (conormalShearVector A ν)‖ ≤ 1 + Lam / lam :=
  (norm_transvectionL_le _ _).trans <| by
    linarith [norm_mul_norm_conormalShearVector_le hlam hν hA hA']

/-- For `λ ‖ξ‖² ≤ ξᵀ A ξ` and `|ηᵀ A ξ| ≤ Λ ‖η‖ ‖ξ‖` with `λ > 0` and `ν ≠ 0`, the inverse shear
`x ↦ x - ⟪ν, x⟫ s` along the conormal shear vector `s` has norm at most `1 + Λ / λ`. -/
theorem norm_transvectionL_neg_conormalShearVector_right_le {A : Matrix ι ι ℝ}
    {ν : EuclideanSpace ℝ ι} {lam Lam : ℝ} (hlam : 0 < lam) (hν : ν ≠ 0)
    (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hA' : ∀ η ξ : EuclideanSpace ℝ ι, |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖) :
    ‖transvectionL ν (-conormalShearVector A ν)‖ ≤ 1 + Lam / lam :=
  (norm_transvectionL_le _ _).trans <| by
    rw [norm_neg]; linarith [norm_mul_norm_conormalShearVector_le hlam hν hA hA']

/-- For `λ ‖ξ‖² ≤ ξᵀ A ξ` and `|ηᵀ A ξ| ≤ Λ ‖η‖ ‖ξ‖` with `λ > 0` and `ν ≠ 0`, the transposed shear
`x ↦ x + ⟪s, x⟫ ν` along the conormal shear vector `s` has norm at most `1 + Λ / λ`. -/
theorem norm_transvectionL_conormalShearVector_left_le {A : Matrix ι ι ℝ}
    {ν : EuclideanSpace ℝ ι} {lam Lam : ℝ} (hlam : 0 < lam) (hν : ν ≠ 0)
    (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hA' : ∀ η ξ : EuclideanSpace ℝ ι, |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖) :
    ‖transvectionL (conormalShearVector A ν) ν‖ ≤ 1 + Lam / lam :=
  (norm_transvectionL_le _ _).trans <| by
    rw [mul_comm]; linarith [norm_mul_norm_conormalShearVector_le hlam hν hA hA']

/-- For `λ ‖ξ‖² ≤ ξᵀ A ξ` and `|ηᵀ A ξ| ≤ Λ ‖η‖ ‖ξ‖` with `λ > 0` and `ν ≠ 0`, the transposed
inverse shear `x ↦ x - ⟪s, x⟫ ν` along the conormal shear vector `s` has norm at most
`1 + Λ / λ`. -/
theorem norm_transvectionL_neg_conormalShearVector_left_le {A : Matrix ι ι ℝ}
    {ν : EuclideanSpace ℝ ι} {lam Lam : ℝ} (hlam : 0 < lam) (hν : ν ≠ 0)
    (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hA' : ∀ η ξ : EuclideanSpace ℝ ι, |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖) :
    ‖transvectionL (-conormalShearVector A ν) ν‖ ≤ 1 + Lam / lam :=
  (norm_transvectionL_le _ _).trans <| by
    rw [norm_neg, mul_comm]; linarith [norm_mul_norm_conormalShearVector_le hlam hν hA hA']

/-- **The sheared form is invariant under the reflection.** For symmetric `A` with `⟪ν, A ν⟫ ≠ 0`
and `M x = x - ⟪s, x⟫ ν`, `s` the conormal shear vector, the form `(ξ, η) ↦ ⟪M ξ, A M η⟫` is
invariant under the reflection `R` in `ν⊥`. -/
theorem matrixBilinearForm_transvectionL_conormalShearVector_reflection {A : Matrix ι ι ℝ}
    {ν : EuclideanSpace ℝ ι} (hq : matrixBilinearForm A ν ν ≠ 0)
    (hAs : ∀ η ξ : EuclideanSpace ℝ ι, matrixBilinearForm A η ξ = matrixBilinearForm A ξ η)
    (ξ η : EuclideanSpace ℝ ι) :
    matrixBilinearForm A (transvectionL (conormalShearVector A ν) (-ν) ((ℝ ∙ ν)ᗮ.reflection ξ))
        (transvectionL (conormalShearVector A ν) (-ν) ((ℝ ∙ ν)ᗮ.reflection η)) =
      matrixBilinearForm A (transvectionL (conormalShearVector A ν) (-ν) ξ)
        (transvectionL (conormalShearVector A ν) (-ν) η) := by
  have hν : ν ≠ 0 := by rintro rfl; simp at hq
  have hsν : ⟪conormalShearVector A ν, ν⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact inner_conormalShearVector_right_eq_zero hq
  have : ‖ν‖ ^ 2 ≠ 0 := by positivity
  have hM : ∀ x, transvectionL (conormalShearVector A ν) (-ν) x =
      x - ⟪conormalShearVector A ν, x⟫_ℝ • ν := fun x => by
    rw [transvectionL_apply, smul_neg, sub_eq_add_neg]
  simp only [hM, reflection_orthogonal_singleton_apply_div_norm_sq, map_sub, map_smul,
    sub_apply, smul_apply, inner_sub_right,
    inner_smul_right, hsν, smul_eq_mul, inner_conormalShearVector]
  rw [hAs ν η]
  field_simp
  ring

end PDE

end TauCeti
