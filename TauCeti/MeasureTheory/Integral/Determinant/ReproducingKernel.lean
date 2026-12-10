/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Integrating a point out of a determinant of a reproducing kernel

Let `K : E → E → 𝕜` be a reproducing kernel for `μ`, `∫ K x z * K z y dμ(z) = K x y`, with
integrable diagonal. Integrating the first point `z` out of the kernel determinant
`det [K (xᵢ, xⱼ)]` at `(z, y₁, …, yₙ)` gives `(∫ K z z dμ - n) * det [K (yᵢ, yⱼ)]`. The
determinant is expanded along its first row and column
(`Matrix.det_succ_eq_mul_det_sub_sum_mul_adjugate`): the corner term integrates to
`∫ K z z dμ` times the complementary minor `A = [K (yᵢ, yⱼ)]`, and by the reproducing property the
border term integrates to `trace (A * adj A) = n * det A`.

For the projection kernel of an orthonormal family of `r` functions the diagonal integrates to
`r`, so the factor is `r - n`. Iterating integrates the density of a finite determinantal ensemble
down to its correlation functions.

## Main results

* `TauCeti.integrable_det_submatrix_cons`: the kernel determinant is integrable in its first point.
* `TauCeti.integral_det_submatrix_cons`: integrating out the first point.

## References

* M. L. Mehta, *Random Matrices*, 3rd ed., Elsevier (2004), Theorem 5.1.4.
* J. B. Hough, M. Krishnapur, Y. Peres and B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, AMS University Lecture Series 51 (2009), Exercise 4.5.2.
-/

public section

open MeasureTheory Matrix

namespace TauCeti

variable {E 𝕜 : Type*} [RCLike 𝕜]

/-- The bordered expansion of a kernel determinant at a tuple starting with `z`. -/
private theorem det_submatrix_cons_eq {n : ℕ} (K : E → E → 𝕜) (z : E) (y : Fin n → E) :
    ((Matrix.of K).submatrix (Fin.cons z y) (Fin.cons z y)).det =
      K z z * ((Matrix.of K).submatrix y y).det -
        ∑ i, ∑ j, K (y i) z * K z (y j) * ((Matrix.of K).submatrix y y).adjugate j i := by
  rw [det_succ_eq_mul_det_sub_sum_mul_adjugate]
  have h : ((Matrix.of K).submatrix (Fin.cons z y) (Fin.cons z y)).submatrix Fin.succ Fin.succ =
      (Matrix.of K).submatrix y y := by
    ext i j
    simp
  simp [h]

variable [MeasurableSpace E] {μ : Measure E} {K : E → E → 𝕜}

/-- A kernel determinant of a kernel with integrable diagonal and integrable products
`z ↦ K x z * K z y` is integrable in its first point. -/
theorem integrable_det_submatrix_cons (hK : ∀ x y, Integrable (fun z ↦ K x z * K z y) μ)
    (hdiag : Integrable (fun z ↦ K z z) μ) {n : ℕ} (y : Fin n → E) :
    Integrable (fun z ↦ ((Matrix.of K).submatrix (Fin.cons z y) (Fin.cons z y)).det) μ := by
  simp_rw [det_submatrix_cons_eq]
  exact (hdiag.mul_const _).sub (integrable_finsetSum _ fun _ _ ↦
    integrable_finsetSum _ fun _ _ ↦ (hK _ _).mul_const _)

/-- **Integrating a point out of a reproducing-kernel determinant.** If
`∫ K x z * K z y dμ(z) = K x y` for all `x` and `y`, then integrating the first point out of the
kernel determinant at `(z, y₁, …, yₙ)` gives `(∫ K z z dμ - n)` times the kernel determinant at
`(y₁, …, yₙ)`. -/
theorem integral_det_submatrix_cons (hK : ∀ x y, Integrable (fun z ↦ K x z * K z y) μ)
    (hrep : ∀ x y, ∫ z, K x z * K z y ∂μ = K x y) (hdiag : Integrable (fun z ↦ K z z) μ)
    {n : ℕ} (y : Fin n → E) :
    ∫ z, ((Matrix.of K).submatrix (Fin.cons z y) (Fin.cons z y)).det ∂μ =
      ((∫ z, K z z ∂μ) - n) * ((Matrix.of K).submatrix y y).det := by
  simp_rw [det_submatrix_cons_eq]
  rw [integral_sub (hdiag.mul_const _) (integrable_finsetSum _ fun _ _ ↦
    integrable_finsetSum _ fun _ _ ↦ (hK _ _).mul_const _), integral_mul_const,
    integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦ (hK _ _).mul_const _]
  simp_rw [integral_finsetSum _ fun _ _ ↦ (hK _ _).mul_const _, integral_mul_const, hrep]
  have htr : ∑ i, ∑ j, K (y i) (y j) * ((Matrix.of K).submatrix y y).adjugate j i =
      n * ((Matrix.of K).submatrix y y).det := by
    have := congrArg Matrix.trace (mul_adjugate ((Matrix.of K).submatrix y y))
    simpa [Matrix.trace, Matrix.mul_apply] using this
  rw [htr]
  ring

end TauCeti
