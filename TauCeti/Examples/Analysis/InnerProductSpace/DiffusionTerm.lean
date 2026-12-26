/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.DiffusionTerm
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Module

/-!
# Checks of the row divergence and of the contraction with a second derivative

* On the plane, the field `M x y = ⟪e₀, y⟫ x` has row divergence `e₀`: the sum runs over the
  columns `M eⱼ`, each differentiated in its own direction. The transposed contraction
  `∑ⱼ ∂ⱼ Mⱼᵢ`, in which the rows are differentiated, gives `2 e₀`.
* For `ψ x = x₀ x₁` and the matrix unit `A = e₀ ⊗ e₁`, `diffusionTerm A ψ` is `1`, although
  `Δψ = 0`.
* For the drift `-x` and a constant diffusion matrix `A`, a centred Gaussian solution of the
  Fokker–Planck equation has covariance `Σ` with `Σ' = -2 Σ + (A + Aᵀ) / 2`. The probability-flow
  field is linear with matrix `B = -1 + (1/2) A Σ⁻¹`, and a linear flow gives `Σ' = B Σ + Σ Bᵀ`. The
  two right sides agree, also when `A` is not symmetric.
-/

public section

open InnerProductSpace
open scoped Gradient Laplacian RealInnerProductSpace

namespace TauCeti.Examples.DiffusionTerm

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The standard basis of the plane. -/
noncomputable abbrev e : OrthonormalBasis (Fin 2) ℝ Plane := EuclideanSpace.basisFun (Fin 2) ℝ

/-- The field `M x y = ⟪e₀, y⟫ x` has row divergence `e₀`. -/
example (x : Plane) : rowDivergence (fun x ↦ (innerSL ℝ (e 0)).smulRight x) x = e 0 := by
  have hM : DifferentiableAt ℝ (fun x : Plane ↦ (innerSL ℝ (e 0)).smulRight x) x := by fun_prop
  rw [rowDivergence_eq_sum e hM, Fin.sum_univ_two]
  have h (j : Fin 2) : fderiv ℝ (fun y : Plane ↦ (innerSL ℝ (e 0)).smulRight y (e j)) x (e j) =
      ⟪e 0, e j⟫ • e j := by
    have : (fun y : Plane ↦ (innerSL ℝ (e 0)).smulRight y (e j)) =
        (⟪e 0, e j⟫ • ContinuousLinearMap.id ℝ Plane : Plane →L[ℝ] Plane) := by
      ext1 y
      simp
    rw [this, ContinuousLinearMap.fderiv]
    simp
  rw [h, h, e.inner_eq_ite, e.inner_eq_ite]
  simp

/-- The transposed contraction `∑ⱼ ∂ⱼ Mⱼᵢ` of the same field is `2` for `i = 0` and `0` for
`i = 1`. -/
example (x : Plane) (i : Fin 2) :
    ∑ j, fderiv ℝ (fun y : Plane ↦ ⟪e j, (innerSL ℝ (e 0)).smulRight y (e i)⟫) x (e j) =
      if i = 0 then 2 else 0 := by
  have h (j : Fin 2) :
      fderiv ℝ (fun y : Plane ↦ ⟪e j, (innerSL ℝ (e 0)).smulRight y (e i)⟫) x (e j) =
        ⟪e 0, e i⟫ := by
    have : (fun y : Plane ↦ ⟪e j, (innerSL ℝ (e 0)).smulRight y (e i)⟫) =
        (⟪e 0, e i⟫ • innerSL ℝ (e j) : Plane →L[ℝ] ℝ) := by
      ext y
      simp [inner_smul_right]
    rw [this, ContinuousLinearMap.fderiv]
    simp
  simp only [h, Fin.sum_univ_two, e.inner_eq_ite]
  fin_cases i <;> norm_num

/-- The derivative of `x ↦ x₀ x₁`. -/
private theorem fderiv_mul_coord (x : Plane) : fderiv ℝ (fun x : Plane ↦ x 0 * x 1) x =
    x 0 • EuclideanSpace.proj 1 + x 1 • EuclideanSpace.proj 0 := by
  have h (i : Fin 2) :
      HasFDerivAt (fun x : Plane ↦ x i) (EuclideanSpace.proj i : Plane →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt
  exact ((h 0).mul (h 1)).fderiv

/-- The second derivative of `x ↦ x₀ x₁`. -/
private theorem fderiv_fderiv_mul_coord (x v w : Plane) :
    fderiv ℝ (fderiv ℝ fun x : Plane ↦ x 0 * x 1) x v w = v 0 * w 1 + v 1 * w 0 := by
  let L : Plane →L[ℝ] Plane →L[ℝ] ℝ :=
    (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).smulRight (EuclideanSpace.proj 1) +
      (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).smulRight (EuclideanSpace.proj 0)
  have h : fderiv ℝ (fun x : Plane ↦ x 0 * x 1) = L := by
    ext1 x
    rw [fderiv_mul_coord]
    simp [L]
  rw [h, L.fderiv]
  simp [L]

/-- For `ψ x = x₀ x₁` and the matrix unit `e₀ ⊗ e₁`, `diffusionTerm` is `1`. -/
example (x : Plane) :
    diffusionTerm ((innerSL ℝ (e 1)).smulRight (e 0)) (fun x : Plane ↦ x 0 * x 1) x = 1 := by
  rw [diffusionTerm_eq_sum e, Fin.sum_univ_two, fderiv_fderiv_mul_coord, fderiv_fderiv_mul_coord]
  simp

/-- The function `ψ x = x₀ x₁` is harmonic. -/
example (x : Plane) : Δ (fun x : Plane ↦ x 0 * x 1) x = 0 := by
  rw [← diffusionTerm_id, diffusionTerm_eq_sum e, Fin.sum_univ_two, fderiv_fderiv_mul_coord,
    fderiv_fderiv_mul_coord]
  simp

/-- For a density `p` and the isotropic diffusion matrix `g ^ 2 • id` the row divergence of `p A` is
`g ^ 2 ∇p`. -/
example {p : Plane → ℝ} (hp : Differentiable ℝ p) (g : ℝ) (x : Plane) :
    rowDivergence (fun y ↦ p y • g ^ 2 • ContinuousLinearMap.id ℝ Plane) x = g ^ 2 • ∇ p x := by
  rw [rowDivergence_smul (hp x) (differentiableAt_const _), rowDivergence_const]
  simp

/-- The covariance of the Gaussian solutions: the two forms of `Σ'` agree for every matrix `A`. -/
example {n : Type*} [Fintype n] [DecidableEq n] (A C : Matrix n n ℝ) (hC : C.IsSymm)
    (hdet : IsUnit C.det) :
    (-1 + (1 / 2 : ℝ) • (A * C⁻¹)) * C + C * (-1 + (1 / 2 : ℝ) • (A * C⁻¹)).transpose =
      (-2 : ℝ) • C + (1 / 2 : ℝ) • (A + A.transpose) := by
  have h₁ : A * C⁻¹ * C = A := by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, mul_one]
  have h₂ : C * (A * C⁻¹).transpose = A.transpose := by
    rw [← hC.eq, ← Matrix.transpose_mul, hC.eq, h₁]
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_neg,
    Matrix.transpose_one, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, h₁, h₂, neg_mul,
    one_mul, mul_neg, mul_one]
  module

end TauCeti.Examples.DiffusionTerm
