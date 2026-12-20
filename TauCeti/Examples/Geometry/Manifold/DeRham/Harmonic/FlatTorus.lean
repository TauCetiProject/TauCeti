/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic.FlatTorus

import TauCeti.Analysis.SpecialFunctions.Trigonometric.TwoPiMul

/-!
# Examples: harmonic representatives, Green operator and primitive selector on the flat torus

On the flat two-torus `T² = ℝ² / ℤ²` (`TauCeti.FlatTorus 2`), with its flat metric and standard
orientation, consider the Fourier mode `η = cos(2πx₀) dx₀ ∧ dx₁`
(`TauCeti.FlatTorus.cosVolumeForm`) and the one-form `(2π)⁻¹ sin(2πx₀) dx₁`
(`TauCeti.FlatTorus.sinDxOne`). By the computations of
`TauCeti.Geometry.Manifold.Riemannian.FlatTorus.CoordinateForm`, `Δη = 4π² η`
(`TauCeti.FlatTorus.hodgeLaplacian_cosVolumeForm`), and `η = d((2π)⁻¹ sin(2πx₀) dx₁)` is exact
(`TauCeti.FlatTorus.mextDerivₗ_sinDxOne`), so its harmonic part vanishes
(`TauCeti.FlatTorus.harmonicProjectionTop_cosVolumeForm`). Hence the Green operator of
`TauCeti.Geometry.Manifold.DeRham.Harmonic.TopDegree` is `G η = (4π²)⁻¹ η`
(`TauCeti.FlatTorus.greenOperatorTop_cosVolumeForm`), and the primitive selector `S = d* ∘ G`
gives the coexact primitive

`S η = d*((4π²)⁻¹ η) = (2π)⁻¹ sin(2πx₀) dx₁`

(`TauCeti.FlatTorus.primitiveSelectorTop_cosVolumeForm`). Its exterior derivative is `η`
(`TauCeti.FlatTorus.mextDerivₗ_sinDxOne`), so `d(S η) = η`.
With the codifferential's sign convention `S η` is thus a primitive of `η`; with the opposite sign
it would be `-(2π)⁻¹ sin(2πx₀) dx₁`, whose exterior derivative is `-η`. In the angles `θ = 2πx₀`,
`φ = 2πx₁` the form `η` is `(4π²)⁻¹ cos θ dθ ∧ dφ` and `S η` is `(4π²)⁻¹ sin θ dφ`, which is the
corresponding statement on `(ℝ / 2πℤ)²` after rescaling to `ℝ² / ℤ²`.

Since `cos(2πx₀) dx₀ ∧ dx₁` is exact and `dx₀ ∧ dx₁` is harmonic, the harmonic projection of
`(1 + s cos(2πx₀)) dx₀ ∧ dx₁` (`TauCeti.FlatTorus.oneAddMulCosVolumeForm s`) is `dx₀ ∧ dx₁` for
every `s` (`TauCeti.FlatTorus.harmonicProjectionTop_oneAddMulCosVolumeForm`). So along the path of
area forms `(1 + (t / 2) cos(2πx₀)) dx₀ ∧ dx₁`, `|t| < 2`, the harmonic part is constant, the
hypothesis of Moser's argument, while along `(1 + t) dx₀ ∧ dx₁` it is `(1 + t) dx₀ ∧ dx₁`
(`TauCeti.FlatTorus.harmonicProjectionTop_funVolumeForm_const`).

In degree one, the closed form `(1 + cos(2πx₀)) dx₀` (`TauCeti.FlatTorus.oneAddCosDxZero`) is
`dx₀ + d((2π)⁻¹ sin(2πx₀))` (`TauCeti.FlatTorus.oneAddCosDxZero_eq_add_mextDerivₗ`), so it is
cohomologous to the harmonic form `dx₀`, which is its harmonic projection
(`TauCeti.FlatTorus.harmonicProjection_oneAddCosDxZero`). The harmonic representative is unique,
but the closed representatives are not, even up to finitely many parameters: in positive dimension
the exact one-forms `cos(2πjx₀) dx₀ = d((2πj)⁻¹ sin(2πjx₀))`, `j ≥ 1`, are eigenforms of the Hodge
Laplacian for distinct eigenvalues `4π²j²`, so the exact one-forms form an infinite-dimensional
space (`TauCeti.FlatTorus.not_finiteDimensional_exactForms_one`). On the flat circle `ℝ / ℤ` every
one-form is closed (`TauCeti.mem_closedForms_top`) and `d*(g dx) = -g'`
(`TauCeti.FlatTorus.codifferential_funDx`); the closed and coclosed one-forms are the constant
multiples of `dx` (`TauCeti.FlatTorus.harmonicForms_eq_range_constForm`), a line, as `b₁(S¹) = 1`
predicts. Without the coclosed condition every de Rham class of one-forms on the circle has an
infinite-dimensional affine space of representatives.

## Main definitions

* `TauCeti.FlatTorus.cosVolumeForm`: the two-form `cos(2πx₀) dx₀ ∧ dx₁`.
* `TauCeti.FlatTorus.sinDxOne`: the one-form `(2π)⁻¹ sin(2πx₀) dx₁`.
* `TauCeti.FlatTorus.oneAddMulCosVolumeForm s`: the two-form `(1 + s cos(2πx₀)) dx₀ ∧ dx₁`.
* `TauCeti.FlatTorus.oneAddCosDxZero`: the one-form `(1 + cos(2πx₀)) dx₀`.
* `TauCeti.FlatTorus.sinCoordZero`: the function `(2π)⁻¹ sin(2πx₀)`.

## Main results

* `TauCeti.FlatTorus.greenOperatorTop_cosVolumeForm`: `G η = (4π²)⁻¹ η`.
* `TauCeti.FlatTorus.primitiveSelectorTop_cosVolumeForm`: `S η = (2π)⁻¹ sin(2πx₀) dx₁`.
* `TauCeti.FlatTorus.harmonicProjectionTop_oneAddMulCosVolumeForm`: the harmonic part of
  `(1 + s cos(2πx₀)) dx₀ ∧ dx₁` is `dx₀ ∧ dx₁`.
* `TauCeti.FlatTorus.harmonicProjection_oneAddCosDxZero`: the harmonic part of
  `(1 + cos(2πx₀)) dx₀` is `dx₀`.
* `TauCeti.FlatTorus.not_finiteDimensional_exactForms_one`: the exact one-forms of the flat torus
  form an infinite-dimensional space.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), Chapter 6 (the Hodge theorem) and §6.10 (the Green operator).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press
  (2017), §3.2 (Moser's argument).
-/

public section

noncomputable section

open Real TauCeti.Manifold.Orientation
open scoped Manifold ContDiff

namespace TauCeti

local notation "ℝ^" n => EuclideanSpace ℝ (Fin n)

namespace FlatTorus

/-- The Fourier mode `η = cos(2πx₀) dx₀ ∧ dx₁` on the flat torus. -/
def cosVolumeForm : SmoothForm 𝓘(ℝ, ℝ^2) (FlatTorus 2) ℝ 2 :=
  funVolumeForm (fun t ↦ cos (2 * π * t)) (by fun_prop) cos_two_pi_mul_add_one

/-- The one-form `(2π)⁻¹ sin(2πx₀) dx₁` on the flat torus, the coexact primitive of
`TauCeti.FlatTorus.cosVolumeForm`. -/
def sinDxOne : SmoothForm 𝓘(ℝ, ℝ^2) (FlatTorus 2) ℝ 1 :=
  funDxOne (fun t ↦ sin (2 * π * t) / (2 * π)) (by fun_prop)
    fun t ↦ congrArg (· / (2 * π)) (sin_two_pi_mul_add_one t)

/-- The two-form `(1 + s cos(2πx₀)) dx₀ ∧ dx₁` on the flat torus. -/
def oneAddMulCosVolumeForm (s : ℝ) : SmoothForm 𝓘(ℝ, ℝ^2) (FlatTorus 2) ℝ 2 :=
  funVolumeForm (fun t ↦ 1 + s * cos (2 * π * t)) (by fun_prop)
    fun t ↦ congrArg (1 + s * ·) (cos_two_pi_mul_add_one t)

private theorem deriv_cos_mul (a : ℝ) :
    deriv (fun t : ℝ ↦ cos (a * t)) = fun t ↦ -a * sin (a * t) := by
  funext t
  have h := ((hasDerivAt_id t).const_mul a).cos
  simp only [id, mul_one] at h
  rw [h.deriv]
  ring

private theorem deriv_neg_mul_sin_mul (a : ℝ) :
    deriv (fun t : ℝ ↦ -a * sin (a * t)) = fun t ↦ -a ^ 2 * cos (a * t) := by
  funext t
  have h := (((hasDerivAt_id t).const_mul a).sin).const_mul (-a)
  simp only [id, mul_one] at h
  rw [h.deriv]
  ring

private theorem deriv_sin_mul_div {a : ℝ} (ha : a ≠ 0) :
    deriv (fun t : ℝ ↦ sin (a * t) / a) = fun t ↦ cos (a * t) := by
  funext t
  have h := (((hasDerivAt_id t).const_mul a).sin).div_const a
  simp only [id, mul_one] at h
  rw [h.deriv]
  field_simp

/-- `-(2π) sin(2πx₀) dx₁`, the codifferential of `cos(2πx₀) dx₀ ∧ dx₁` up to sign, is `-4π²` times
`(2π)⁻¹ sin(2πx₀) dx₁`. -/
private theorem funDxOne_neg_mul_sin_eq_smul :
    funDxOne (fun t ↦ -(2 * π) * sin (2 * π * t)) (by fun_prop)
        (fun t ↦ congrArg (-(2 * π) * ·) (sin_two_pi_mul_add_one t)) =
      -(4 * π ^ 2) • sinDxOne :=
  funDxOne_eq_smul _ _ _ _ _ fun t ↦ by field_simp; ring

/-- `cos(2πx₀) dx₀ ∧ dx₁ = d((2π)⁻¹ sin(2πx₀) dx₁)` on the flat torus. -/
theorem mextDerivₗ_sinDxOne : mextDerivₗ 𝓘(ℝ, ℝ^2) 1 sinDxOne = cosVolumeForm :=
  mextDerivₗ_funDxOne _ _ _ _ (deriv_sin_mul_div (by positivity))

/-- **The Hodge Laplacian of `cos(2πx₀) dx₀ ∧ dx₁`** on the flat torus is `4π²` times it. -/
theorem hodgeLaplacian_cosVolumeForm :
    SmoothForm.hodgeLaplacian (orientation 2) (by norm_num : 1 + 1 + 0 = 2) cosVolumeForm =
      (4 * π ^ 2) • cosVolumeForm := by
  rw [cosVolumeForm, hodgeLaplacian_funVolumeForm _ _ (by fun_prop)
      (fun t ↦ congrArg (-(2 * π) * ·) (sin_two_pi_mul_add_one t)) (by fun_prop)
      (fun t ↦ congrArg (-(4 * π ^ 2) * ·) (cos_two_pi_mul_add_one t)) (deriv_cos_mul (2 * π))
      ((deriv_neg_mul_sin_mul (2 * π)).trans <| funext fun t ↦
        show -(2 * π) ^ 2 * cos (2 * π * t) = -(4 * π ^ 2) * cos (2 * π * t) by ring),
    neg_eq_iff_eq_neg, funVolumeForm_eq_smul _ _ _ _ (-(4 * π ^ 2)) fun _ ↦ rfl]
  exact neg_smul (M := SmoothForm 𝓘(ℝ, ℝ^2) (FlatTorus 2) ℝ 2) _ _

/-- `cos(2πx₀) dx₀ ∧ dx₁` is exact, so its harmonic projection vanishes. -/
theorem harmonicProjectionTop_cosVolumeForm :
    harmonicProjectionTop (orientation 2) (by norm_num : 1 + 1 + 0 = 2) cosVolumeForm = 0 :=
  (harmonicProjectionTop_eq_zero_iff _ _).2 ((exactForms_succ _ 1).ge ⟨_, mextDerivₗ_sinDxOne⟩)

/-- **The Green operator of `cos(2πx₀) dx₀ ∧ dx₁`** on the flat torus is `(4π²)⁻¹` times it. -/
theorem greenOperatorTop_cosVolumeForm :
    greenOperatorTop (orientation 2) (by norm_num : 1 + 1 + 0 = 2) cosVolumeForm =
      (4 * π ^ 2)⁻¹ • cosVolumeForm := by
  refine (greenOperatorTop_eq_iff _ _).2 ⟨?_, ?_⟩
  · rw [map_smul, harmonicProjectionTop_cosVolumeForm, smul_zero]
  · rw [map_smul, hodgeLaplacian_cosVolumeForm, smul_smul,
      inv_mul_cancel₀ (by positivity), one_smul, harmonicProjectionTop_cosVolumeForm,
      Submodule.coe_zero, sub_zero]

/-- **The primitive selector of `cos(2πx₀) dx₀ ∧ dx₁`** on the flat torus is the coexact primitive
`(2π)⁻¹ sin(2πx₀) dx₁`: `S η = d*(G η) = d*((4π²)⁻¹ η)`. -/
theorem primitiveSelectorTop_cosVolumeForm :
    primitiveSelectorTop (orientation 2) (by norm_num : 1 + 1 + 0 = 2) cosVolumeForm =
      sinDxOne := by
  rw [primitiveSelectorTop_apply, greenOperatorTop_cosVolumeForm, map_smul, cosVolumeForm,
    codifferential_funVolumeForm _ _ (by fun_prop)
      (fun t ↦ congrArg (-(2 * π) * ·) (sin_two_pi_mul_add_one t)) (deriv_cos_mul (2 * π)),
    funDxOne_neg_mul_sin_eq_smul, smul_neg, smul_smul, ← neg_smul,
    show -((4 * π ^ 2)⁻¹ * -(4 * π ^ 2)) = 1 by field_simp]
  exact one_smul ℝ _

/-- **The harmonic part of `(1 + s cos(2πx₀)) dx₀ ∧ dx₁`** on the flat torus is `dx₀ ∧ dx₁`, for
every `s`. -/
theorem harmonicProjectionTop_oneAddMulCosVolumeForm (s : ℝ) :
    (harmonicProjectionTop (orientation 2) (by norm_num : 1 + 1 + 0 = 2)
        (oneAddMulCosVolumeForm s) : SmoothForm 𝓘(ℝ, ℝ^2) (FlatTorus 2) ℝ 2) =
      funVolumeForm (fun _ ↦ 1) contDiff_const (fun _ ↦ rfl) := by
  rw [oneAddMulCosVolumeForm, funVolumeForm_eq_add _ _ contDiff_const (fun _ ↦ rfl)
      (g₂ := fun t ↦ s * cos (2 * π * t)) (by fun_prop)
      (fun t ↦ congrArg (s * ·) (cos_two_pi_mul_add_one t)) fun _ ↦ rfl,
    funVolumeForm_eq_smul (g := fun t ↦ s * cos (2 * π * t)) _ _ (by fun_prop)
      cos_two_pi_mul_add_one s fun _ ↦ rfl,
    map_add, map_smul, ← cosVolumeForm, harmonicProjectionTop_cosVolumeForm, smul_zero, add_zero,
    harmonicProjectionTop_funVolumeForm_const]

/-! ### A closed one-form on the flat two-torus and its harmonic representative -/

/-- The one-form `(1 + cos(2πx₀)) dx₀` on the flat two-torus. -/
def oneAddCosDxZero : SmoothForm 𝓘(ℝ, ℝ^2) (FlatTorus 2) ℝ 1 :=
  funDx 0 (fun t ↦ 1 + cos (2 * π * t)) (by fun_prop)
    fun t ↦ congrArg (1 + ·) (cos_two_pi_mul_add_one t)

/-- The function `(2π)⁻¹ sin(2πx₀)` on the flat two-torus. -/
def sinCoordZero : SmoothForm 𝓘(ℝ, ℝ^2) (FlatTorus 2) ℝ 0 :=
  funCoord 0 (fun t ↦ sin (2 * π * t) / (2 * π)) (by fun_prop)
    fun t ↦ congrArg (· / (2 * π)) (sin_two_pi_mul_add_one t)

/-- `(1 + cos(2πx₀)) dx₀ = dx₀ + d((2π)⁻¹ sin(2πx₀))` on the flat two-torus, so the closed form
`(1 + cos(2πx₀)) dx₀` is cohomologous to `dx₀`. -/
theorem oneAddCosDxZero_eq_add_mextDerivₗ :
    oneAddCosDxZero =
      funDx 0 (fun _ ↦ 1) contDiff_const (fun _ ↦ rfl) + mextDerivₗ 𝓘(ℝ, ℝ^2) 0 sinCoordZero := by
  rw [sinCoordZero, mextDerivₗ_funCoord 0 _ _ (g' := fun t ↦ cos (2 * π * t)) (by fun_prop)
    cos_two_pi_mul_add_one (deriv_sin_mul_div (by positivity))]
  exact funDx_eq_add 0 _ _ contDiff_const (fun _ ↦ rfl) _ _ fun _ ↦ rfl

/-- **The harmonic representative of `(1 + cos(2πx₀)) dx₀`** on the flat two-torus is `dx₀`:
the harmonic projection of `(1 + cos(2πx₀)) dx₀` is `dx₀`, which differs from it by the exact form
`d((2π)⁻¹ sin(2πx₀))` (`TauCeti.FlatTorus.oneAddCosDxZero_eq_add_mextDerivₗ`). -/
theorem harmonicProjection_oneAddCosDxZero :
    (harmonicProjection (orientation 2) (by norm_num : 0 + 1 + 1 + 0 = 2)
        (by norm_num : 0 + 1 + 1 = 2) oneAddCosDxZero : SmoothForm 𝓘(ℝ, ℝ^2) (FlatTorus 2) ℝ 1) =
      funDx 0 (fun _ ↦ 1) contDiff_const (fun _ ↦ rfl) := by
  rw [oneAddCosDxZero_eq_add_mextDerivₗ, map_add, harmonicProjection_mextDerivₗ, add_zero]
  exact coe_harmonicProjection_of_mem _ _ _ (funDx_const_mem_harmonicForms 0 _ 1)

/-! ### The exact one-forms of the flat torus -/

private theorem cos_mul_add_one (j : ℕ) (t : ℝ) :
    cos (2 * π * (j + 1) * (t + 1)) = cos (2 * π * (j + 1) * t) := by
  rw [show 2 * π * (j + 1) * (t + 1) = 2 * π * (j + 1) * t + ((j + 1 : ℕ) : ℝ) * (2 * π) by
    push_cast; ring]
  exact cos_add_nat_mul_two_pi _ _

private theorem sin_mul_add_one (j : ℕ) (t : ℝ) :
    sin (2 * π * (j + 1) * (t + 1)) = sin (2 * π * (j + 1) * t) := by
  rw [show 2 * π * (j + 1) * (t + 1) = 2 * π * (j + 1) * t + ((j + 1 : ℕ) : ℝ) * (2 * π) by
    push_cast; ring]
  exact sin_add_nat_mul_two_pi _ _

/-- The one-form `cos(2π(j + 1)xᵢ) dxᵢ` on the flat torus. -/
private def cosDx {n : ℕ} (i : Fin n) (j : ℕ) : SmoothForm 𝓘(ℝ, ℝ^n) (FlatTorus n) ℝ 1 :=
  funDx i (fun t ↦ cos (2 * π * (j + 1) * t)) (by fun_prop) (cos_mul_add_one j)

/-- `cos(2π(j + 1)xᵢ) dxᵢ = d((2π(j + 1))⁻¹ sin(2π(j + 1)xᵢ))` is exact. -/
private theorem cosDx_mem_exactForms {n : ℕ} (i : Fin n) (j : ℕ) :
    cosDx i j ∈ exactForms 𝓘(ℝ, ℝ^n) (FlatTorus n) 1 :=
  (exactForms_succ _ 0).ge ⟨funCoord i (fun t ↦ sin (2 * π * (j + 1) * t) / (2 * π * (j + 1)))
    (by fun_prop) (fun t ↦ congrArg (· / (2 * π * (j + 1))) (sin_mul_add_one j t)),
    mextDerivₗ_funCoord i _ _ _ _ (deriv_sin_mul_div (by positivity))⟩

/-- `cos(2π(j + 1)xᵢ) dxᵢ` is an eigenform of the Hodge Laplacian for the eigenvalue
`(2π(j + 1))²`. -/
private theorem hasEigenvector_hodgeLaplacian_cosDx {n l : ℕ} (i : Fin n) (hl : 1 + l = n)
    (j : ℕ) : Module.End.HasEigenvector (SmoothForm.hodgeLaplacian (orientation n) hl)
      ((2 * π * (j + 1)) ^ 2) (cosDx i j) := by
  refine ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h ↦ ?_⟩
  · rw [cosDx, hodgeLaplacian_funDx i _ _ hl (by fun_prop)
        (fun t ↦ congrArg (-(2 * π * (j + 1)) ^ 2 * ·) (cos_mul_add_one j t))
        (deriv_cos_mul _) (deriv_neg_mul_sin_mul _),
      funDx_eq_smul i _ _ (by fun_prop) (cos_mul_add_one j) _ fun _ ↦ rfl]
    exact (neg_smul (M := SmoothForm 𝓘(ℝ, ℝ^n) (FlatTorus n) ℝ 1) _ _).symm.trans
      (congrArg (· • _) (neg_neg _))
  · -- At `t = 0` the coefficient is `cos 0 = 1`.
    simpa using (funDx_eq_zero_iff i _ _).1 h 0

/-- **The exact one-forms of the flat torus form an infinite-dimensional space.** In positive
dimension the exact forms `cos(2πjx₀) dx₀ = d((2πj)⁻¹ sin(2πjx₀))`, `j ≥ 1`, are eigenforms of the
Hodge Laplacian for the distinct eigenvalues `4π²j²`, so they are linearly independent.

On the flat circle `ℝ / ℤ`, where every one-form is closed (`TauCeti.mem_closedForms_top`), a
closed one-form is therefore determined by its de Rham class only up to this
infinite-dimensional space, while its harmonic representative, a constant multiple of `dx`, is
unique (`TauCeti.FlatTorus.finrank_harmonicForms`). -/
theorem not_finiteDimensional_exactForms_one {n : ℕ} [NeZero n] :
    ¬ FiniteDimensional ℝ (exactForms 𝓘(ℝ, ℝ^n) (FlatTorus n) 1) := by
  intro _
  have hl : 1 + (n - 1) = n := by have := NeZero.pos n; omega
  let i : Fin n := ⟨0, NeZero.pos n⟩
  -- The eigenvalues `(2π(j + 1))²` are distinct.
  have hinj : Function.Injective fun j : ℕ ↦ (2 * π * (j + 1)) ^ 2 := fun j k h ↦ by
    have h' := (sq_eq_sq₀ (by positivity) (by positivity)).1 h
    exact Nat.cast_injective (add_right_cancel (mul_left_cancel₀ (by positivity : 2 * π ≠ 0) h'))
  have hli := Module.End.eigenvectors_linearIndependent'
    (SmoothForm.hodgeLaplacian (orientation n) hl) _ hinj _
    (hasEigenvector_hodgeLaplacian_cosDx i hl)
  have hli' : LinearIndependent ℝ fun j ↦
      (⟨cosDx i j, cosDx_mem_exactForms i j⟩ : exactForms 𝓘(ℝ, ℝ^n) (FlatTorus n) 1) :=
    LinearIndependent.of_comp (exactForms 𝓘(ℝ, ℝ^n) (FlatTorus n) 1).subtype hli
  have := hli'.finite
  exact not_finite ℕ

end FlatTorus

end TauCeti
