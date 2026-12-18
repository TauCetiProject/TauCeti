/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic.FlatTorus

/-!
# Examples: the Green operator and the primitive selector of a Fourier mode on the flat torus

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

## Main definitions

* `TauCeti.FlatTorus.cosVolumeForm`: the two-form `cos(2πx₀) dx₀ ∧ dx₁`.
* `TauCeti.FlatTorus.sinDxOne`: the one-form `(2π)⁻¹ sin(2πx₀) dx₁`.
* `TauCeti.FlatTorus.oneAddMulCosVolumeForm s`: the two-form `(1 + s cos(2πx₀)) dx₀ ∧ dx₁`.

## Main results

* `TauCeti.FlatTorus.greenOperatorTop_cosVolumeForm`: `G η = (4π²)⁻¹ η`.
* `TauCeti.FlatTorus.primitiveSelectorTop_cosVolumeForm`: `S η = (2π)⁻¹ sin(2πx₀) dx₁`.
* `TauCeti.FlatTorus.harmonicProjectionTop_oneAddMulCosVolumeForm`: the harmonic part of
  `(1 + s cos(2πx₀)) dx₀ ∧ dx₁` is `dx₀ ∧ dx₁`.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §6.10 (the Green operator).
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

/-- `t ↦ cos(2πt)` has period one. -/
private theorem cos_two_pi_mul_add_one (t : ℝ) : cos (2 * π * (t + 1)) = cos (2 * π * t) := by
  simp [mul_add]

/-- `t ↦ sin(2πt)` has period one. -/
private theorem sin_two_pi_mul_add_one (t : ℝ) : sin (2 * π * (t + 1)) = sin (2 * π * t) := by
  simp [mul_add]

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

private theorem deriv_cos_two_pi_mul :
    deriv (fun t : ℝ ↦ cos (2 * π * t)) = fun t ↦ -(2 * π) * sin (2 * π * t) := by
  funext t
  have h := ((hasDerivAt_id t).const_mul (2 * π)).cos
  simp only [id, mul_one] at h
  rw [h.deriv]
  ring

private theorem deriv_neg_mul_sin_two_pi_mul :
    deriv (fun t : ℝ ↦ -(2 * π) * sin (2 * π * t)) = fun t ↦ -(4 * π ^ 2) * cos (2 * π * t) := by
  funext t
  have h := (((hasDerivAt_id t).const_mul (2 * π)).sin).const_mul (-(2 * π))
  simp only [id, mul_one] at h
  rw [h.deriv]
  ring

private theorem deriv_sin_two_pi_mul_div :
    deriv (fun t : ℝ ↦ sin (2 * π * t) / (2 * π)) = fun t ↦ cos (2 * π * t) := by
  funext t
  have h := (((hasDerivAt_id t).const_mul (2 * π)).sin).div_const (2 * π)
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
  mextDerivₗ_funDxOne _ _ _ _ deriv_sin_two_pi_mul_div

/-- **The Hodge Laplacian of `cos(2πx₀) dx₀ ∧ dx₁`** on the flat torus is `4π²` times it. -/
theorem hodgeLaplacian_cosVolumeForm :
    SmoothForm.hodgeLaplacian (orientation 2) (by norm_num : 1 + 1 + 0 = 2) cosVolumeForm =
      (4 * π ^ 2) • cosVolumeForm := by
  rw [cosVolumeForm, hodgeLaplacian_funVolumeForm _ _ (by fun_prop)
      (fun t ↦ congrArg (-(2 * π) * ·) (sin_two_pi_mul_add_one t)) (by fun_prop)
      (fun t ↦ congrArg (-(4 * π ^ 2) * ·) (cos_two_pi_mul_add_one t)) deriv_cos_two_pi_mul
      deriv_neg_mul_sin_two_pi_mul,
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
      (fun t ↦ congrArg (-(2 * π) * ·) (sin_two_pi_mul_add_one t)) deriv_cos_two_pi_mul,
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

end FlatTorus

end TauCeti
