/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.Maxwell.Derivative

/-!
# Electric and multiplier variations in a fixed flux sector

The electric Euler coefficient is zero at the matched reference, even for nonzero
flux. Varying the multiplier instead tests the Gauss density. In the absence of
matter, imposing this second equation forces the flux to be zero.
-/

public section

noncomputable section

open MeasureTheory SchwartzMap
open scoped RealInnerProductSpace Real Gradient

namespace TauCeti.Maxwell

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable (b : ContDiffBump (0 : ℝ³)) (c : ℝ)

/-- The Fréchet derivative of `relativeEnergy b c` at `z = (u, φ)` in the direction `w = (v, ψ)`
is `∫ ⟪u + ∇φ, v⟫ − ∫ ψ div (E₀ + u)`, where `E₀ = referenceField b c`. -/
theorem fderiv_relativeEnergy_apply (z w : ReferencePerturbation) :
    fderiv ℝ (relativeEnergy b c) z w = (∫ x, ⟪z.1 x + ∇ z.2 x, w.1 x⟫) -
      ∫ x, w.2 x * LinearMap.trace ℝ ℝ³
        (fderiv ℝ (referenceField b c + ⇑z.1) x : ℝ³ →ₗ[ℝ] ℝ³) := by
  rw [(hasFDerivAt_relativeEnergy b c z).fderiv, firstVariation_apply]

/-- At `z = (u, φ)` the derivative in the direction `w = (v, ψ)` is
`∫ ⟪u + ∇φ, v⟫ − ∫ ψ (ρ₀ + div u)`, where `ρ₀ = referenceChargeDensity b c`.
Both coefficients `u + ∇φ` and `ρ₀ + div u` are Schwartz functions. -/
theorem fderiv_relativeEnergy_eq_pairing (z w : ReferencePerturbation) :
    fderiv ℝ (relativeEnergy b c) z w =
      (∫ x, ⟪(z.1 + gradientCLM ℝ³ z.2) x, w.1 x⟫) -
        ∫ x, w.2 x * (referenceChargeDensity b c + divergenceCLM ℝ³ z.1) x := by
  rw [fderiv_relativeEnergy_apply]
  simp_rw [← referenceChargeDensity_add_divergenceCLM_apply]
  simp only [add_apply, gradientCLM_apply]

/-- At zero perturbation the derivative in the direction `w = (v, ψ)` is `−∫ ψ div E₀`,
the negative pairing of `ψ` with the reference charge density `referenceChargeDensity b c`. -/
theorem fderiv_relativeEnergy_zero_apply (w : ReferencePerturbation) :
    fderiv ℝ (relativeEnergy b c) 0 w = -∫ x, w.2 x * referenceChargeDensity b c x := by
  simp [fderiv_relativeEnergy_eq_pairing]

/-- For every charge, the derivative in the electric perturbation at zero vanishes
when the multiplier perturbation is zero. -/
theorem hasFDerivAt_relativeEnergy_mk_zero_zero :
    HasFDerivAt (fun u ↦ relativeEnergy b c (u, 0)) (0 : 𝓢(ℝ³, ℝ³) →L[ℝ] ℝ) 0 := by
  let ι : 𝓢(ℝ³, ℝ³) →L[ℝ] ReferencePerturbation := ContinuousLinearMap.inl ℝ _ _
  have h : HasFDerivAt (relativeEnergy b c ∘ ι) (0 : 𝓢(ℝ³, ℝ³) →L[ℝ] ℝ) 0 := by
    refine ((hasFDerivAt_relativeEnergy b c (ι 0)).comp 0 ι.hasFDerivAt).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [map_zero, ContinuousLinearMap.comp_apply, ← (hasFDerivAt_relativeEnergy b c 0).fderiv,
      fderiv_relativeEnergy_zero_apply]
    simp [ι]
  simpa only [Function.comp_def, ι, ContinuousLinearMap.inl_apply] using h

/-- The pair `(u, φ)` is stationary exactly when `u + ∇φ = 0` and `div E₀ + div u = 0`. -/
theorem fderiv_relativeEnergy_eq_zero_iff (z : ReferencePerturbation) :
    fderiv ℝ (relativeEnergy b c) z = 0 ↔
      z.1 + gradientCLM ℝ³ z.2 = 0 ∧ referenceChargeDensity b c + divergenceCLM ℝ³ z.1 = 0 := by
  constructor
  · intro h
    constructor
    · have hv := DFunLike.congr_fun h (z.1 + gradientCLM ℝ³ z.2, 0)
      rw [fderiv_relativeEnergy_eq_pairing] at hv
      apply (integral_norm_sq_eq_zero_iff (μ := volume)).mp
      simpa [real_inner_self_eq_norm_sq] using hv
    · have ha := DFunLike.congr_fun h (0, referenceChargeDensity b c + divergenceCLM ℝ³ z.1)
      rw [fderiv_relativeEnergy_eq_pairing] at ha
      apply (integral_norm_sq_eq_zero_iff (μ := volume)).mp
      simpa [Real.norm_eq_abs, sq_abs, sq] using ha
  · rintro ⟨hv, ha⟩
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simp [fderiv_relativeEnergy_eq_pairing, hv, ha]

/-- For this electric functional without matter the only joint stationary point is
the zero pair in the zero-flux sector. -/
theorem fderiv_relativeEnergy_eq_zero_iff_eq_zero_and_eq_zero (z : ReferencePerturbation) :
    fderiv ℝ (relativeEnergy b c) z = 0 ↔ c = 0 ∧ z = 0 := by
  rw [fderiv_relativeEnergy_eq_zero_iff]
  constructor
  · rintro ⟨hv, ha⟩
    have hq := integral_referenceChargeDensity_add_divergenceCLM b c z.1
    rw [ha] at hq
    have hc : c = 0 := by simpa [Real.pi_ne_zero] using hq.symm
    subst c
    rw [referenceChargeDensity_zero, zero_add] at ha
    have hgrad : gradientCLM ℝ³ z.2 = -z.1 := eq_neg_of_add_eq_zero_right hv
    have h := integral_mul_divergenceCLM_eq_neg_integral_inner_gradient volume
      z.2.hasTemperateGrowth z.1
    simp_rw [← gradientCLM_apply, hgrad, ha] at h
    have hu : z.1 = 0 := by
      apply (integral_norm_sq_eq_zero_iff (μ := volume)).mp
      simpa [real_inner_self_eq_norm_sq, integral_neg] using h.symm
    rw [hu, zero_add] at hv
    exact ⟨rfl, Prod.ext hu (gradientCLM_eq_zero_iff.mp hv)⟩
  · rintro ⟨rfl, rfl⟩
    simp

end TauCeti.Maxwell
