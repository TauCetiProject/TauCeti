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

theorem fderiv_energy_apply (z w : Perturbation) :
    fderiv ℝ (energy b c) z w = (∫ x, ⟪z.1 x + ∇ z.2 x, w.1 x⟫) -
      ∫ x, w.2 x * LinearMap.trace ℝ ℝ³
        (fderiv ℝ (electricField b c + ⇑z.1) x : ℝ³ →ₗ[ℝ] ℝ³) := by
  rw [(hasFDerivAt_energy b c z).fderiv, firstVariation_apply]

/-- Both coefficients paired against the variation belong to Schwartz space. -/
theorem fderiv_energy_eq_pairing (z w : Perturbation) :
    fderiv ℝ (energy b c) z w =
      (∫ x, ⟪(z.1 + gradientCLM ℝ³ z.2) x, w.1 x⟫) -
        ∫ x, w.2 x * (referenceCharge b c + divergenceCLM ℝ³ z.1) x := by
  rw [fderiv_energy_apply]
  simp_rw [← referenceCharge_add_divergenceCLM_apply]
  simp only [add_apply, gradientCLM_apply]

/-- At the reference no bare Coulomb field remains in the electric variation. -/
theorem fderiv_energy_zero_apply (w : Perturbation) :
    fderiv ℝ (energy b c) 0 w = -∫ x, w.2 x * referenceCharge b c x := by
  simp [fderiv_energy_eq_pairing]

/-- For every charge, the derivative in the electric perturbation at zero vanishes
when the multiplier perturbation is zero. -/
theorem hasFDerivAt_energy_mk_zero_zero :
    HasFDerivAt (fun u ↦ energy b c (u, 0)) (0 : 𝓢(ℝ³, ℝ³) →L[ℝ] ℝ) 0 := by
  let ι : 𝓢(ℝ³, ℝ³) →L[ℝ] Perturbation := ContinuousLinearMap.inl ℝ _ _
  refine ((hasFDerivAt_energy b c (ι 0)).comp 0 ι.hasFDerivAt).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [map_zero, ContinuousLinearMap.comp_apply, ← (hasFDerivAt_energy b c 0).fderiv,
    fderiv_energy_zero_apply]
  simp [ι]

/-- The pair `(u, φ)` is stationary exactly when `u + ∇φ = 0` and `div E₀ + div u = 0`. -/
theorem fderiv_energy_eq_zero_iff (z : Perturbation) :
    fderiv ℝ (energy b c) z = 0 ↔
      z.1 + gradientCLM ℝ³ z.2 = 0 ∧ referenceCharge b c + divergenceCLM ℝ³ z.1 = 0 := by
  constructor
  · intro h
    constructor
    · have hv := DFunLike.congr_fun h (z.1 + gradientCLM ℝ³ z.2, 0)
      rw [fderiv_energy_eq_pairing] at hv
      apply (integral_norm_sq_eq_zero_iff (μ := volume)).mp
      simpa [real_inner_self_eq_norm_sq] using hv
    · have ha := DFunLike.congr_fun h (0, referenceCharge b c + divergenceCLM ℝ³ z.1)
      rw [fderiv_energy_eq_pairing] at ha
      apply (integral_norm_sq_eq_zero_iff (μ := volume)).mp
      simpa [Real.norm_eq_abs, sq_abs, sq] using ha
  · rintro ⟨hv, ha⟩
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simp [fderiv_energy_eq_pairing, hv, ha]

/-- For this electric functional without matter the only joint stationary point is
the zero pair in the zero-flux sector. -/
theorem fderiv_energy_eq_zero_iff_eq_zero (z : Perturbation) :
    fderiv ℝ (energy b c) z = 0 ↔ c = 0 ∧ z = 0 := by
  rw [fderiv_energy_eq_zero_iff]
  constructor
  · rintro ⟨hv, ha⟩
    have hq := integral_referenceCharge_add_divergenceCLM b c z.1
    rw [ha] at hq
    have hc : c = 0 := by simpa [Real.pi_ne_zero] using hq.symm
    subst c
    rw [referenceCharge_zero, zero_add] at ha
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
