/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Boundary.LogBound

/-!
# Poisson equality for a logarithmic modulus

A holomorphic function bounded above and away from zero satisfies equality in the
logarithmic Poisson bound when it is continuous and nonzero on the closed half-plane.
Apply the logarithmic bound to the function and its reciprocal.
-/

public section

open MeasureTheory
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

/-- The logarithmic modulus of a bounded holomorphic function with bounded reciprocal is the
Poisson integral of its boundary logarithmic modulus. The data are given by pointwise boundary
values when the function extends continuously and without zeros to the real axis. -/
theorem log_norm_eq_integral_upperHalfPlanePoissonKernel_mul_log_norm_of_bdd_inv
    {F : ℂ → ℂ} {S T : ℝ} (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hc : ContinuousOn F {z | 0 ≤ z.im}) (hne : ∀ z, 0 ≤ z.im → F z ≠ 0)
    (hS : ∀ z ∈ upperHalfPlaneSet, ‖F z‖ ≤ S)
    (hT : ∀ z ∈ upperHalfPlaneSet, ‖(F z)⁻¹‖ ≤ T) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    Real.log ‖F z‖ = ∫ x : ℝ, upperHalfPlanePoissonKernel z x * Real.log ‖F x‖ := by
  have hz' : 0 < z.im := hz
  have hpos (w : ℂ) (hw : w ∈ upperHalfPlaneSet) : F w ≠ 0 :=
    hne w (show 0 < w.im from hw).le
  have hlog := log_norm_le_integral_upperHalfPlanePoissonKernel_mul_log_norm hF hS hz (hne z hz'.le)
  simp only [upperHalfPlaneBoundaryFun_eq_of_continuousOn hc] at hlog
  have hInv := log_norm_le_integral_upperHalfPlanePoissonKernel_mul_log_norm
    (F := fun w ↦ (F w)⁻¹) (hF.inv hpos) hT hz (inv_ne_zero (hne z hz'.le))
  have hcInv : ContinuousOn (fun w ↦ (F w)⁻¹) {z | 0 ≤ z.im} := hc.inv₀ hne
  simp only [upperHalfPlaneBoundaryFun_eq_of_continuousOn hcInv, norm_inv, Real.log_inv, mul_neg,
    integral_neg] at hInv
  exact le_antisymm hlog (neg_le_neg_iff.mp hInv)

end TauCeti
