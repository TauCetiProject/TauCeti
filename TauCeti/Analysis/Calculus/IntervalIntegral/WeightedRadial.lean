/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.Deriv.InvPow

/-!
# Weighted radial integrals

The derivative of the product of an exponential, an inverse power, and a radial profile
integrates to the difference of the endpoint values. Only radii away from zero and local
continuous differentiability of the profile at the arguments occurring in the interval
are required.
-/

public section

open Set
open scoped Real

namespace TauCeti

/-- Integrating the radial derivative of `e^(nar + br²/4) r^(-n) φ(s/r²)` gives the difference
of the endpoint values. The endpoints need not be ordered. -/
theorem integral_radial_weight (n : ℕ) (a b s : ℝ) {φ : ℝ → ℝ} {σ ρ : ℝ}
    (h0 : ∀ r ∈ uIcc σ ρ, r ≠ 0) (hφ : ∀ r ∈ uIcc σ ρ, ContDiffAt ℝ 1 φ (s / r ^ 2)) :
    ∫ r in σ..ρ, rexp (n * a * r + b * r ^ 2 / 4) * (r ^ (n + 1))⁻¹ *
        (n * (a * r - 1) * φ (s / r ^ 2) + b * r ^ 2 / 2 * φ (s / r ^ 2) -
          2 * (s / r ^ 2) * deriv φ (s / r ^ 2)) =
      rexp (n * a * ρ + b * ρ ^ 2 / 4) * (ρ ^ n)⁻¹ * φ (s / ρ ^ 2) -
        rexp (n * a * σ + b * σ ^ 2 / 4) * (σ ^ n)⁻¹ * φ (s / σ ^ 2) := by
  have hd r (hr : r ∈ uIcc σ ρ) : HasDerivAt
      (fun r ↦ rexp (n * a * r + b * r ^ 2 / 4) * (r ^ n)⁻¹ * φ (s / r ^ 2))
      (rexp (n * a * r + b * r ^ 2 / 4) * (r ^ (n + 1))⁻¹ *
        (n * (a * r - 1) * φ (s / r ^ 2) + b * r ^ 2 / 2 * φ (s / r ^ 2) -
          2 * (s / r ^ 2) * deriv φ (s / r ^ 2))) r := by
    have hr0 : r ≠ 0 := h0 r hr
    have he : HasDerivAt (fun r : ℝ ↦ n * a * r + b * r ^ 2 / 4) (n * a + b * r / 2) r := by
      convert (((hasDerivAt_id r).const_mul ((n : ℝ) * a)).add
        (((hasDerivAt_pow 2 r).const_mul b).div_const 4)) using 1
      · funext x
        simp only [id, Pi.add_apply]
      · push_cast
        ring
    have hi : HasDerivAt (fun t : ℝ ↦ (t ^ n)⁻¹) (-(n : ℝ) * (r ^ (n + 1))⁻¹) r := by
      simpa only [← inv_pow] using hasDerivAt_inv_pow n hr0
    have hs : HasDerivAt (fun t : ℝ ↦ s / t ^ 2) (s * (-(2 : ℝ) * (r ^ 3)⁻¹)) r := by
      simpa [inv_pow, div_eq_mul_inv] using (hasDerivAt_inv_pow 2 hr0).const_mul s
    have hp := ((hφ r hr).differentiableAt one_ne_zero).hasDerivAt.comp r hs
    convert (he.exp.mul hi).mul hp using 1
    · funext x
      simp only [Pi.mul_apply, Function.comp_apply]
    · simp only [Function.comp_apply, Pi.mul_apply, pow_succ r n]
      field_simp
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  refine ContinuousOn.intervalIntegrable fun r hr ↦ ContinuousAt.continuousWithinAt ?_
  have hr0 : r ≠ 0 := h0 r hr
  have hs : ContinuousAt (fun t : ℝ ↦ s / t ^ 2) r := by
    fun_prop (disch := simp [hr0])
  have hc : ContinuousAt (fun t : ℝ ↦ φ (s / t ^ 2)) r :=
    (hφ r hr).continuousAt.comp (f := fun t : ℝ ↦ s / t ^ 2) hs
  have hc' : ContinuousAt (fun t ↦ deriv φ (s / t ^ 2)) r := by
    have h : ContinuousAt (fun x ↦ fderiv ℝ φ x 1) (s / r ^ 2) :=
      ((hφ r hr).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
    simpa only [fderiv_apply_one_eq_deriv, Function.comp_def] using
      h.comp (f := fun t : ℝ ↦ s / t ^ 2) hs
  fun_prop (disch := first | exact hc | exact hc' | simp [hr0])

end TauCeti
