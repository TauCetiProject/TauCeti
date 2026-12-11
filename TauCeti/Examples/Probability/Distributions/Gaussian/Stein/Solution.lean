/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Stein.Solution
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Checks for the solution of the Stein equation

Let `γ = gaussianReal 0 1` and let `f_h = TauCeti.Probability.steinSolution h` be the solution
`f_h(w) = e^{w²/2} ∫_{t ≤ w} (h(t) - ∫ h dγ) e^{-t²/2} dt` of the Stein equation
`f′(w) - w f(w) = h(w) - ∫ h dγ`. This file computes it for three test functions and shows why
the centring constant `∫ h dγ` matters.

* `h(x) = x`: `∫ h dγ = 0` and `f_h ≡ -1`, and the Stein equation reads `0 + w = w`.
* `h(x) = x²`: `∫ h dγ = 1` and `f_h(w) = -w`, since `-t e^{-t²/2}` is a primitive of
  `(t² - 1) e^{-t²/2}`; the Stein equation reads `-1 + w² = w² - 1`.
* `h(x) = |x|`: `∫ h dγ = √(2/π)`, and `f_h(0) = 0` because `h` is even.
* `h ≡ 1` has `f_h ≡ 0`. Leaving out the centring constant, the function
  `g(w) = e^{w²/2} ∫_{t ≤ w} e^{-t²/2} dt` solves `g′(w) - w g(w) = 1` at every point but is
  unbounded, since `g(w) ≥ √(π/2) e^{w²/2}` for `w ≥ 0`. The Stein solution is the solution of
  its equation that the centring keeps bounded.
-/

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped Topology

public section

namespace TauCeti.Examples.SteinSolution

/-- **`h(x) = x`.** The Stein solution is the constant `-1`, and the Stein equation
`f′(w) - w f(w) = h(w) - ∫ h dγ` reads `0 + w = w`. -/
example (w : ℝ) :
    steinSolution id w = -1 ∧
      deriv (steinSolution id) w - w * steinSolution id w = id w - ∫ x, id x ∂gaussianReal 0 1 := by
  simp

/-- **`h(x) = x²`.** The Gaussian mean is `1` and the Stein solution is `w ↦ -w`. -/
example : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 ∧ steinSolution (fun x => x ^ 2) = fun w => -w := by
  have hm : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h := integral_abs_sub_pow_gaussianReal 0 1 2
    simp only [sub_zero, sq_abs, NNReal.coe_one, mul_one, Nat.cast_ofNat] at h
    rw [h, show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
      Gamma_one_half_eq, show (2 : ℝ) / 2 = 1 by norm_num, rpow_one]
    field_simp
  refine ⟨hm, funext fun w => ?_⟩
  -- `-t e^{-t²/2}` is a primitive of `(t² - 1) e^{-t²/2}` that vanishes at `-∞`.
  have hderiv (t : ℝ) : HasDerivAt (fun t : ℝ => -(t * exp (-(t ^ 2 / 2))))
      ((t ^ 2 - 1) * exp (-(t ^ 2 / 2))) t := by
    convert ((hasDerivAt_id' t).fun_mul (TauCeti.hasDerivAt_exp_neg_sq_div_two t)).fun_neg
      using 1
    ring
  have hint : Integrable fun t : ℝ => (t ^ 2 - 1) * exp (-(t ^ 2 / 2)) := by
    have hi : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).integrable_sq
    simpa only [hm] using integrable_steinSolution_integrand hi
  have hlim : Tendsto (fun t : ℝ => -(t * exp (-(t ^ 2 / 2)))) atBot (𝓝 0) := by
    have h := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (inv_pos.mpr two_pos) 1).mono_left
      atBot_le_cocompact
    refine h.congr' ?_
    filter_upwards [eventually_le_atBot 0] with t ht
    rw [rpow_one, abs_of_nonpos ht]
    ring_nf
  have hI : ∫ t in Iic w, (t ^ 2 - 1) * exp (-(t ^ 2 / 2)) = -(w * exp (-(w ^ 2 / 2))) - 0 :=
    integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ => hderiv t) hint.integrableOn hlim
  rw [steinSolution_def, hm, hI, sub_zero, exp_neg]
  field_simp

/-- **`h(x) = |x|`.** The Gaussian mean is `√(2/π)`, and the Stein solution vanishes at `0`:
`h` is even, and reflecting `h` reflects its Stein solution with a change of sign. -/
example : ∫ x, |x| ∂gaussianReal 0 1 = √(2 / π) ∧ steinSolution (fun x => |x|) 0 = 0 := by
  refine ⟨by simpa using integral_abs_gaussianReal 1, ?_⟩
  have h := steinSolution_comp_neg (h := fun x => |x|)
    (memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)).abs 0
  simp only [abs_neg, neg_zero] at h
  linarith

/-- **The centring constant.** The constant test function `1` has Stein solution `0`. Without the
centring, `g(w) = e^{w²/2} ∫_{t ≤ w} e^{-t²/2} dt` solves `g′(w) - w g(w) = 1` at every `w`, but
is unbounded. -/
example : steinSolution (fun _ => 1) = 0 ∧
    (∀ w, HasDerivAt (fun w => exp (w ^ 2 / 2) * ∫ t in Iic w, exp (-(t ^ 2 / 2)))
      (w * (exp (w ^ 2 / 2) * ∫ t in Iic w, exp (-(t ^ 2 / 2))) + 1) w) ∧
    ¬BddAbove (range fun w => exp (w ^ 2 / 2) * ∫ t in Iic w, exp (-(t ^ 2 / 2))) := by
  have hint : Integrable fun t : ℝ => exp (-(t ^ 2 / 2)) := by
    simpa [div_eq_inv_mul] using integrable_exp_neg_mul_sq (inv_pos.mpr two_pos)
  have hcont : Continuous fun t : ℝ => exp (-(t ^ 2 / 2)) := by fun_prop
  refine ⟨steinSolution_const 1, fun w => ?_, ?_⟩
  · -- the integral up to `w` is the integral up to `0` plus an interval integral
    have hI : (fun w => ∫ t in Iic w, exp (-(t ^ 2 / 2))) =
        fun w => (∫ t in Iic 0, exp (-(t ^ 2 / 2))) + ∫ t in (0 : ℝ)..w, exp (-(t ^ 2 / 2)) :=
      funext fun w => by
        rw [← intervalIntegral.integral_Iic_sub_Iic hint.integrableOn hint.integrableOn]
        ring
    have hd : HasDerivAt (fun w => ∫ t in Iic w, exp (-(t ^ 2 / 2))) (exp (-(w ^ 2 / 2))) w := by
      rw [hI]
      exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 w)
        hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt).const_add _
    convert (TauCeti.hasDerivAt_exp_sq_div_two w).mul hd using 1
    rw [← exp_add, show w ^ 2 / 2 + -(w ^ 2 / 2) = 0 by ring, exp_zero]
    ring
  · -- for `w ≥ 0`, `g(w) ≥ c e^{w²/2}` with `c = ∫_{t ≤ 0} e^{-t²/2} dt > 0`, and `e^{w²/2} ≥ w`
    rintro ⟨M, hM⟩
    set c := ∫ t in Iic (0 : ℝ), exp (-(t ^ 2 / 2))
    have hc : 0 < c := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun t => (exp_pos _).le)
        hint.integrableOn]
      simp [Function.support, (exp_pos _).ne']
    have hg (w : ℝ) (hw : 0 ≤ w) : c * w ≤ exp (w ^ 2 / 2) * ∫ t in Iic w, exp (-(t ^ 2 / 2)) := by
      have hmono : c ≤ ∫ t in Iic w, exp (-(t ^ 2 / 2)) :=
        setIntegral_mono_set hint.integrableOn (.of_forall fun t => (exp_pos _).le)
          (.of_forall fun _ ht => Iic_subset_Iic.2 hw ht)
      have hw' : w ≤ exp (w ^ 2 / 2) := by
        nlinarith [add_one_le_exp (w ^ 2 / 2), sq_nonneg (w - 1)]
      calc c * w ≤ c * exp (w ^ 2 / 2) := mul_le_mul_of_nonneg_left hw' hc.le
        _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hmono (exp_pos _).le
    have hw : 0 ≤ (max M 0 + 1) / c := by positivity
    have h := (hg _ hw).trans (hM ⟨_, rfl⟩)
    rw [mul_div_cancel₀ _ hc.ne'] at h
    linarith [le_max_left M 0]

end TauCeti.Examples.SteinSolution
