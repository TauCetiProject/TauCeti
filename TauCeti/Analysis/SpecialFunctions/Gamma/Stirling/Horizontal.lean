/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Reflection
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Remainder
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Gamma factors on horizontal rays

For Mellin–Barnes loops one needs to multiply estimates for factors with different
real slopes. We separate the terms in the logarithmic size proportional to
`t log t`, `t` and `log t`, retaining the linear term even when the leading terms cancel.
The convention `Real.log (-b) = Real.log b` lets the same expression cover both directions.

* `Complex.isTheta_Gamma_add_mul_ofReal` gives two-sided bounds away from the pole row
  on leftward rays, and for every shift on rightward rays.
* `Complex.isBigO_inv_Gamma_add_mul_ofReal` allows even a leftward ray through the zeros
  of reciprocal Gamma. This matters for denominator factors in the loop integral.

The estimates use shifted sector Stirling
(`Complex.isEquivalent_Gamma_add_cobounded_sector`) and Euler reflection, as in the
horizontal estimates of Paris–Kaminski, *Asymptotics and Mellin–Barnes Integrals*,
§2.4, (2.4.5) and Lemma 2.5.
-/

public section

open Asymptotics Filter
open scoped Real

namespace Complex

/-- Shifted Stirling on the positive real axis, with the weight separated from the
variable in the logarithm. -/
private theorem isTheta_Gamma_add_mul_ofReal_of_pos (a : ℂ) {b : ℝ} (hb : 0 < b) :
    (fun t : ℝ => Gamma (a + b * (t : ℂ))) =Θ[atTop] fun t =>
      Real.exp (b * t * Real.log t + b * (Real.log b - 1) * t + (a.re - 1 / 2) * Real.log t) := by
  have ht := tendsto_ofReal_atTop_cobounded_sector (half_le_self Real.pi_nonneg)
  have hs := (isEquivalent_Gamma_add_cobounded_sector a (half_pos Real.pi_pos)).comp_tendsto
    (ht.comp (tendsto_id.const_mul_atTop hb))
  have he := hs.congr_left (w := fun t : ℝ => Gamma (a + b * (t : ℂ)))
    (.of_forall fun t => by simp [Function.comp_apply, add_comm])
  let C := Real.sqrt (2 * π) * Real.exp ((a.re - 1 / 2) * Real.log b)
  refine he.isTheta.trans (IsTheta.trans ?_ (IsTheta.const_mul_left
    (c := C) (by unfold C; positivity) (isTheta_refl _ _)))
  apply IsTheta.of_norm_eventuallyEq
  filter_upwards [eventually_gt_atTop 0] with t ht'
  simp only [Function.comp_apply, id_eq, norm_mul, norm_exp, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), ← ofReal_log (mul_pos hb ht').le]
  unfold C
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  simp only [sub_re, mul_re, add_re, ofReal_re, ofReal_im, mul_zero, sub_zero, div_ofNat_re,
    one_re, Real.log_mul hb.ne' ht'.ne']
  ring

private theorem inv_Gamma_reflection_eventually (a : ℂ) {b : ℝ} (hb : b < 0) :
    (fun t : ℝ => (Gamma (a + b * (t : ℂ)))⁻¹) =ᶠ[atTop] fun t =>
      sin (π * (a + b * (t : ℂ))) / π * Gamma (1 - a + (-b : ℝ) * (t : ℂ)) := by
  filter_upwards [(tendsto_id.const_mul_atTop (neg_pos.mpr hb)).eventually
    (eventually_gt_atTop (a.re - 1))] with t ht
  have h : 0 < (1 - (a + b * (t : ℂ))).re := by
    simp only [id_eq] at ht
    simp only [sub_re, one_re, add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    linarith
  rw [← inv_Gamma_mul_inv_Gamma_one_sub, ofReal_neg,
    show 1 - a + -((b : ℝ) : ℂ) * t = 1 - (a + b * (t : ℂ)) by ring,
    mul_assoc, inv_mul_cancel₀ (Gamma_ne_zero_of_re_pos h), mul_one]

private theorem stirlingExponent_reflection (a : ℂ) (b t : ℝ) :
    -b * t * Real.log t + -b * (Real.log (-b) - 1) * t + ((1 - a).re - 1 / 2) * Real.log t =
      -(b * t * Real.log t + b * (Real.log b - 1) * t + (a.re - 1 / 2) * Real.log t) := by
  rw [Real.log_neg_eq_log, sub_re, one_re]
  ring

/-- Two-sided horizontal Stirling estimate for a nonzero signed slope. Only the
negative direction requires a nonreal shift to avoid the poles. -/
theorem isTheta_Gamma_add_mul_ofReal {a : ℂ} {b : ℝ} (hb : b ≠ 0) (ha : b < 0 → a.im ≠ 0) :
    (fun t : ℝ => Gamma (a + b * (t : ℂ))) =Θ[atTop] fun t =>
      Real.exp (b * t * Real.log t + b * (Real.log b - 1) * t + (a.re - 1 / 2) * Real.log t) := by
  rcases hb.lt_or_gt with h | h
  · have hs := isTheta_sin_pi_mul_add_mul_ofReal_div_pi (l := atTop) (ha h) b
    have hr := (hs.mul (isTheta_Gamma_add_mul_ofReal_of_pos (1 - a) (neg_pos.mpr h))).inv
    refine (IsTheta.of_norm_eventuallyEq_norm ?_).trans (hr.trans
      (IsTheta.of_norm_eventuallyEq ?_))
    · filter_upwards [inv_Gamma_reflection_eventually a h] with t ht
      rw [← ht, inv_inv]
    · filter_upwards with t
      simp only [one_mul, stirlingExponent_reflection, Real.exp_neg, inv_inv,
        Real.norm_eq_abs, Real.abs_exp]
  · exact isTheta_Gamma_add_mul_ofReal_of_pos a h

/-- Upper bound on reciprocal Gamma along either horizontal direction, including
the real axis where the function can have infinitely many zeros. -/
theorem isBigO_inv_Gamma_add_mul_ofReal (a : ℂ) {b : ℝ} (hb : b ≠ 0) :
    (fun t : ℝ => (Gamma (a + b * (t : ℂ)))⁻¹) =O[atTop] fun t =>
      Real.exp (-(b * t * Real.log t + b * (Real.log b - 1) * t +
        (a.re - 1 / 2) * Real.log t)) := by
  rcases hb.lt_or_gt with h | h
  · have hr := (isBigO_sin_pi_mul_add_mul_ofReal_div_pi (l := atTop) a b).mul
      (isTheta_Gamma_add_mul_ofReal_of_pos (1 - a) (neg_pos.mpr h)).1
    refine hr.congr' (inv_Gamma_reflection_eventually a h).symm ?_
    filter_upwards with t
    simp only [one_mul, stirlingExponent_reflection]
  · simpa only [Real.exp_neg] using (isTheta_Gamma_add_mul_ofReal_of_pos a h).inv.1

end Complex
