/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Non-integrability of `cos t / t`, `sin² t / t` and `cos (b t²)` at infinity

The function `t ↦ cos t / t` has a convergent improper integral on `(a, ∞)` for `a > 0`, but it is
not Lebesgue integrable there. Translating by `π / 2` exchanges `|cos|` and `|sin|` up to a bounded
factor, and `1 ≤ |cos t| + |sin t|`, so integrability would contradict that of `t⁻¹`
(`not_integrableOn_Ioi_inv`). Oscillatory amplitudes such as `sin t / t` therefore have derivatives
that are not integrable at infinity: the derivative `cos t / t - sin t / t²` of `sinc` differs from
`cos t / t` by an integrable function.

The same translation exchanges `sin² t` and `cos² t`, whose sum is `1`, so `sin² t / t` is not
integrable at infinity either. Since `sin² t / t = t sinc² t` for `t ≠ 0`, this is the divergence
of `∫ |ξ| sinc² ξ dξ`, which keeps the indicator of an interval out of `H^{1/2}(ℝ)`.

The Fresnel integrand `cos (b t²)`, `b ≠ 0`, has a convergent improper integral on `(a, ∞)` but is
not integrable there either. The function `2 t cos² (b t²)` has the explicit primitive
`(b t² + sin (b t²) cos (b t²)) / (2 b)`, which grows like `t² / 2`, while on `(a, R]` it is at most
`2 R |cos (b t²)|`; integrability of `cos (b t²)` would bound the primitive by a multiple of `R`.
This makes the heat integral of the datum `exp (a y²) cos (a y²)` diverge at times `t ≥ 1 / (4 a)`.

## Main results

* `TauCeti.not_integrableOn_Ioi_cos_div`: `cos t / t` is not integrable on `(a, ∞)`.
* `TauCeti.not_integrableOn_Ioi_deriv_sinc`: the derivative of `sinc` is not integrable on
  `(a, ∞)`.
* `TauCeti.not_integrableOn_Ioi_sin_sq_div`: `sin² t / t` is not integrable on `(a, ∞)`.
* `TauCeti.not_integrableOn_Ioi_cos_mul_sq`: `cos (b t²)` is not integrable on `(a, ∞)` for
  `b ≠ 0`.
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace TauCeti

/-- For `a < t` with `0 < a`, the translate `t + π / 2` is at most `(1 + π / (2 a)) t`. -/
private theorem add_pi_div_two_le_mul {a t : ℝ} (ha : 0 < a) (ht : a < t) :
    t + π / 2 ≤ (1 + π / (2 * a)) * t := by
  have hpi := Real.pi_pos
  have : π / 2 ≤ π / (2 * a) * t := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ two_pos (by positivity)]
    nlinarith
  linarith

/-- `cos t / t` is not absolutely integrable on `(a, ∞)`. -/
theorem not_integrableOn_Ioi_cos_div {a : ℝ} :
    ¬ IntegrableOn (fun t : ℝ => Real.cos t / t) (Ioi a) := by
  wlog ha : 0 < a generalizing a
  · exact fun h => this (a := max a 1) (lt_max_of_lt_right one_pos)
      (h.mono_set (Ioi_subset_Ioi (le_max_left a 1)))
  intro hcos
  have hshift : IntegrableOn (fun t : ℝ => Real.cos (t + π / 2) / (t + π / 2)) (Ioi a) :=
    integrableOn_Ioi_comp_add_right_iff (f := fun t : ℝ => Real.cos t / t) (c := π / 2).2
      (hcos.mono_set (Ioi_subset_Ioi (by linarith [Real.pi_pos])))
  have hsin : IntegrableOn (fun t : ℝ => |Real.sin t| / t) (Ioi a) := by
    refine Integrable.mono' (hshift.norm.const_mul (1 + π / (2 * a))) ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
      exact ((Real.continuous_sin.abs.continuousAt).div continuousAt_id
        (ha.trans ht).ne').continuousWithinAt
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
      have ht1 : a < t := ht
      have ht0 : 0 < t := ha.trans ht1
      have htp : 0 < t + π / 2 := by positivity
      have hC := add_pi_div_two_le_mul ha ht1
      simp only [Real.cos_add_pi_div_two, norm_div, norm_neg, Real.norm_eq_abs, abs_abs,
        abs_of_pos ht0, abs_of_pos htp]
      rw [mul_div_assoc', div_le_div_iff₀ ht0 htp]
      nlinarith [abs_nonneg (Real.sin t)]
  refine not_integrableOn_Ioi_inv (a := a) ?_
  refine Integrable.mono' (hcos.norm.add hsin) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
    exact (continuousAt_inv₀ (ha.trans ht).ne').continuousWithinAt
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := ha.trans ht
    have hone : 1 ≤ |Real.cos t| + |Real.sin t| := by
      have hc : |Real.cos t| ≤ 1 := Real.abs_cos_le_one t
      have hs : |Real.sin t| ≤ 1 := Real.abs_sin_le_one t
      nlinarith [Real.sin_sq_add_cos_sq t, abs_nonneg (Real.cos t), abs_nonneg (Real.sin t),
        sq_abs (Real.cos t), sq_abs (Real.sin t)]
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_div, abs_of_pos ht0, abs_inv]
    rw [← add_div, inv_eq_one_div]
    exact div_le_div_of_nonneg_right hone ht0.le

/-- The derivative `cos t / t - sin t / t²` of `sinc` is not integrable on `(a, ∞)`, although
`sinc` tends to zero there. -/
theorem not_integrableOn_Ioi_deriv_sinc {a : ℝ} :
    ¬ IntegrableOn (deriv Real.sinc) (Ioi a) := by
  wlog ha : 0 < a generalizing a
  · exact fun h => this (a := max a 1) (lt_max_of_lt_right one_pos)
      (h.mono_set (Ioi_subset_Ioi (le_max_left a 1)))
  intro h
  have hd : IntegrableOn (fun t : ℝ => Real.cos t / t - Real.sin t / t ^ 2) (Ioi a) :=
    h.congr_fun (fun t ht => (Real.hasDerivAt_sinc_of_ne_zero (ha.trans ht).ne').deriv)
      measurableSet_Ioi
  have hsq : IntegrableOn (fun t : ℝ => Real.sin t / t ^ 2) (Ioi a) := by
    refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) ha) ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
      have ht0 : t ≠ 0 := (ha.trans ht).ne'
      exact (Real.continuous_sin.continuousAt.div (continuousAt_id.pow 2)
        (pow_ne_zero 2 ht0)).continuousWithinAt
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
      have ht0 : 0 < t := ha.trans ht
      simpa [abs_div, Real.rpow_neg ht0.le, div_eq_mul_inv] using
        mul_le_of_le_one_left (by positivity : (0 : ℝ) ≤ (t ^ 2)⁻¹) (Real.abs_sin_le_one t)
  refine not_integrableOn_Ioi_cos_div ((hd.add hsq).congr_fun (fun t _ => ?_)
    measurableSet_Ioi)
  simp

/-- `sin² t / t` is not integrable on `(a, ∞)`. -/
theorem not_integrableOn_Ioi_sin_sq_div {a : ℝ} :
    ¬ IntegrableOn (fun t : ℝ => Real.sin t ^ 2 / t) (Ioi a) := by
  wlog ha : 0 < a generalizing a
  · exact fun h => this (a := max a 1) (lt_max_of_lt_right one_pos)
      (h.mono_set (Ioi_subset_Ioi (le_max_left a 1)))
  intro hsin
  have hpi := Real.pi_pos
  -- The translate by `π / 2` is `cos² t / (t + π / 2)`.
  have hshift : IntegrableOn (fun t : ℝ => Real.cos t ^ 2 / (t + π / 2)) (Ioi a) := by
    simpa only [Real.sin_add_pi_div_two] using
      integrableOn_Ioi_comp_add_right_iff (f := fun t : ℝ => Real.sin t ^ 2 / t) (c := π / 2).2
        (hsin.mono_set (Ioi_subset_Ioi (by linarith)))
  -- `t⁻¹ ≤ C (sin² t / t + cos² t / (t + π / 2))` with `C = 1 + π / (2 a)`, since
  -- `sin² t + cos² t = 1` and `t + π / 2 ≤ C t`.
  refine not_integrableOn_Ioi_inv (a := a) ?_
  refine Integrable.mono' ((hsin.add hshift).const_mul (1 + π / (2 * a))) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
    exact (continuousAt_inv₀ (ha.trans ht).ne').continuousWithinAt
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht1 : a < t := ht
    have ht0 : 0 < t := ha.trans ht1
    have htp : 0 < t + π / 2 := by positivity
    have hC := add_pi_div_two_le_mul ha ht1
    have hsc : Real.sin t ^ 2 / (t + π / 2) ≤ Real.sin t ^ 2 / t :=
      div_le_div_of_nonneg_left (sq_nonneg _) ht0 (by linarith)
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos ht0, Pi.add_apply]
    calc t⁻¹ ≤ (1 + π / (2 * a)) / (t + π / 2) := by
          rw [inv_eq_one_div, div_le_div_iff₀ ht0 htp]
          linarith
      _ = (1 + π / (2 * a)) * (Real.sin t ^ 2 / (t + π / 2) + Real.cos t ^ 2 / (t + π / 2)) := by
          rw [← add_div, Real.sin_sq_add_cos_sq, mul_one_div]
      _ ≤ (1 + π / (2 * a)) * (Real.sin t ^ 2 / t + Real.cos t ^ 2 / (t + π / 2)) := by
          exact mul_le_mul_of_nonneg_left (add_le_add_left hsc _) (by positivity)


/-- For `0 < b` and `0 ≤ a ≤ R`, `(R² - a²) / 2 - 1 / b ≤ 2 R ∫_a^R |cos (b t²)|`. The function
`2 t cos² (b t²)`, at most `2 R |cos (b t²)|` on `[a, R]`, has the primitive
`(b t² + sin (b t²) cos (b t²)) / (2 b)`. -/
private theorem sub_div_two_sub_inv_le_mul_integral_abs_cos_mul_sq {a b R : ℝ} (hb : 0 < b)
    (ha : 0 ≤ a) (haR : a ≤ R) :
    (R ^ 2 - a ^ 2) / 2 - 1 / b ≤ 2 * R * ∫ t in a..R, |Real.cos (b * t ^ 2)| := by
  set F : ℝ → ℝ := fun t => (b * t ^ 2 + Real.sin (b * t ^ 2) * Real.cos (b * t ^ 2)) / (2 * b)
  have hF (t : ℝ) : HasDerivAt F (2 * t * Real.cos (b * t ^ 2) ^ 2) t := by
    have hq : HasDerivAt (fun t : ℝ => b * t ^ 2) (b * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul b
    convert ((hq.add (hq.sin.mul hq.cos)).div_const (2 * b)) using 1
    rw [eq_div_iff (by positivity)]
    linear_combination (2 * b * t) * Real.sin_sq_add_cos_sq (b * t ^ 2)
  have hcont : Continuous fun t : ℝ => 2 * t * Real.cos (b * t ^ 2) ^ 2 := by fun_prop
  have h1 : ∫ t in a..R, 2 * t * Real.cos (b * t ^ 2) ^ 2 = F R - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
      (hcont.intervalIntegrable _ _)
  have h2 : ∫ t in a..R, 2 * t * Real.cos (b * t ^ 2) ^ 2 ≤
      ∫ t in a..R, 2 * R * |Real.cos (b * t ^ 2)| := by
    refine intervalIntegral.integral_mono_on haR (hcont.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t : ℝ => 2 * R * |Real.cos (b * t ^ 2)|).intervalIntegrable
        _ _) fun t ht => ?_
    have hc := Real.abs_cos_le_one (b * t ^ 2)
    have ht0 : 0 ≤ t := ha.trans ht.1
    rw [← sq_abs (Real.cos _)]
    have : 2 * t * |Real.cos (b * t ^ 2)| ^ 2 ≤ 2 * t * |Real.cos (b * t ^ 2)| :=
      mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg (Real.cos (b * t ^ 2))])
        (by positivity)
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith [ht.2]) (abs_nonneg _))
  -- `F R - F a ≥ (R² - a²) / 2 - 1 / b`, since `|sin x cos x| ≤ 1`.
  have hsc (x : ℝ) : |Real.sin x * Real.cos x| ≤ 1 := by
    rw [abs_mul]
    nlinarith [Real.abs_sin_le_one x, Real.abs_cos_le_one x, abs_nonneg (Real.sin x),
      abs_nonneg (Real.cos x)]
  have hR := (abs_le.1 (hsc (b * R ^ 2))).1
  have ha' := (abs_le.1 (hsc (b * a ^ 2))).2
  have hFR : F R - F a = (R ^ 2 - a ^ 2) / 2 +
      (Real.sin (b * R ^ 2) * Real.cos (b * R ^ 2) -
        Real.sin (b * a ^ 2) * Real.cos (b * a ^ 2)) / (2 * b) := by
    simp only [F]
    field_simp
    ring
  have hdiv : -2 / (2 * b) ≤ (Real.sin (b * R ^ 2) * Real.cos (b * R ^ 2) -
      Real.sin (b * a ^ 2) * Real.cos (b * a ^ 2)) / (2 * b) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h2b : -2 / (2 * b) = -(1 / b) := by field_simp
  rw [intervalIntegral.integral_const_mul] at h2
  linarith

/-- `cos (b t²)` is not integrable on `(a, ∞)` for `b ≠ 0`, although its improper integral, a
Fresnel integral, converges. -/
theorem not_integrableOn_Ioi_cos_mul_sq {a b : ℝ} (hb : b ≠ 0) :
    ¬ IntegrableOn (fun t : ℝ => Real.cos (b * t ^ 2)) (Ioi a) := by
  wlog ha : 0 ≤ a generalizing a
  · exact fun h => this le_rfl (h.mono_set (Ioi_subset_Ioi (not_le.1 ha).le))
  wlog hb' : 0 < b generalizing b
  · intro h
    refine this (neg_ne_zero.2 hb) (neg_pos.2 (lt_of_le_of_ne (not_lt.1 hb') hb)) ?_
    simpa only [neg_mul, Real.cos_neg] using h
  intro h
  set M := ∫ t in Ioi a, |Real.cos (b * t ^ 2)|
  have hM₀ : 0 ≤ M := setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _
  -- Integrability bounds `∫_a^R |cos (b t²)|` by `M`, so `(R² - a²) / 2 - 1 / b ≤ 2 R M`.
  have key (R : ℝ) (haR : a ≤ R) : (R ^ 2 - a ^ 2) / 2 - 1 / b ≤ 2 * R * M := by
    have h3 : ∫ t in a..R, |Real.cos (b * t ^ 2)| ≤ M := by
      rw [intervalIntegral.integral_of_le haR]
      exact setIntegral_mono_set h.abs (Eventually.of_forall fun _ => abs_nonneg _)
        (Eventually.of_forall fun _ hx => Ioc_subset_Ioi_self hx)
    exact (sub_div_two_sub_inv_le_mul_integral_abs_cos_mul_sq hb' ha haR).trans
      (mul_le_mul_of_nonneg_left h3 (by linarith))
  -- Taking `R = 4 M + a + 1 + 1 / b` contradicts the bound.
  have hb1 : 0 < 1 / b := by positivity
  have := key (4 * M + a + 1 + 1 / b) (by linarith)
  nlinarith

end TauCeti
