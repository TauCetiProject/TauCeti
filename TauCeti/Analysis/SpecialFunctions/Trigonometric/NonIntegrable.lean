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
import TauCeti.MeasureTheory.Function.Jacobian.OneDim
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
of `∫ |ξ| sinc² ξ dξ`, which keeps the indicator of an interval out of `H^{1/2}(ℝ)`. Rescaling
gives the same divergence for `t sinc² (b t)` with `b ≠ 0`.

The Fresnel integrand `cos (b t²)`, `b ≠ 0`, has a convergent improper integral on `(a, ∞)` but is
not integrable there either. The substitution `s = t²` turns `cos (b s) / (b s)` into
`t cos (b t²) / (b t²)`, which is at most `|cos (b t²)| / b` for `t ≥ 1`, so this reduces to
`cos t / t`; for `b = 0` the integrand is the constant `1`. This makes the heat integral of the
datum `exp (a y²) cos (a y²)` diverge at times `t ≥ 1 / (4 a)`.

## Main results

* `TauCeti.not_integrableOn_Ioi_cos_div`: `cos t / t` is not integrable on `(a, ∞)`.
* `TauCeti.not_integrableOn_Ioi_deriv_sinc`: the derivative of `sinc` is not integrable on
  `(a, ∞)`.
* `TauCeti.not_integrableOn_Ioi_sin_sq_div`: `sin² t / t` is not integrable on `(a, ∞)`.
* `TauCeti.not_integrableOn_Ioi_mul_sq_sinc_mul`: `t sinc² (b t)` is not integrable on `(a, ∞)`.
* `TauCeti.not_integrableOn_Ioi_cos_mul_sq`: `cos (b t²)` is not integrable on `(a, ∞)`.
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

/-- `t sinc² (b t)` is not integrable on `(a, ∞)`, for every real `b`. -/
theorem not_integrableOn_Ioi_mul_sq_sinc_mul {a b : ℝ} :
    ¬ IntegrableOn (fun t : ℝ => t * Real.sinc (b * t) ^ 2) (Ioi a) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simpa using not_integrableOn_Ioi_rpow_of_neg_one_le (a := a) (s := 1) (by norm_num)
  wlog hb0 : 0 < b generalizing b
  · simpa using this (neg_ne_zero.2 hb) (neg_pos.2 (hb.lt_of_le (not_lt.1 hb0)))
  intro h
  have h' : IntegrableOn (fun t : ℝ => b * (t * Real.sinc (b * t) ^ 2)) (Ioi (max a 0)) :=
    (h.mono_set (Ioi_subset_Ioi (le_max_left a 0))).const_mul b
  refine not_integrableOn_Ioi_sin_sq_div
    ((integrableOn_Ioi_comp_mul_left_iff (fun s => Real.sin s ^ 2 / s) (max a 0) hb0).1
      (h'.congr_fun (fun t ht => ?_) measurableSet_Ioi))
  have ht0 : 0 < t := (le_max_right a 0).trans_lt ht
  simp only [Real.sinc_of_ne_zero (mul_pos hb0 ht0).ne']
  field_simp

/-- `cos (b t²)` is not integrable on `(a, ∞)`, although for `b ≠ 0` its improper integral, a
Fresnel integral, converges. -/
theorem not_integrableOn_Ioi_cos_mul_sq {a b : ℝ} :
    ¬ IntegrableOn (fun t : ℝ => Real.cos (b * t ^ 2)) (Ioi a) := by
  wlog hb : 0 < b generalizing b
  · rcases (not_lt.1 hb).eq_or_lt with rfl | hb
    · simp [integrableOn_const_iff]
    · intro h
      exact this (neg_pos.2 hb) (by simpa only [neg_mul, Real.cos_neg] using h)
  intro h
  -- Substituting `s = t²` on `(c, ∞)`, `c = max a 1`, the function `t · cos (b t²) / (b t²)`
  -- would be integrable there, and hence `cos u / u` on `(b c², ∞)`.
  set c := max a 1
  have hc1 : 1 ≤ c := le_max_right a 1
  have h1 : IntegrableOn (fun s : ℝ => Real.cos (b * s) / (b * s)) (Ioi (c ^ 2)) := by
    refine (integrableOn_Ioi_comp_sq_iff (fun s : ℝ => Real.cos (b * s) / (b * s))
      (zero_le_one.trans hc1)).1 ?_
    refine Integrable.mono' ((h.mono_set (Ioi_subset_Ioi (le_max_left a 1))).norm.const_mul b⁻¹)
      (by fun_prop) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_))
    have ht : 1 < t := hc1.trans_lt ht
    have ht0 : 0 < t := one_pos.trans ht
    -- For `t ≥ 1`, `|t · cos (b t²) / (b t²)| = b⁻¹ t⁻¹ |cos (b t²)| ≤ b⁻¹ |cos (b t²)|`.
    calc ‖t • (Real.cos (b * t ^ 2) / (b * t ^ 2))‖
        = b⁻¹ * (t⁻¹ * ‖Real.cos (b * t ^ 2)‖) := by
          rw [norm_smul, norm_div, norm_mul, Real.norm_of_nonneg hb.le,
            Real.norm_of_nonneg ht0.le, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 2)]
          field_simp
      _ ≤ b⁻¹ * ‖Real.cos (b * t ^ 2)‖ := by
          gcongr
          exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ht.le)
  exact not_integrableOn_Ioi_cos_div
    ((integrableOn_Ioi_comp_mul_left_iff (fun u => Real.cos u / u) (c ^ 2) hb).1 h1)

end TauCeti
