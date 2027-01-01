/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.RCLike
import Mathlib.MeasureTheory.Integral.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Exp.Decay
import TauCeti.Basic.Complex.PartialFractions
import TauCeti.MeasureTheory.Integral.Exp.Complex

/-!
# Integrability of a complex exponential times a rational function

Integrability of `e^{−at}/(t + b)`, `e^{−ct}/(a² + t²)` and `t e^{−ct}/(a² + t²)` in the real
variable `t`, for complex parameters. The denominator must have no zero on the closed interval: on
`[x, y]` for a bounded interval, and on `[x, ∞)`, endpoint `x` included, for each of the three
results over the half-line `(x, ∞)`, since a zero at `x` can destroy integrability.

## Main results

* `TauCeti.intervalIntegrable_exp_neg_mul_div_add`: `e^{−at}/(t + b)` on a bounded interval, for
  every `a`, when `t + b` has no zero on the closed interval.
* `TauCeti.integrableOn_exp_neg_mul_div_add`: `e^{−at}/(t + b)` on `(x, ∞)`, for `Re a > 0`,
  when `t + b` has no zero on `[x, ∞)`.
* `TauCeti.integrableOn_exp_neg_mul_div_sq_add_sq`: `e^{−ct}/(a² + t²)` on `(x, ∞)`, for
  `Re c ≥ 0`, when `a² + t²` has no zero on `[x, ∞)`.
* `TauCeti.integrableOn_mul_exp_neg_mul_div_sq_add_sq`: `t e^{−ct}/(a² + t²)` on `(x, ∞)`, for
  `Re c > 0`, when `a² + t²` has no zero on `[x, ∞)`.
-/

public section

open Complex Filter MeasureTheory Set Asymptotics
open scoped Interval Topology

namespace TauCeti

/-- `e^{−at}/(t + b)` is integrable between `x` and `y` when `t + b` has no zero there. -/
theorem intervalIntegrable_exp_neg_mul_div_add {a b : ℂ} {x y : ℝ} {μ : Measure ℝ}
    [IsLocallyFiniteMeasure μ] (h : ∀ t ∈ uIcc x y, (t : ℂ) + b ≠ 0) :
    IntervalIntegrable (fun t : ℝ ↦ cexp (-(a * t)) / (t + b)) μ x y :=
  ContinuousOn.intervalIntegrable <| ContinuousOn.div (by fun_prop) (by fun_prop) h

/-- For `Re a > 0`, `e^{−at}/(t + b)` is integrable on `(x, ∞)` when `t + b` has no zero for
`t ≥ x`. -/
theorem integrableOn_exp_neg_mul_div_add {a b : ℂ} {x : ℝ} (ha : 0 < a.re)
    (h : ∀ t : ℝ, x ≤ t → (t : ℂ) + b ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ cexp (-(a * t)) / (t + b)) (Ioi x) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ ((t : ℂ) + b)⁻¹) (Ici x) :=
    ContinuousOn.inv₀ (by fun_prop) h
  have hinv : Tendsto (fun t : ℝ ↦ ((t : ℂ) + b)⁻¹) atTop (𝓝 0) :=
    tendsto_inv₀_cobounded.comp
      ((tendsto_add_const_cobounded b).comp (RCLike.tendsto_ofReal_atTop_cobounded ℂ))
  have hint := integrableOn_cexp_neg_mul_smul_of_isBigO_exp (c := 0)
    (hcont.locallyIntegrableOn measurableSet_Ici) (by simpa using hinv.isBigO_one ℝ) ha
  simpa only [neg_mul, smul_eq_mul, ← div_eq_mul_inv] using hint.mono_set Ioi_subset_Ici_self

variable {a c : ℂ} {x : ℝ}

/-- For `Re c ≥ 0`, `e^{−ct}/(a² + t²)` is integrable on `(x, ∞)` when `a² + t²` has no zero for
`t ≥ x`. -/
theorem integrableOn_exp_neg_mul_div_sq_add_sq (hc : 0 ≤ c.re)
    (h : ∀ t : ℝ, x ≤ t → a ^ 2 + (t : ℂ) ^ 2 ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ cexp (-(c * t)) / (a ^ 2 + (t : ℂ) ^ 2)) (Ioi x) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ cexp (-(c * t)) / (a ^ 2 + (t : ℂ) ^ 2)) (Ici x) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) h
  refine ((hcont.locallyIntegrableOn measurableSet_Ici).integrableOn_of_isBigO_atTop
    (g := fun t ↦ t ^ (-2 : ℝ)) ?_ ⟨Ioi 1, Ioi_mem_atTop 1,
      integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos⟩).mono_set Ioi_subset_Ici_self
  -- for `t ≥ 2 ‖a‖` the denominator is at least `t²/2` and the numerator at most `1`
  refine .of_bound 2 ?_
  filter_upwards [eventually_ge_atTop (2 * ‖a‖), eventually_gt_atTop 0] with t hta ht
  have hden : t ^ 2 / 2 ≤ ‖a ^ 2 + (t : ℂ) ^ 2‖ := by
    have h₁ := norm_sub_le_norm_add ((t : ℂ) ^ 2) (a ^ 2)
    rw [norm_pow, norm_pow, norm_real, Real.norm_of_nonneg ht.le, add_comm ((t : ℂ) ^ 2)] at h₁
    nlinarith [norm_nonneg a]
  have hnum : ‖cexp (-(c * t))‖ ≤ 1 := by
    simpa only [neg_mul] using Complex.norm_exp_neg_mul_ofReal_le_one hc ht.le
  rw [norm_div, Real.rpow_neg ht.le, Real.rpow_two, norm_inv, norm_pow, Real.norm_of_nonneg ht.le]
  calc ‖cexp (-(c * t))‖ / ‖a ^ 2 + (t : ℂ) ^ 2‖ ≤ 1 / (t ^ 2 / 2) := by gcongr
    _ = 2 * (t ^ 2)⁻¹ := by field_simp

/-- For `Re c > 0`, `t e^{−ct}/(a² + t²)` is integrable on `(x, ∞)` when `a² + t²` has no zero for
`t ≥ x`. -/
theorem integrableOn_mul_exp_neg_mul_div_sq_add_sq (hc : 0 < c.re)
    (h : ∀ t : ℝ, x ≤ t → a ^ 2 + (t : ℂ) ^ 2 ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ t * cexp (-(c * t)) / (a ^ 2 + (t : ℂ) ^ 2)) (Ioi x) := by
  have hmul (t : ℝ) (ht : x ≤ t) : ((t : ℂ) + a * I) * (t + -(a * I)) ≠ 0 := by
    rw [← sub_eq_add_neg, ← sq_add_sq_eq_mul]
    exact h t ht
  have hint := ((integrableOn_exp_neg_mul_div_add hc
    fun t ht ↦ left_ne_zero_of_mul (hmul t ht)).add (integrableOn_exp_neg_mul_div_add hc
      fun t ht ↦ right_ne_zero_of_mul (hmul t ht))).div_const 2
  refine IntegrableOn.congr_fun hint (fun t ht ↦ ?_) measurableSet_Ioi
  rw [mul_div_sq_add_sq_eq (h t (le_of_lt ht)), sub_eq_add_neg _ (a * I), Pi.add_apply]

end TauCeti
