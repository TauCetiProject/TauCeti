/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Improper integrals of real powers over the positive half-line

No power `z ^ s` is integrable on `(0, ∞)`: it fails to be so at the origin for `s ≤ -1` and at
infinity for `s ≥ -1`. The smaller of two powers is integrable as soon as their exponents lie on
opposite sides of `-1`. Such a minimum is the usual dominating function on `(0, ∞)`.

The inverse of the power `x ↦ c x ^ (-α)` is `z ↦ (c / z) ^ (1 / α)`. Changing variables along it
turns a Lebesgue integral over `(0, ∞)` into an integral against `α c x ^ (-α - 1) dx`.

## Main results

* `TauCeti.integrableOn_Ioi_min_rpow`: `min (A z ^ (-a), B z ^ (-b))` is integrable on `(0, ∞)` for
  `b < 1 < a` and `A, B ≥ 0`.
* `TauCeti.integral_Ioi_comp_div_rpow_inv`: the change of variables `z = c x ^ (-α)`.
-/

public section

open MeasureTheory Real Set

namespace TauCeti

/-- For `b < 1 < a` and `A, B ≥ 0`, the smaller of `A z ^ (-a)` and `B z ^ (-b)` is integrable on
`(0, ∞)`: the second power is integrable at the origin and the first at infinity. -/
theorem integrableOn_Ioi_min_rpow {a b A B : ℝ} (hb : b < 1) (ha : 1 < a) (hA : 0 ≤ A)
    (hB : 0 ≤ B) : IntegrableOn (fun z : ℝ ↦ min (A * z ^ (-a)) (B * z ^ (-b))) (Ioi 0) := by
  have hm : Measurable fun z : ℝ ↦ min (A * z ^ (-a)) (B * z ^ (-b)) := by fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  constructor
  · have hint : IntegrableOn (fun z : ℝ ↦ B * z ^ (-b)) (Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul B
    refine hint.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    have := hz.1
    rw [Real.norm_of_nonneg (by positivity)]
    exact min_le_right _ _
  · have hint : IntegrableOn (fun z : ℝ ↦ A * z ^ (-a)) (Ioi 1) :=
      ((integrableOn_Ioi_rpow_iff one_pos).2 (by linarith)).const_mul A
    refine hint.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 1 < z)
    have : 0 < z := one_pos.trans hz
    rw [Real.norm_of_nonneg (by positivity)]
    exact min_le_left _ _

/-- The change of variables `z = c x ^ (-α)` on `(0, ∞)`, for `α ≥ 0` and `c ≥ 0`. If `α = 0`
or `c = 0`, both sides are zero. -/
theorem integral_Ioi_comp_div_rpow_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) {α c : ℝ} (hα : 0 ≤ α) (hc : 0 ≤ c) :
    ∫ z in Ioi 0, g ((c / z) ^ α⁻¹) = (α * c) • ∫ x in Ioi 0, x ^ (-α - 1) • g x := by
  -- A nonzero constant is not integrable on `(0, ∞)`, so its integral is zero.
  have hconst (e : E) : ∫ _ in Ioi (0 : ℝ), e = 0 := by
    by_cases he : e = 0
    · simp [he]
    · exact integral_undef (by simp [integrable_const_iff, isFiniteMeasure_iff, he])
  rcases hα.eq_or_lt with rfl | hα
  · simp [hconst]
  rcases hc.eq_or_lt with rfl | hc
  · simp [hα.ne', hconst]
  have h1 := integral_comp_mul_left_Ioi' (fun z : ℝ ↦ g ((c / z) ^ α⁻¹)) 0 hc
  have h2 := integral_comp_rpow_Ioi (fun y ↦ g ((c / (c * y)) ^ α⁻¹)) (neg_ne_zero.2 hα.ne')
  rw [mul_zero] at h1
  rw [← h1, ← h2, mul_comm α, mul_smul]
  congr 1
  refine Eq.trans ?_ (integral_smul α _)
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  have : (c / (c * x ^ (-α))) ^ α⁻¹ = x := by
    rw [div_mul_cancel_left₀ hc.ne', rpow_neg hx.le, inv_inv, rpow_rpow_inv hx.le hα.ne']
  simp only [this, abs_neg, abs_of_pos hα, mul_smul]

end TauCeti
