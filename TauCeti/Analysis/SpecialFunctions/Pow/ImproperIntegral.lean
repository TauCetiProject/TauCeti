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
# Change of variables along a negative power on the positive half-line

The inverse of the power `x ↦ c x ^ (-α)` is `z ↦ (c / z) ^ (1 / α)`. Changing variables along it
turns a Lebesgue integral over `(0, ∞)` into an integral against `α c x ^ (-α - 1) dx`.

## Main results

* `TauCeti.integral_Ioi_comp_div_rpow_inv`: the change of variables `z = c x ^ (-α)`.
-/

public section

open MeasureTheory Real Set

namespace TauCeti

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
