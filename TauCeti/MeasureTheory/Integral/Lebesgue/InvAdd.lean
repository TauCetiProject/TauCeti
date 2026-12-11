/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The reciprocal on an interval of length one

By convexity of `t ↦ t⁻¹` on `(0, ∞)`, its integral over an interval of length one is at least
its value at the midpoint:

`(d + s + 2⁻¹)⁻¹ ≤ ∫⁻ y in (s, s + 1], (d + y)⁻¹`

for all real `d` and `s`, in `ℝ≥0∞`. When `d + s < 0` the integrand `(ENNReal.ofReal (d + y))⁻¹`
is `∞` on a subinterval of positive length and the right side is `∞`.

## Main results

* `TauCeti.inv_ofReal_le_setLIntegral_Ioc`: the midpoint lower bound above.

## Implementation notes

For `0 ≤ d + s` and `c = d + s + 2⁻¹`, the tangent line `t ↦ (2 c - t) / c²` of `t ↦ t⁻¹` at `c`
lies below it on `(0, ∞)` and has integral `c⁻¹` over `(s, s + 1]` in the variable `t = d + y`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- **The midpoint bound for the reciprocal**: for all real `d` and `s`,
`(d + s + 2⁻¹)⁻¹ ≤ ∫⁻ y in (s, s + 1], (d + y)⁻¹` in `ℝ≥0∞`. For `0 ≤ d + s` this is the
convexity of `t ↦ t⁻¹` through its tangent line at `d + s + 2⁻¹`; for `d + s < 0` the right side
is `∞`. -/
theorem inv_ofReal_le_setLIntegral_Ioc (d s : ℝ) :
    (ENNReal.ofReal (d + s + 2⁻¹))⁻¹ ≤ ∫⁻ y in Ioc s (s + 1), (ENNReal.ofReal (d + y))⁻¹ := by
  rcases lt_or_ge (d + s) 0 with h | h
  · have hpos : 0 < min (s + 1) (-d) - s := by
      rw [sub_pos, lt_min_iff]
      constructor <;> linarith
    calc _ ≤ ⊤ := le_top
      _ = ∫⁻ _ in Ioc s (min (s + 1) (-d)), ⊤ := by
          rw [setLIntegral_const, Real.volume_Ioc, ENNReal.top_mul (ENNReal.ofReal_pos.2 hpos).ne']
      _ ≤ _ := (setLIntegral_mono' measurableSet_Ioc fun y hy ↦ by
            rw [ENNReal.ofReal_of_nonpos (by linarith [hy.2, min_le_right (s + 1) (-d)]),
              ENNReal.inv_zero]).trans
          (lintegral_mono_set (Ioc_subset_Ioc_right (min_le_left _ _)))
  obtain ⟨c, hc⟩ : ∃ c, c = d + s + 2⁻¹ := ⟨_, rfl⟩
  have hc0 : 0 < c := by linarith
  have hint : ∫ y in Ioc s (s + 1), (2 * c - d - y) / c ^ 2 = c⁻¹ := by
    rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_left (fun y ↦ y), integral_id]
    field_simp
    rw [hc]
    ring
  rw [← hc, ← ENNReal.ofReal_inv_of_pos hc0, ← hint, ofReal_integral_eq_lintegral_ofReal
    (by fun_prop : Continuous fun y : ℝ ↦ (2 * c - d - y) / c ^ 2).integrableOn_Ioc
    ((ae_restrict_mem measurableSet_Ioc).mono fun y hy ↦
      div_nonneg (by linarith [hy.2]) (sq_nonneg c))]
  refine setLIntegral_mono' measurableSet_Ioc fun y hy ↦ ?_
  have hu : 0 < d + y := by linarith [hy.1]
  rw [← ENNReal.ofReal_inv_of_pos hu]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hu]
  nlinarith [sq_nonneg (c - (d + y))]

end TauCeti
