/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The sign of the real cotangent on `(0, π)`

On `(0, π)` the sine is positive, so the cotangent `cos x / sin x` has the sign of the cosine: it
is positive on `(0, π/2)` (`Real.cot_pos_iff_of_mem_Ioo`) and negative on `(π/2, π)`
(`Real.cot_neg_iff_of_mem_Ioo`).
-/

public section

open Set

namespace Real

/-- On `(0, π)`, `cot x > 0` iff `x < π/2`. -/
theorem cot_pos_iff_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo 0 π) : 0 < cot x ↔ x < π / 2 := by
  rw [cot_eq_cos_div_sin, div_pos_iff_of_pos_right (sin_pos_of_mem_Ioo hx)]
  refine ⟨fun h ↦ not_le.1 fun hx' ↦ (cos_nonpos_of_pi_div_two_le_of_le hx' ?_).not_gt h,
    fun h ↦ cos_pos_of_mem_Ioo ⟨by linarith [hx.1], h⟩⟩
  linarith [hx.2, pi_pos]

/-- On `(0, π)`, `cot x < 0` iff `π/2 < x`. -/
theorem cot_neg_iff_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo 0 π) : cot x < 0 ↔ π / 2 < x := by
  rw [cot_eq_cos_div_sin, div_lt_iff₀ (sin_pos_of_mem_Ioo hx), zero_mul]
  refine ⟨fun h ↦ not_le.1 fun hx' ↦ (cos_nonneg_of_mem_Icc ⟨?_, hx'⟩).not_gt h,
    fun h ↦ cos_neg_of_pi_div_two_lt_of_lt h (by linarith [hx.2, pi_pos])⟩
  linarith [hx.1, pi_pos]

end Real
