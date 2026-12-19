/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The sign of `cos (2π x)`

The function `x ↦ cos (2π x)` has period one. It is positive for `x` within a quarter of an integer
and negative for `x` within a quarter of an integer plus one half. This file records the two
quarter-period sign facts on the period `(-1/4, 3/4)`, together with the period-one shift, in the
form `cos (2 * π * x)` in which the function appears for graphs and heights on `ℝ / ℤ`.

## Main results

* `TauCeti.cos_two_pi_mul_pos_of_mem_Ioo`: `0 < cos (2π x)` for `-1/4 < x < 1/4`.
* `TauCeti.cos_two_pi_mul_neg_of_mem_Ioo`: `cos (2π x) < 0` for `1/4 < x < 3/4`.
* `TauCeti.cos_two_pi_mul_add_one`: `cos (2π (x + 1)) = cos (2π x)`.
-/

public section

open Real

namespace TauCeti

/-- For `-1/4 < x < 1/4`, the cosine of `2π x` is positive. -/
theorem cos_two_pi_mul_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-(1 / 4) : ℝ) (1 / 4)) :
    0 < cos (2 * π * x) :=
  cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos, hx.1], by nlinarith [pi_pos, hx.2]⟩

/-- For `1/4 < x < 3/4`, the cosine of `2π x` is negative. -/
theorem cos_two_pi_mul_neg_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4)) :
    cos (2 * π * x) < 0 :=
  cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [pi_pos, hx.1]) (by nlinarith [pi_pos, hx.2])

/-- The function `x ↦ cos (2π x)` has period one. -/
theorem cos_two_pi_mul_add_one (x : ℝ) : cos (2 * π * (x + 1)) = cos (2 * π * x) := by
  rw [mul_add, mul_one, cos_add_two_pi]

end TauCeti
