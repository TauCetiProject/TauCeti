/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The functions `cos (2π x)` and `sin (2π x)`

The functions `x ↦ cos (2π x)` and `x ↦ sin (2π x)` have period one. The cosine is positive for
`x` within a quarter of an integer and negative for `x` within a quarter of an integer plus one
half. This file records the two quarter-period sign facts on the period `(-1/4, 3/4)`, together
with the period-one shifts and the shift of the sine by three quarters of a period, in the form
`cos (2 * π * x)` and `sin (2 * π * x)` in which the functions appear for graphs, heights and
Fourier modes on `ℝ / ℤ`.

## Main results

* `TauCeti.cos_two_pi_mul_pos_of_mem_Ioo`: `0 < cos (2π x)` for `-1/4 < x < 1/4`.
* `TauCeti.cos_two_pi_mul_neg_of_mem_Ioo`: `cos (2π x) < 0` for `1/4 < x < 3/4`.
* `TauCeti.cos_two_pi_mul_add_one`: `cos (2π (x + 1)) = cos (2π x)`.
* `TauCeti.sin_two_pi_mul_add_one`: `sin (2π (x + 1)) = sin (2π x)`.
* `TauCeti.cos_two_pi_mul_intCast_mul_add_one`: `cos (2π m (x + 1)) = cos (2π m x)` for an integer
  frequency `m`.
* `TauCeti.sin_two_pi_mul_intCast_mul_add_one`: `sin (2π m (x + 1)) = sin (2π m x)` for an integer
  frequency `m`.
* `Real.sin_two_pi_mul_three_quarters_add`: `sin (2π (3/4 + x)) = -cos (2π x)`.
* `Real.sin_two_pi_mul_three_quarters`: `sin (2π (3/4)) = -1`.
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

/-- The function `x ↦ sin (2π x)` has period one. -/
theorem sin_two_pi_mul_add_one (x : ℝ) : sin (2 * π * (x + 1)) = sin (2 * π * x) := by
  rw [mul_add, mul_one, sin_add_two_pi]

/-- For an integer `m`, the function `x ↦ cos (2π m x)` has period one. -/
theorem cos_two_pi_mul_intCast_mul_add_one (m : ℤ) (x : ℝ) :
    cos (2 * π * m * (x + 1)) = cos (2 * π * m * x) := by
  rw [show 2 * π * m * (x + 1) = 2 * π * m * x + m * (2 * π) by ring, cos_add_int_mul_two_pi]

/-- For an integer `m`, the function `x ↦ sin (2π m x)` has period one. -/
theorem sin_two_pi_mul_intCast_mul_add_one (m : ℤ) (x : ℝ) :
    sin (2 * π * m * (x + 1)) = sin (2 * π * m * x) := by
  rw [show 2 * π * m * (x + 1) = 2 * π * m * x + m * (2 * π) by ring, sin_add_int_mul_two_pi]

end TauCeti

namespace Real

/-- Shifted by three quarters of a period, the function `x ↦ sin (2π x)` is `x ↦ -cos (2π x)`. -/
theorem sin_two_pi_mul_three_quarters_add (x : ℝ) :
    sin (2 * π * (3 / 4 + x)) = -cos (2 * π * x) := by
  rw [show 2 * π * (3 / 4 + x) = 2 * π * x + π / 2 + π by ring, sin_add_pi, sin_add_pi_div_two]

/-- The function `x ↦ sin (2π x)` takes its minimum value `-1` at `3/4`. -/
@[simp] theorem sin_two_pi_mul_three_quarters : sin (2 * π * (3 / 4)) = -1 := by
  simpa using sin_two_pi_mul_three_quarters_add 0

end Real
