/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.SineWeights

/-!
# Checks for the sine weights of a slope

* The sine weights of `(1/3, 1/3)` are `(√3/2, √3/2, √3/2)`, a multiple of the uniform weights.
* The sine weights of `(1/2, 1/4)` are `(1, √2/2, √2/2)`; they are liquid, since `1 < √2`.
* At the boundary slope `(1/2, 0)` the formula gives `(1, 0, 1)`. These weights are not liquid,
  since liquid weights are positive, so slopes on the edges need a different construction.
-/

public section

open Real

namespace TauCeti.Examples.LozengeSineWeights

/-- The sine weights of the slope `(1/3, 1/3)`. -/
theorem lozengeSineWeights_third_third :
    lozengeSineWeights (1 / 3) (1 / 3) = fun _ => √3 / 2 := by
  have h : sin (π * (1 / 3)) = √3 / 2 := by rw [mul_one_div, sin_pi_div_three]
  rw [lozengeSineWeights_def, show (1 : ℝ) - 1 / 3 - 1 / 3 = 1 / 3 by norm_num, h]
  ext k
  fin_cases k <;> rfl

/-- The sine weights of the slope `(1/2, 1/4)`. -/
theorem lozengeSineWeights_half_quarter :
    lozengeSineWeights (1 / 2) (1 / 4) = ![1, √2 / 2, √2 / 2] := by
  rw [lozengeSineWeights_def, show (1 : ℝ) - 1 / 2 - 1 / 4 = 1 / 4 by norm_num, mul_one_div,
    mul_one_div, sin_pi_div_two, sin_pi_div_four]

/-- The weights `(1, √2/2, √2/2)` are liquid, as the sine weights of `(1/2, 1/4)`. -/
theorem isLiquidWeights_one_sqrt_two_div_two : IsLiquidWeights 1 (√2 / 2) (√2 / 2) := by
  have h := isLiquidWeights_lozengeSineWeights (s := 1 / 2) (t := 1 / 4) (by norm_num)
    (by norm_num) (by norm_num)
  rw [lozengeSineWeights_half_quarter] at h
  exact h

/-- At the boundary slope `(1/2, 0)` the formula for the sine weights gives `(1, 0, 1)`. -/
theorem lozengeSineWeights_half_zero : lozengeSineWeights (1 / 2) 0 = ![1, 0, 1] := by
  rw [lozengeSineWeights_def, show (1 : ℝ) - 1 / 2 - 0 = 1 / 2 by norm_num, mul_one_div,
    sin_pi_div_two, mul_zero, sin_zero]

/-- The weights `(1, 0, 1)` are not liquid. -/
theorem not_isLiquidWeights_one_zero_one : ¬IsLiquidWeights 1 0 1 :=
  fun h => h.pos_snd.ne rfl

end TauCeti.Examples.LozengeSineWeights
