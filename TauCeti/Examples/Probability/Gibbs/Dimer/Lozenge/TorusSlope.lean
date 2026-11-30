/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dimer.Lozenge.TorusSlope

/-!
# Checks for the slopes of the torus measures

* For `n = 3` and `(s, t) = (1/3, 1/3)`, `μ^{1/3,1/3}_3` is the uniform measure on the torus
  tilings with height change `(1, 1)`, and its slope is exactly `(1/3, 1/3)`
  (`torusMeasure_three_third_third`, `lozengeSlope_torusMeasure_three_third_third`).
* For `(s, t) = (0, 0)` every `μ^{0,0}_n` with `n ≥ 1` has slope `(0, 0)`
  (`lozengeSlope_torusMeasure_zero_zero`).
-/

public section

namespace TauCeti.Examples.LozengeTorusSlope

open TauCeti

/-- `μ^{1/3,1/3}_3` is the uniform measure on the `3 × 3` torus tilings with height change
`(1, 1)`. -/
theorem torusMeasure_three_third_third :
    torusMeasure 3 (1 / 3) (1 / 3) = torusHeightMeasure 3 3 1 1 := by
  rw [torusMeasure_def]
  norm_num

/-- **The slope of `μ^{1/3,1/3}_3` is exactly `(1/3, 1/3)`.** -/
theorem lozengeSlope_torusMeasure_three_third_third :
    lozengeSlope (torusMeasure 3 (1 / 3) (1 / 3)) = (1 / 3, 1 / 3) := by
  rw [torusMeasure_three_third_third, lozengeSlope_torusHeightMeasure (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num

/-- Every `μ^{0,0}_n` with `n ≥ 1` has slope `(0, 0)`. -/
theorem lozengeSlope_torusMeasure_zero_zero {n : ℕ} (hn : 0 < n) :
    lozengeSlope (torusMeasure n 0 0) = (0, 0) := by
  rw [lozengeSlope_torusMeasure hn le_rfl le_rfl (by norm_num)]
  simp

end TauCeti.Examples.LozengeTorusSlope
