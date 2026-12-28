/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Group.AddCircle

/-!
# The length of a ball in a circle

The ball of radius `r` in the circle `ℝ ⧸ ℤT` is a centred open arc if `0 < r ≤ T / 2`, and the
whole circle if `r > T / 2`. In both cases its length is `min T (2 r)`, so its length and its
normalized length grow at most linearly in the radius.

## Main results

* `AddCircle.volume_ball`: a ball of radius `r ≥ 0` has length `min T (2 r)`.
* `AddCircle.volume_ball_mul_le`, `AddCircle.haarAddCircle_ball_mul_le`: enlarging the radius of a
  ball by a factor `τ ≥ 1` multiplies its length, or normalized length, by at most `τ`.
-/

public section

open MeasureTheory Metric

namespace AddCircle

variable {T : ℝ} [hT : Fact (0 < T)]

/-- A ball of radius `r ≥ 0` in a circle of length `T` has length `min T (2 r)`. For `r < 0` the
ball is empty and `ENNReal.ofReal` sends the negative number `min T (2 r)` to zero. -/
theorem volume_ball (x : AddCircle T) (r : ℝ) :
    volume (ball x r) = ENNReal.ofReal (min T (2 * r)) := by
  rw [← measure_congr closedBall_ae_eq_ball, volume_closedBall]

/-- Enlarging the radius of a ball by a factor `τ ≥ 1` multiplies its length by at most `τ`. -/
theorem volume_ball_mul_le {τ : ℝ} (hτ : 1 ≤ τ) (x : AddCircle T) (r : ℝ) :
    volume (ball x (τ * r)) ≤ ENNReal.ofReal τ * volume (ball x r) := by
  rw [volume_ball, volume_ball, ← ENNReal.ofReal_mul (by linarith),
    mul_min_of_nonneg _ _ (by linarith : 0 ≤ τ)]
  exact ENNReal.ofReal_le_ofReal (min_le_min (le_mul_of_one_le_left hT.out.le hτ) (by linarith))

/-- Enlarging the radius of a ball by a factor `τ ≥ 1` multiplies its normalized length by at most
`τ`. -/
theorem haarAddCircle_ball_mul_le {τ : ℝ} (hτ : 1 ≤ τ) (x : AddCircle T) (r : ℝ) :
    haarAddCircle (ball x (τ * r)) ≤ ENNReal.ofReal τ * haarAddCircle (ball x r) := by
  refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hT.out).ne'
    ENNReal.ofReal_ne_top).1 ?_
  simpa [volume_eq_smul_haarAddCircle, mul_left_comm] using volume_ball_mul_le hτ x r

end AddCircle
