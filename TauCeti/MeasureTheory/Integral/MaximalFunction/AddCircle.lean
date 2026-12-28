/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.MeasureTheory.Integral.MaximalFunction.Measure
import TauCeti.MeasureTheory.Measure.AddCircle.Ball

/-!
# The maximal function of a measure on a circle

The balls of positive radius in the circle `ℝ ⧸ ℤT` are the centred open arcs, for radii at most
`T / 2`, and the whole circle, for radii greater than `T / 2`. So the maximal function of a measure
`ν` is the supremum of `ν I / |I|` over the open arcs `I` centred at the given point and the whole
circle `I`, where `|I|` is the length or the normalized length of `I`. This file proves the weak
type `(1, 1)` inequality with constant three for every measure `ν`, which may be singular.

## Main results

* `MeasureTheory.Measure.mul_volume_lt_maximalFunction_le`: `t * |{x | t < M ν x}| ≤ 3 * ν univ`
  for every measure `ν` on the circle, with the maximal function for arc length.
* `MeasureTheory.Measure.mul_haarAddCircle_lt_maximalFunction_le`: the same for normalized arc
  length.

## References

* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, 1987, Chapters 7 and 11.
-/

public section

open Set

open scoped ENNReal

namespace MeasureTheory.Measure

variable {T : ℝ} [Fact (0 < T)]

/-- **Weak type inequality on the circle.** The set where the maximal function of `ν` for arc length
exceeds `t` satisfies `t * |{x | t < M ν x}| ≤ 3 * ν univ`, for every measure `ν` on the circle. -/
theorem mul_volume_lt_maximalFunction_le (ν : Measure (AddCircle T)) (t : ℝ≥0∞) :
    t * volume {x | t < ν.maximalFunction volume x} ≤ 3 * ν univ := by
  simpa using mul_measure_lt_maximalFunction_le_three_pow (n := 1) (fun τ hτ x r _ ↦ by
    simpa using AddCircle.volume_ball_mul_le (by linarith) x r) ν t

/-- **Weak type inequality on the circle, normalized.** Let `m` be normalized arc length. The set
where the maximal function of `ν` for `m` exceeds `t` satisfies
`t * m {x | t < M ν x} ≤ 3 * ν univ`, for every measure `ν` on the circle. -/
theorem mul_haarAddCircle_lt_maximalFunction_le (ν : Measure (AddCircle T)) (t : ℝ≥0∞) :
    t * AddCircle.haarAddCircle {x | t < ν.maximalFunction AddCircle.haarAddCircle x} ≤
      3 * ν univ := by
  simpa using mul_measure_lt_maximalFunction_le_three_pow (n := 1) (fun τ hτ x r _ ↦ by
    simpa using AddCircle.haarAddCircle_ball_mul_le (by linarith) x r) ν t

end MeasureTheory.Measure
