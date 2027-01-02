/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import TauCeti.MeasureTheory.Integral.CompactlySupported
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Cutoff functions on discs

For `R < R'` there is a continuous function on `ℂ` with values in `[0, 1]` which is equal to one on
the closed disc of radius `R`, has compact support in the open disc of radius `R'` about the same
centre, and has integral at most `π R'²`. This is
`IsCompact.exists_compactlySupported_eqOn_one_integral_le` with the area of the disc filled in.

## Main declarations

* `Complex.exists_compactlySupported_eqOn_one_closedBall_integral_le`: the cutoff function.
-/

public section

open MeasureTheory Metric Set
open scoped CompactlySupported

namespace Complex

/-- **Cutoff functions on discs.** For `R < R'` there is a continuous function with values in
`[0, 1]` and compact support in the open disc of radius `R'` about `a` which is equal to one on the
closed disc of radius `R`. Its integral is at most `π R'²`. -/
theorem exists_compactlySupported_eqOn_one_closedBall_integral_le (a : ℂ) {R R' : ℝ}
    (h : R < R') :
    ∃ β : C_c(ℂ, ℝ), EqOn β 1 (closedBall a R) ∧ tsupport β ⊆ ball a R' ∧
      (∀ v, β v ∈ Icc (0 : ℝ) 1) ∧ ∫ v, β v ≤ Real.pi * R' ^ 2 := by
  obtain ⟨β, h1, hs, h01, hβ⟩ :=
    (isCompact_closedBall a R).exists_compactlySupported_eqOn_one_integral_le isOpen_ball
      (closedBall_subset_ball h)
  refine ⟨β, h1, hs, h01,
    ((ENNReal.ofReal_le_iff_le_toReal measure_ball_lt_top.ne).1 (hβ volume)).trans ?_⟩
  rcases le_total 0 R' with hR | hR
  · exact (volume_real_ball a hR).le
  · rw [ball_eq_empty.2 hR, measure_empty, ENNReal.toReal_zero]
    positivity

end Complex
