/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.AddCircle.Defs
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Empirical measures of circle rotations

`AddCircle.empiricalMeasure_add_nsmul_eq_empiricalMeasure_add` identifies the empirical measure
of a finite segment of a circle rotation with `MeasureTheory.empiricalMeasure`, using
`TauCeti.Probability.empiricalMeasure_iterate_toMeasure`.
-/

public section

namespace AddCircle

/-- The measure underlying `TauCeti.Probability.empiricalMeasure` of the first `N + 1` points
`x₀ + n • a` is `MeasureTheory.empiricalMeasure` for the translation `(a + ·)` at `x₀`. -/
theorem empiricalMeasure_add_nsmul_eq_empiricalMeasure_add {T : ℝ}
    [MeasurableSpace (AddCircle T)] (x₀ a : AddCircle T) (N : ℕ) :
    (TauCeti.Probability.empiricalMeasure (fun n : ℕ ↦ x₀ + n • a) N :
      MeasureTheory.Measure (AddCircle T)) = MeasureTheory.empiricalMeasure (a + ·) x₀ N := by
  simpa only [add_left_iterate_apply, add_comm (x₀ : AddCircle T)] using
    TauCeti.Probability.empiricalMeasure_iterate_toMeasure (a + ·) x₀ N

end AddCircle
