/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Difference.Basic
public import Mathlib.Probability.Process.Adapted

/-!
# Adaptedness of discrete differences

The initial value and all subsequent jumps are strongly measurable at their respective
times. In particular, one can randomize these jumps without assumptions on integrability.
-/

public section

open TauCeti

namespace MeasureTheory

/-- Taking differences, including the initial value at time zero, preserves strong
adaptedness to the original filtration. -/
theorem StronglyAdapted.jumpDiff {Ω E : Type*} {m : MeasurableSpace Ω}
    [AddGroup E] [TopologicalSpace E] [ContinuousSub E] {F : Filtration ℕ m}
    {f : ℕ → Ω → E} (hf : StronglyAdapted F f) : StronglyAdapted F (jumpDiff f) := by
  intro j
  cases j with
  | zero => rw [funext (jumpDiff_zero f)]; exact hf 0
  | succ j =>
    rw [funext (jumpDiff_succ f j)]
    exact (hf _).sub (hf.stronglyMeasurable_le j.le_succ)

end MeasureTheory
