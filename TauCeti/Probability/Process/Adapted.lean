/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Adapted

/-!
# Measurability of increments of strongly adapted processes

For a process `u` strongly adapted to a filtration `ℱ`, the value `u n` is `ℱ i`-strongly
measurable at every later time `i ≥ n`. Consequently the extended norm `‖u n - u l‖ₑ` of an
increment is `ℱ i`-measurable as soon as `n ≤ i` and `l ≤ i`
(`MeasureTheory.StronglyAdapted.measurable_eNorm_sub_of_le`). Such increments are the raw
material of oscillation and crossing arguments for adapted sequences.
-/

public section

namespace MeasureTheory

variable {Ω ι E : Type*} {m : MeasurableSpace Ω} [Preorder ι] [SeminormedAddCommGroup E]
  {ℱ : Filtration ι m} {u : ι → Ω → E}

/-- The extended norm of an increment `u n - u l` of a strongly adapted process is measurable with
respect to `ℱ i` at every time `i` after both `n` and `l`. -/
theorem StronglyAdapted.measurable_eNorm_sub_of_le (hu : StronglyAdapted ℱ u) {n l i : ι}
    (hn : n ≤ i) (hl : l ≤ i) : Measurable[ℱ i] fun ω ↦ ‖u n ω - u l ω‖ₑ :=
  ((hu.stronglyMeasurable_le hn).sub (hu.stronglyMeasurable_le hl)).eNorm

end MeasureTheory
