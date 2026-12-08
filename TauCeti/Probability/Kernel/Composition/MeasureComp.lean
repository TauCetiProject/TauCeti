/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.CompNotation

/-!
# Composition of a measure with a kernel

Composing a nonzero measure with a Markov kernel gives a nonzero measure, since composition
preserves the total mass.
-/

public section

open ProbabilityTheory

namespace MeasureTheory.Measure

/-- A Markov kernel sends a nonzero measure to a nonzero measure. -/
instance instNeZeroComp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [NeZero μ] {κ : Kernel α β} [IsMarkovKernel κ] : NeZero (κ ∘ₘ μ) := by
  refine ⟨fun h ↦ NeZero.ne μ ?_⟩
  rw [← measure_univ_eq_zero, ← comp_apply_univ (κ := κ), h, zero_apply]

end MeasureTheory.Measure
