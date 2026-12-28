/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# Measurability of Finset filter counts

This file records measurability of counting how many elements of a finite set satisfy a family of
measurable predicates.
-/

public section

namespace Finset

/-- Counting how many elements `i ∈ s` satisfy a measurable predicate `p i` is a measurable
function into `ℕ`. -/
theorem measurable_card_filter {ι Ω : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {p : ι → Ω → Prop} [∀ i ω, Decidable (p i ω)] (hp : ∀ i ∈ s, MeasurableSet {ω | p i ω}) :
    Measurable fun ω ↦ #{i ∈ s | p i ω} := by
  simp_rw [Finset.card_filter]
  exact Finset.measurable_fun_sum s fun i hi ↦
    Measurable.ite (hp i hi) measurable_const measurable_const

end Finset
