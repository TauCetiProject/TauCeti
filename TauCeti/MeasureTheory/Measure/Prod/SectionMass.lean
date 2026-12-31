/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Product measure of restricted families of sections

The product mass of a measurable family of sections with the second coordinate restricted
is the lower integral of their masses over that restriction.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory.Measure

/-- The set of the points `(x, y)` with `y ∈ s` and `x ∈ t y` has product mass
`∫⁻ y in s, μ (t y) ∂ν`. The set `s` need not be measurable. -/
theorem prod_apply_setOf_mem_and_mem {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] (s : Set β) {t : β → Set α}
    (ht : MeasurableSet {p : α × β | p.1 ∈ t p.2}) :
    μ.prod ν {p | p.2 ∈ s ∧ p.1 ∈ t p.2} = ∫⁻ y in s, μ (t y) ∂ν := by
  have h : {p : α × β | p.2 ∈ s ∧ p.1 ∈ t p.2} = {p | p.1 ∈ t p.2} ∩ Set.univ ×ˢ s := by
    ext p
    simp [and_comm]
  rw [h, ← restrict_apply ht, ← prod_restrict, restrict_univ, prod_apply_symm ht]
  rfl

end MeasureTheory.Measure
