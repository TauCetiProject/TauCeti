/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Nat.Hom
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.Measure.Map

/-!
# Pushing measures on `ℕ` forward along multiples

For an element `a` of an additive monoid `α`, `multiplesHom α a` sends `n` to `n • a`. Pushing a
measure `ν` on `ℕ` forward along it gives a measurable singleton `{n • a}` the mass `ν {n}`
whenever `n` is the only index of that multiple, as for a nonzero step in `ℤ` or `ℝ≥0`. This
transports masses of measures on `ℕ`, such as integer renewal measures, to the multiples of `a`.
-/

public section

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] [AddMonoid α] {a : α}

/-- Pushing a measure `ν` on `ℕ` forward along the multiples of `a` gives a measurable singleton
`{n • a}` the mass `ν {n}` when `n` is the only index of that multiple. -/
theorem map_multiplesHom_apply_singleton_nsmul (ν : Measure ℕ) {n : ℕ}
    (hs : MeasurableSet ({n • a} : Set α)) (hn : ∀ m : ℕ, m • a = n • a → m = n) :
    ν.map (multiplesHom α a) {n • a} = ν {n} := by
  have hpre : multiplesHom α a ⁻¹' {n • a} = {n} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨by simp, ?_⟩
    simpa only [Set.mem_preimage, Set.mem_singleton_iff, multiplesHom_apply] using hn
  rw [map_apply (measurable_of_countable _) hs, hpre]

end MeasureTheory.Measure
