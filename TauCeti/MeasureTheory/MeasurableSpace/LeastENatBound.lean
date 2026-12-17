/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import TauCeti.Data.ENat.LeastBound

/-!
# Measurability of the least natural number satisfying a predicate

For a family of predicates `P n : α → Prop`, the map `a ↦ leastENatBound (P · a)` sends `a` to
the least `n` with `P n a`, and to `⊤` when there is none. It is measurable when each set
`{a | P n a}` is measurable. A random time defined as the first time at which an event occurs
has this form.

## Main statements

* `TauCeti.measurable_leastENatBound`: the least bound of a family of measurable predicates is a
  measurable map into `ℕ∞`.
-/

public section

namespace TauCeti

/-- The least bound of a family of predicates is measurable when each predicate defines a
measurable set. -/
theorem measurable_leastENatBound {α : Type*} [MeasurableSpace α] {P : ℕ → α → Prop}
    (hP : ∀ n, MeasurableSet {a | P n a}) : Measurable fun a => leastENatBound (P · a) := by
  refine ENat.measurable_iff.2 fun n => ?_
  have hset : (fun a => leastENatBound (P · a)) ⁻¹' {(n : ℕ∞)} =
      {a | P n a} ∩ ⋂ m < n, {a | P m a}ᶜ := by
    ext a
    simp [leastENatBound_eq_natCast_iff]
  rw [hset]
  exact (hP n).inter (.biInter (Set.to_countable _) fun m _ => (hP m).compl)

end TauCeti
