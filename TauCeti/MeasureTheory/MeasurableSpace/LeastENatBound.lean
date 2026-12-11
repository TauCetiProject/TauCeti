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

* `TauCeti.leastENatBound_eq_coe_iff`: `leastENatBound P = n` exactly when `P n` holds and no
  `m < n` satisfies `P`.
* `TauCeti.measurable_leastENatBound`: the least bound of a family of measurable predicates is a
  measurable map into `ℕ∞`.
-/

public section

namespace TauCeti

/-- The least bound is the natural number `n` exactly when `n` satisfies the predicate and no
smaller natural number does. -/
theorem leastENatBound_eq_coe_iff {P : ℕ → Prop} {n : ℕ} :
    leastENatBound P = n ↔ P n ∧ ∀ m < n, ¬P m := by
  refine ⟨fun h => ?_, fun ⟨hn, hlt⟩ => le_antisymm (leastENatBound_le hn)
    (le_leastENatBound_iff.2 fun k hk => ?_)⟩
  · have hge := le_leastENatBound_iff.1 h.ge
    obtain ⟨m, hmn, hm⟩ := leastENatBound_le_iff.1 h.le
    have hmn' : m = n := le_antisymm hmn (by exact_mod_cast hge m hm)
    exact ⟨hmn' ▸ hm, fun k hk hPk => (ENat.natCast_lt_natCast.2 hk).not_ge (hge k hPk)⟩
  · exact_mod_cast not_lt.1 fun hkn => hlt k hkn hk

/-- The least bound of a family of predicates is measurable when each predicate defines a
measurable set. -/
theorem measurable_leastENatBound {α : Type*} [MeasurableSpace α] {P : ℕ → α → Prop}
    (hP : ∀ n, MeasurableSet {a | P n a}) : Measurable fun a => leastENatBound (P · a) := by
  refine ENat.measurable_iff.2 fun n => ?_
  have hset : (fun a => leastENatBound (P · a)) ⁻¹' {(n : ℕ∞)} =
      {a | P n a} ∩ ⋂ m < n, {a | P m a}ᶜ := by
    ext a
    simp [leastENatBound_eq_coe_iff]
  rw [hset]
  exact (hP n).inter (.biInter (Set.to_countable _) fun m _ => (hP m).compl)

end TauCeti
