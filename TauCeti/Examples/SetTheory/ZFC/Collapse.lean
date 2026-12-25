/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.ZFC.Class.Collapse

/-!
# Examples: the transitive collapse

* The collapse of the order of the ordinals has the class of all ordinals as its range, so the
  collapse of a relation on a large type need not have a set as its range.
* Extensionality is needed for injectivity: the empty relation on `ℕ` is well-founded and set-like,
  and its collapse is constant.
* Well-foundedness is needed for existence: the relation on `ℕ` whose only predecessor of `x` is
  `x + 1` is extensional and set-like, and no map `g` to sets satisfies `g x = {g (x + 1)}`.
-/

public section

universe u

namespace TauCeti.Examples.Collapse

/-- The range of the collapse of the order of the ordinals is the class of all ordinals. -/
example : Set.range (WellFounded.collapse.{u} fun a b : Ordinal.{u} ↦ a < b) =
    {x : ZFSet.{u} | x.IsOrdinal} := by
  rw [WellFounded.collapse_lt_eq_toZFSet]
  exact Set.ext fun x ↦ ZFSet.isOrdinal_iff_mem_range_toZFSet.symm

/-- The empty relation on `ℕ` is well-founded. -/
local instance wellFounded_emptyRelation : WellFounded (emptyRelation : ℕ → ℕ → Prop) :=
  emptyWf.wf

/-- The collapse of the empty relation on `ℕ` is constant with value `∅`. -/
example (n : ℕ) : WellFounded.collapse.{u} (emptyRelation : ℕ → ℕ → Prop) n = ∅ := by
  simp [ZFSet.eq_empty, emptyRelation]

/-- The empty relation on `ℕ` is not extensional. -/
example : ¬∀ x y : ℕ, (∀ z, emptyRelation z x ↔ emptyRelation z y) → x = y :=
  fun h ↦ zero_ne_one (h 0 1 fun _ ↦ Iff.rfl)

/-- The relation `y = x + 1` on `ℕ` is extensional. -/
example (x y : ℕ) (h : ∀ z, z = x + 1 ↔ z = y + 1) : x = y := by
  simpa using h (x + 1)

/-- No map to sets collapses the relation `y = x + 1` on `ℕ`, which is not well-founded: its values
would form an infinite descending sequence for membership. -/
example : ¬∃ g : ℕ → ZFSet.{u}, ∀ x, g x = {g (x + 1)} := by
  rintro ⟨g, hg⟩
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := ZFSet.mem_wf.has_min (Set.range g) (Set.range_nonempty g)
  exact hn _ (Set.mem_range_self (n + 1)) (by rw [hg n]; exact ZFSet.mem_singleton.2 rfl)

end TauCeti.Examples.Collapse
