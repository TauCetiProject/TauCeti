/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Countable
public import Mathlib.GroupTheory.Coset.Basic

/-!
# Avoiding countably many cosets

No countable family of cosets of a countable subgroup covers an uncountable group.
This gives a direction in `Kˣ` outside countably many forbidden classes modulo `q^ℤ`.
-/

public section

open Set

/-- Countably many cosets of a countable subgroup cannot cover an uncountable group. -/
theorem Set.Countable.exists_mk_notMem {G : Type*} [Group G] [Uncountable G]
    {H : Subgroup G} [Countable H] {s : Set (G ⧸ H)} (hs : s.Countable) :
    ∃ c : G, QuotientGroup.mk c ∉ s := by
  by_contra! h
  have : Countable (G ⧸ H) := countable_univ_iff.mp
    (hs.mono fun x _ ↦ by
      obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective x
      exact h c)
  have : Countable G :=
    (Subgroup.groupEquivQuotientProdSubgroup (s := H)).countable_iff.mpr inferInstance
  exact not_countable_univ (countable_univ (α := G))
