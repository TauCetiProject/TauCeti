/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Perm.Cycle.Type
import TauCeti.GroupTheory.Index.Basic

/-!
# Cyclic subgroups at prime index

* `Subgroup.exists_isCyclic_and_index_eq_natCard_of_index_prime` finds a cyclic subgroup
  whose index is the order of a given subgroup of prime index.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G] (H : Subgroup G)

/-- A subgroup of prime index gives a cyclic subgroup whose index equals the order of
the original subgroup. If the original subgroup is infinite, the trivial subgroup suffices. -/
theorem exists_isCyclic_and_index_eq_natCard_of_index_prime (hp : H.index.Prime) :
    ∃ C : Subgroup G, IsCyclic C ∧ C.index = Nat.card H := by
  by_cases h : Nat.card H = 0
  · exact ⟨⊥, inferInstance, by rw [index_bot, ← H.index_mul_card, h, mul_zero]⟩
  have : Finite G := H.finite_iff_finite_and_finiteIndex.mpr
    ⟨Nat.finite_of_card_ne_zero h, ⟨hp.ne_zero⟩⟩
  have : Fact H.index.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' H.index H.index_dvd_card
  let C := zpowers g
  have hc : Nat.card C = H.index := (Nat.card_zpowers g).trans hg
  exact ⟨C, inferInstance, TauCeti.index_eq_of_natCard_eq_mul hp.pos hc H.index_mul_card.symm⟩

end Subgroup
