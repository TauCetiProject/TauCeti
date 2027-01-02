/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Antichain
public import Mathlib.Data.Finset.Pairwise
public import Mathlib.Order.Max

/-!
# Antichains

* `Finset.decidableIsAntichain`: the antichain condition on a finset is decidable whenever equality
  and the relation are decidable. This permits computing finite counts of antichains.
* `IsAntichain.subset_of_forall_exists_le`: an antichain is contained in every set with the property
  that each element of either set lies below an element of the other. So two such antichains are
  equal.
* `IsAntichain.isMin`: every element of an antichain that comprises the whole type is minimal.
-/

public section

/-- An antichain `s` in a partial order is contained in every set `t` with the property that each
element of either set lies below an element of the other. -/
theorem IsAntichain.subset_of_forall_exists_le {α : Type*} [PartialOrder α] {s t : Set α}
    (hs : IsAntichain (· ≤ ·) s) (hst : ∀ a ∈ s, ∃ b ∈ t, a ≤ b) (hts : ∀ b ∈ t, ∃ a ∈ s, b ≤ a) :
    s ⊆ t := fun a ha ↦ by
  obtain ⟨b, hb, hab⟩ := hst a ha
  obtain ⟨a', ha', hba'⟩ := hts b hb
  obtain rfl := hs.eq ha ha' (hab.trans hba')
  rwa [hab.antisymm hba']

/-- Every element of an antichain that comprises the whole type is minimal. -/
theorem IsAntichain.isMin {α : Type*} [LE α] {x : α}
    (h : IsAntichain (· ≤ ·) (Set.univ : Set α)) : IsMin x :=
  fun _ hyx ↦ by obtain rfl := h.eq (Set.mem_univ _) (Set.mem_univ _) hyx; exact hyx

namespace Finset

/-- The antichain condition on a finset is decidable for a decidable relation. -/
instance decidableIsAntichain {α : Type*} [DecidableEq α] {r : α → α → Prop}
    [DecidableRel r] (s : Finset α) : Decidable (IsAntichain r (s : Set α)) := by
  haveI : DecidableRel rᶜ := fun a b ↦ inferInstanceAs (Decidable (¬ r a b))
  -- `IsAntichain r` is defined as `Set.Pairwise rᶜ`, so reuse the finset pairwise instance.
  exact inferInstanceAs (Decidable ((s : Set α).Pairwise rᶜ))

end Finset
