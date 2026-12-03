/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Gluing, images and endpoints of order-connected sets

In a linear order, the part of an order-connected set `s` at or below a point `p` and the part of
an order-connected set `t` above `p` glue to an order-connected set, provided `p` lies in both sets
whenever both parts are nonempty. This complements Mathlib's `Set.OrdConnected.inter`, which
intersects order-connected sets; the union of two order-connected sets is order connected only
when nothing between them is missing, and the condition at `p` closes the possible gap at the join.

An order embedding whose range is order-connected, such as the inclusion of `ℝ` in `EReal`, maps
order-connected sets to order-connected sets. In a complete linear order, an order-connected set
contains every point strictly between its infimum and its supremum; Mathlib's
`IsConnected.Ioo_csInf_csSup_subset` is the topological, conditionally complete form of this.

## Main results

* `Set.OrdConnected.inter_Iic_union_inter_Ioi`: gluing `s ∩ Iic p` to `t ∩ Ioi p`.
* `OrderEmbedding.ordConnected_image`: images under an order embedding with order-connected range.
* `Set.OrdConnected.Ioo_sInf_sSup_subset`: `Ioo (sInf s) (sSup s) ⊆ s`.
-/

public section

namespace Set

variable {α : Type*} [LinearOrder α] {s t : Set α} {p : α}

/-- Let `s` and `t` be order-connected sets in a linear order, and suppose that `p` lies in both
`s` and `t` whenever `s` has a point at or below `p` and `t` has a point above `p`. Then gluing
the part of `s` at or below `p` to the part of `t` above `p` gives an order-connected set.

The condition at `p` cannot be dropped: in `ℕ`, `s = {0}`, `t = {2}` and `p = 1` glue to
`{0, 2}`. -/
theorem OrdConnected.inter_Iic_union_inter_Ioi (hs : s.OrdConnected) (ht : t.OrdConnected)
    (hp : (s ∩ Iic p).Nonempty → (t ∩ Ioi p).Nonempty → p ∈ s ∩ t) :
    (s ∩ Iic p ∪ t ∩ Ioi p).OrdConnected := by
  refine ⟨?_⟩
  rintro i (⟨his, hip⟩ | ⟨hit, hpi⟩) k (⟨hks, hkp⟩ | ⟨hkt, hpk⟩) j ⟨hij, hjk⟩
  · exact Or.inl ⟨hs.out his hks ⟨hij, hjk⟩, hjk.trans hkp⟩
  · obtain ⟨hps, hpt⟩ := hp ⟨i, his, hip⟩ ⟨k, hkt, hpk⟩
    rcases le_or_gt j p with hjp | hpj
    · exact Or.inl ⟨hs.out his hps ⟨hij, hjp⟩, hjp⟩
    · exact Or.inr ⟨ht.out hpt hkt ⟨hpj.le, hjk⟩, hpj⟩
  · exact absurd (hij.trans hjk) (hkp.trans_lt hpi).not_ge
  · exact Or.inr ⟨ht.out hit hkt ⟨hij, hjk⟩, hpi.trans_le hij⟩

/-- In a complete linear order, an order-connected set contains every point strictly between its
infimum and its supremum. -/
theorem OrdConnected.Ioo_sInf_sSup_subset {α : Type*} [CompleteLinearOrder α] {s : Set α}
    (hs : s.OrdConnected) : Ioo (sInf s) (sSup s) ⊆ s := fun _ hx ↦
  let ⟨_, hy, hyx⟩ := sInf_lt_iff.1 hx.1
  let ⟨_, hz, hxz⟩ := lt_sSup_iff.1 hx.2
  hs.out hy hz ⟨hyx.le, hxz.le⟩

end Set

namespace OrderEmbedding

/-- An order embedding whose range is order-connected maps order-connected sets to
order-connected sets. -/
theorem ordConnected_image {α β : Type*} [Preorder α] [Preorder β] (e : α ↪o β)
    (he : (Set.range e).OrdConnected) {s : Set α} (hs : s.OrdConnected) :
    (e '' s).OrdConnected := by
  refine ⟨?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ z hz
  obtain ⟨w, rfl⟩ := he.out ⟨x, rfl⟩ ⟨y, rfl⟩ hz
  exact ⟨w, hs.out hx hy ⟨e.le_iff_le.1 hz.1, e.le_iff_le.1 hz.2⟩, rfl⟩

end OrderEmbedding
