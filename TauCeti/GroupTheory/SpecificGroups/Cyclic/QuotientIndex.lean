/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Index of a cyclic enlargement

The index after adjoining one element to a normal sublevel is the order of its class in
the quotient. This measures the period of a translation modulo the sublevel.
-/

public section

namespace Subgroup

/-- The order of the class of `z` in `J/J'` is the index of the subgroup obtained by
adjoining `z` to `J'`. -/
theorem relIndex_sup_zpowers_eq_orderOf {G : Type*} [Group G] {J J' : Subgroup G} (h : J' ≤ J)
    [(J'.subgroupOf J).Normal] (z : J) :
    J'.relIndex (J' ⊔ zpowers (z : G)) = orderOf (z : J ⧸ J'.subgroupOf J) := by
  have hz : zpowers (z : G) ≤ J := zpowers_le.mpr z.property
  have hpow : (zpowers (z : G)).subgroupOf J = zpowers z := by
    apply map_injective J.subtype_injective
    rw [map_subgroupOf_eq_of_le hz, MonoidHom.map_zpowers, coe_subtype]
  rw [← relIndex_subgroupOf (sup_le h hz), subgroupOf_sup h hz, hpow, relIndex_sup_left]
  simpa only [QuotientGroup.ker_mk', MonoidHom.map_zpowers, Nat.card_zpowers,
    QuotientGroup.mk'_apply] using
    (zpowers z).relIndex_ker (QuotientGroup.mk' (J'.subgroupOf J))

end Subgroup
