/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Set.Defs
public import TauCeti.Order.PFilter
public import TauCeti.Order.PFilter.Generic

/-!
# Filters and genericity below a condition

Let `P` be a preorder, thought of as a preorder of forcing conditions in which smaller conditions
are stronger, and let `p : P`. The *restriction of `P` below `p`* is the subtype `Set.Iic p` of
conditions `q ≤ p`, with the inherited order; it has `p` as a weakest condition. This file shows
that forcing with `Set.Iic p` is forcing with `P` below `p`:

* two conditions below `p` are compatible in `Set.Iic p` exactly when they are compatible in `P`;
* a set of conditions is dense below `p` exactly when its members below `p` form a dense subset
  of `Set.Iic p`;
* the filters of `Set.Iic p` correspond to the filters of `P` containing `p`, a filter `F` going to
  its members below `p` and a filter `G` of `Set.Iic p` going to its upward closure in `P`
  (`Order.PFilter.orderIsoIic`);
* under this correspondence, a filter containing `p` is generic for the dense sets of `P` exactly
  when its restriction is generic for the dense sets of `Set.Iic p`.

The last point rests on the locality of genericity: a filter containing `p` meets every dense set
exactly when it meets every set dense below `p`
(`Order.PFilter.isGeneric_setOf_isCoinitialFor_Iic_iff`). A set `D` dense below `p` is not dense in
general, but adding to it the conditions incompatible with `p` makes it dense, and a filter
containing `p` can only meet the enlarged set inside `D`.

## Main declarations

* `Set.Iic.exists_le_le_iff`: compatibility below `p` is compatibility in `P`.
* `Set.Iic.isCoinitial_preimage_val_iff`, `Set.Iic.isCoinitial_iff`: density in `Set.Iic p` is
  density below `p`.
* `Order.PFilter.orderIsoIic`: the order isomorphism between the filters of `P` containing `p` and
  the filters of `Set.Iic p`.
* `Order.PFilter.isGeneric_orderIsoIic_iff`,
  `Order.PFilter.isGeneric_orderIsoIic_preimage_iff`: genericity of the restriction of a filter,
  for tests below `p` and for lower sets of `P`.
* `Order.PFilter.isGeneric_setOf_isCoinitialFor_Iic_iff`: a filter containing `p` is generic for
  the dense sets exactly when it is generic for the sets dense below `p`.
* `Order.PFilter.isGeneric_orderIsoIic_setOf_isCoinitial_iff`: a filter containing `p` is generic
  for the dense sets of `P` exactly when its restriction is generic for the dense sets of
  `Set.Iic p`.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §2 (dense sets below a condition and generic filters through it).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14.
-/

public section

open Set

variable {P : Type*} [Preorder P] {p : P}

namespace Set.Iic

/-- Two conditions below `p` have a common strengthening below `p` exactly when they have one
in `P`. -/
theorem exists_le_le_iff {a b : Iic p} :
    (∃ r : Iic p, r ≤ a ∧ r ≤ b) ↔ ∃ r : P, r ≤ a ∧ r ≤ b :=
  ⟨fun ⟨r, hra, hrb⟩ ↦ ⟨r, Subtype.coe_le_coe.2 hra, Subtype.coe_le_coe.2 hrb⟩,
    fun ⟨r, hra, hrb⟩ ↦ ⟨⟨r, hra.trans a.property⟩, Subtype.coe_le_coe.1 hra,
      Subtype.coe_le_coe.1 hrb⟩⟩

/-- A set `D` of conditions is dense below `p` exactly when its members below `p` form a dense
subset of `Set.Iic p`. -/
theorem isCoinitial_preimage_val_iff {D : Set P} :
    IsCoinitial (Subtype.val ⁻¹' D : Set (Iic p)) ↔ IsCoinitialFor (Iic p) D := by
  refine ⟨fun h q hq ↦ ?_, fun h q ↦ ?_⟩
  · obtain ⟨r, hr, hrq⟩ := h ⟨q, hq⟩
    exact ⟨r, hr, Subtype.coe_le_coe.2 hrq⟩
  · obtain ⟨d, hd, hdq⟩ := h q.property
    exact ⟨⟨d, hdq.trans q.property⟩, hd, Subtype.coe_le_coe.1 hdq⟩

/-- A set of conditions below `p` is dense in `Set.Iic p` exactly when it is dense below `p` as a
set of conditions of `P`. -/
theorem isCoinitial_iff {D : Set (Iic p)} :
    IsCoinitial D ↔ IsCoinitialFor (Iic p) (Subtype.val '' D) := by
  rw [← isCoinitial_preimage_val_iff, Subtype.val_injective.preimage_image]

end Set.Iic

namespace Order.PFilter

/-- The members below `p` of a filter containing `p` form a filter of `Set.Iic p`. -/
private theorem isPFilter_preimage_val {F : PFilter P} (hp : p ∈ F) :
    IsPFilter (Subtype.val ⁻¹' (F : Set P) : Set (Iic p)) := by
  refine isPFilter_iff.2 ⟨⟨⟨p, le_rfl⟩, hp⟩, fun a ha b hb ↦ ?_,
    fun a b hab ha ↦ F.mem_of_le (Subtype.coe_le_coe.2 hab) ha⟩
  obtain ⟨c, hc, hca, hcb⟩ := F.directed _ ha _ hb
  exact ⟨⟨c, hca.trans a.property⟩, hc, Subtype.coe_le_coe.1 hca, Subtype.coe_le_coe.1 hcb⟩

/-- The upward closure in `P` of a filter of `Set.Iic p` is a filter of `P`. -/
private theorem isPFilter_upperClosure_image_val (G : PFilter (Iic p)) :
    IsPFilter {q : P | ∃ r ∈ G, (r : P) ≤ q} := by
  obtain ⟨r, hr⟩ := G.nonempty
  refine isPFilter_iff.2 ⟨⟨r, r, hr, le_rfl⟩, ?_,
    fun a b hab ⟨r, hr, hra⟩ ↦ ⟨r, hr, hra.trans hab⟩⟩
  rintro a ⟨r, hr, hra⟩ b ⟨s, hs, hsb⟩
  obtain ⟨t, ht, htr, hts⟩ := G.directed r hr s hs
  exact ⟨(t : P), ⟨t, ht, le_rfl⟩, (Subtype.coe_le_coe.2 htr).trans hra,
    (Subtype.coe_le_coe.2 hts).trans hsb⟩

/-- **Restriction below a condition.** The filters of `P` containing `p` correspond to the filters
of `Set.Iic p`: a filter `F` containing `p` goes to its members below `p`, and a filter `G` of
`Set.Iic p` goes to its upward closure in `P`. -/
def orderIsoIic (p : P) : {F : PFilter P // p ∈ F} ≃o PFilter (Iic p) where
  toFun F := (isPFilter_preimage_val F.property).toPFilter
  invFun G := ⟨(isPFilter_upperClosure_image_val G).toPFilter, ⊤, G.top_mem,
    (Set.Iic.coe_top p).le⟩
  left_inv F := Subtype.ext <| SetLike.ext fun q ↦ by
    simp only [IsPFilter.mem_toPFilter, mem_ofPred_eq, mem_preimage, SetLike.mem_coe]
    refine ⟨fun ⟨r, hr, hrq⟩ ↦ F.val.mem_of_le hrq hr, fun hq ↦ ?_⟩
    obtain ⟨c, hc, hcq, hcp⟩ := F.val.directed q hq p F.property
    exact ⟨⟨c, hcp⟩, hc, hcq⟩
  right_inv G := SetLike.ext fun q ↦ by
    simp only [IsPFilter.mem_toPFilter, mem_ofPred_eq, mem_preimage, SetLike.mem_coe]
    exact ⟨fun ⟨r, hr, hrq⟩ ↦ G.mem_of_le (Subtype.coe_le_coe.1 hrq) hr,
      fun hq ↦ ⟨q, hq, le_rfl⟩⟩
  map_rel_iff' {F F'} := by
    simp only [Equiv.coe_fn_mk, ← SetLike.coe_subset_coe,
      IsPFilter.coe_toPFilter, ← Subtype.coe_le_coe]
    refine ⟨fun h q hq ↦ ?_, fun h q hq ↦ h hq⟩
    -- A member `q` of `F` lies above a member `c` of `F` below `p`, which the hypothesis puts
    -- into `F'`.
    obtain ⟨c, hc, hcq, hcp⟩ := F.val.directed q hq p F.property
    exact F'.val.mem_of_le hcq (@h ⟨c, hcp⟩ hc)

variable {F : {F : PFilter P // p ∈ F}} {G : PFilter (Iic p)}

/-- The restriction of a filter containing `p` consists of its members below `p`. -/
@[simp]
theorem mem_orderIsoIic {q : Iic p} : q ∈ orderIsoIic p F ↔ (q : P) ∈ F.val :=
  Iff.rfl

/-- The filter of `P` corresponding to a filter of `Set.Iic p` is its upward closure. -/
@[simp]
theorem mem_orderIsoIic_symm {q : P} : q ∈ ((orderIsoIic p).symm G).val ↔ ∃ r ∈ G, (r : P) ≤ q :=
  Iff.rfl

/-- The restriction below `p` of a filter containing `p` is generic for a family of tests below
`p` exactly when the filter is generic for the same tests, viewed as sets of conditions of `P`. -/
theorem isGeneric_orderIsoIic_iff {𝒟 : Set (Set (Iic p))} :
    (orderIsoIic p F).IsGeneric 𝒟 ↔ F.val.IsGeneric ((Subtype.val '' ·) '' 𝒟) := by
  simp only [isGeneric_iff, forall_mem_image, mem_orderIsoIic]
  exact forall₂_congr fun _ _ ↦ ⟨fun ⟨q, hq, hqD⟩ ↦ ⟨q, hq, q, hqD, rfl⟩,
    fun ⟨_, hq, r, hrD, hr⟩ ↦ ⟨r, hr ▸ hq, hrD⟩⟩

/-- A filter containing `p` meets each of a family of lower sets of `P` exactly when its
restriction below `p` meets the parts of these sets below `p`. Lower sets suffice in forcing: a
filter meets any set exactly when it meets its downward closure
(`Order.PFilter.exists_mem_lowerClosure_iff`). -/
theorem isGeneric_orderIsoIic_preimage_iff {𝒟 : Set (Set P)} (h𝒟 : ∀ D ∈ 𝒟, IsLowerSet D) :
    (orderIsoIic p F).IsGeneric ((Subtype.val ⁻¹' ·) '' 𝒟) ↔ F.val.IsGeneric 𝒟 := by
  simp only [isGeneric_iff, forall_mem_image]
  refine forall₂_congr fun D hD ↦ ⟨fun ⟨q, hq, hqD⟩ ↦ ⟨q, mem_orderIsoIic.1 hq, hqD⟩, fun h ↦ ?_⟩
  obtain ⟨q, hq, hqp, hqD⟩ := exists_mem_le_of_isLowerSet (h𝒟 D hD) h F.property
  exact ⟨⟨q, hqp⟩, mem_orderIsoIic.2 hq, hqD⟩

/-- **Genericity is local.** A filter containing `p` meets every dense set exactly when it meets
every set dense below `p`. -/
theorem isGeneric_setOf_isCoinitialFor_Iic_iff {G : PFilter P} (hp : p ∈ G) :
    G.IsGeneric {D | IsCoinitialFor (Iic p) D} ↔ G.IsGeneric {D | IsCoinitial D} := by
  refine ⟨fun h ↦ h.subset fun D hD q _ ↦ hD q, fun h ↦ isGeneric_iff.2 fun D hD ↦ ?_⟩
  -- The conditions of `D` together with those incompatible with `p` form a dense set. The filter
  -- meets it, and a member of the filter is compatible with `p`, so it lies in `D`.
  obtain ⟨q, hq, hqD | hqp⟩ := h.exists_mem (D := D ∪ {q | ¬∃ s, s ≤ q ∧ s ≤ p}) fun q ↦ by
    by_cases hc : ∃ s, s ≤ q ∧ s ≤ p
    · obtain ⟨s, hsq, hsp⟩ := hc
      obtain ⟨d, hd, hds⟩ := hD hsp
      exact ⟨d, .inl hd, hds.trans hsq⟩
    · exact ⟨q, .inr hc, le_rfl⟩
  · exact ⟨q, hq, hqD⟩
  · obtain ⟨s, -, hsq, hsp⟩ := G.directed q hq p hp
    exact (hqp ⟨s, hsq, hsp⟩).elim

/-- **Forcing below a condition.** A filter containing `p` meets every dense set of `P` exactly
when its restriction below `p` meets every dense set of `Set.Iic p`. -/
theorem isGeneric_orderIsoIic_setOf_isCoinitial_iff :
    (orderIsoIic p F).IsGeneric {D | IsCoinitial D} ↔ F.val.IsGeneric {D | IsCoinitial D} := by
  rw [← isGeneric_setOf_isCoinitialFor_Iic_iff F.property]
  refine ⟨fun h ↦ isGeneric_iff.2 fun D hD ↦ ?_, fun h ↦ isGeneric_orderIsoIic_iff.2 (h.subset ?_)⟩
  · obtain ⟨q, hq, hqD⟩ := h.exists_mem (Set.Iic.isCoinitial_preimage_val_iff.2 hD)
    exact ⟨q, mem_orderIsoIic.1 hq, hqD⟩
  · rintro _ ⟨D, hD, rfl⟩
    exact Set.Iic.isCoinitial_iff.1 hD

end Order.PFilter
