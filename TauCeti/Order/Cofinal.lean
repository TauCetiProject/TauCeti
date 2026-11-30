/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Ideal

import Mathlib.Data.Set.Finite.Basic

/-!
# Coinitial sets and cofinal adapters

This file provides basic order-theoretic lemmas for Mathlib's `IsCoinitial` and `IsCoinitialFor`
predicates, together with `IsCoinitial.toCofinal` packaging a coinitial subset of `P` as an
`Order.Cofinal Pᵒᵈ`.

## Main results

* `TauCeti.isCoinitial_empty_iff`, `IsCoinitial.mono`, `IsCoinitial.nonempty`: duals of the basic
  `IsCofinal` lemmas.
* `TauCeti.isCoinitial_iff_isCoinitialFor_image_val`,
  `IsLowerSet.isCoinitial_preimage_val_iff_isCoinitialFor`: coinitiality on subtypes and lower sets.
* `IsCoinitialFor.inter_of_isLowerSet_left`, `IsCoinitial.inter_of_isLowerSet_left`,
  `Set.Finite.isCoinitial_biInter`, `Set.Finite.isCoinitial_sInter`: intersections of coinitial
  lower sets remain coinitial.
* `IsCoinitial.toCofinal`: packages a coinitial set in `P` as an `Order.Cofinal Pᵒᵈ`.
-/

public section

open Set

namespace TauCeti

/-- The empty set is coinitial if and only if the ambient type is empty. -/
theorem isCoinitial_empty_iff {P : Type*} [LE P] : IsCoinitial (∅ : Set P) ↔ IsEmpty P :=
  isCofinal_empty_iff (α := Pᵒᵈ)

end TauCeti

namespace IsCoinitial

section LE

variable {P : Type*} [LE P] {s t : Set P}

/-- A superset of a coinitial set is coinitial. -/
theorem mono (hs : IsCoinitial s) (hst : s ⊆ t) : IsCoinitial t :=
  IsCofinal.mono (α := Pᵒᵈ) hst hs

/-- A coinitial set in a nonempty type is nonempty. -/
theorem nonempty [Nonempty P] (hs : IsCoinitial s) : s.Nonempty :=
  IsCofinal.nonempty (α := Pᵒᵈ) hs

/-- A coinitial set is coinitial for every subset. -/
theorem isCoinitialFor {s : Set P} (hs : IsCoinitial s) (u : Set P) :
    IsCoinitialFor u s :=
  fun _ _ ↦ hs _

end LE

end IsCoinitial

namespace TauCeti

/-- Local coinitiality on `Set.univ` is equivalent to global coinitiality. -/
theorem isCoinitialFor_univ_iff {P : Type*} [LE P] {s : Set P} :
    IsCoinitialFor Set.univ s ↔ IsCoinitial s :=
  ⟨fun h p ↦ h (mem_univ p), fun h ↦ h.isCoinitialFor Set.univ⟩

/-- Coinitiality in a subtype `u : Set P` corresponds to coinitiality of the image for `u`. -/
theorem isCoinitial_iff_isCoinitialFor_image_val {P : Type*} [LE P] {u : Set P} {D : Set u} :
    IsCoinitial D ↔ IsCoinitialFor u (Subtype.val '' D) := by
  refine ⟨fun h q hq ↦ ?_, fun h q ↦ ?_⟩
  · obtain ⟨r, hrD, hrq⟩ := h ⟨q, hq⟩
    exact ⟨r.val, mem_image_of_mem _ hrD, Subtype.coe_le_coe.2 hrq⟩
  · obtain ⟨_, ⟨r, hrD, rfl⟩, hrq⟩ := h q.property
    exact ⟨r, hrD, Subtype.coe_le_coe.1 hrq⟩

end TauCeti

namespace IsLowerSet

/-- Local coinitiality of `D : Set P` on a lower set `u` is equivalent to coinitiality of its
preimage in `u`. -/
theorem isCoinitial_preimage_val_iff_isCoinitialFor {P : Type*} [LE P] {u : Set P}
    (hu : IsLowerSet u) {D : Set P} :
    IsCoinitial ((Subtype.val : u → P) ⁻¹' D) ↔ IsCoinitialFor u D := by
  rw [TauCeti.isCoinitial_iff_isCoinitialFor_image_val, Subtype.image_preimage_val]
  exact ⟨fun h q hq ↦ let ⟨r, ⟨_, hrD⟩, hrq⟩ := h hq; ⟨r, hrD, hrq⟩,
    fun h q hq ↦ let ⟨r, hrD, hrq⟩ := h hq; ⟨r, ⟨hu hrq hq, hrD⟩, hrq⟩⟩

end IsLowerSet

namespace IsCoinitialFor

variable {P : Type*} [Preorder P]

/-- The intersection of a locally coinitial lower set with another locally coinitial set on a
lower set `u` is locally coinitial on `u`. -/
theorem inter_of_isLowerSet_left {u s t : Set P} (hu : IsLowerSet u) (hs : IsCoinitialFor u s)
    (hsL : IsLowerSet s) (ht : IsCoinitialFor u t) : IsCoinitialFor u (s ∩ t) := by
  intro q hqu
  obtain ⟨r, hrs, hrq⟩ := hs hqu
  obtain ⟨w, hwt, hwr⟩ := ht (hu hrq hqu)
  exact ⟨w, ⟨hsL hwr hrs, hwt⟩, hwr.trans hrq⟩

end IsCoinitialFor

namespace IsCoinitial

section Preorder

variable {P : Type*} [Preorder P]

/-- Package a coinitial subset of `P` as an `Order.Cofinal Pᵒᵈ`. -/
def toCofinal {s : Set P} (hs : IsCoinitial s) : Order.Cofinal Pᵒᵈ where
  carrier := OrderDual.ofDual ⁻¹' s
  isCofinal x := by
    obtain ⟨q, hq, hqx⟩ := hs (OrderDual.ofDual x)
    exact ⟨OrderDual.toDual q, hq, hqx⟩

@[simp]
theorem mem_toCofinal_iff {s : Set P} (hs : IsCoinitial s) (x : Pᵒᵈ) :
    x ∈ hs.toCofinal ↔ OrderDual.ofDual x ∈ s :=
  Iff.rfl

variable {s t : Set P}

/-- The intersection of a coinitial lower set and a coinitial set is coinitial. -/
theorem inter_of_isLowerSet_left (hs : IsCoinitial s) (hsL : IsLowerSet s) (ht : IsCoinitial t) :
    IsCoinitial (s ∩ t) :=
  TauCeti.isCoinitialFor_univ_iff.1 <|
    IsCoinitialFor.inter_of_isLowerSet_left isLowerSet_univ (hs.isCoinitialFor univ) hsL
      (ht.isCoinitialFor univ)

/-- The intersection of a coinitial set and a coinitial lower set is coinitial. -/
theorem inter_of_isLowerSet_right (hs : IsCoinitial s) (ht : IsCoinitial t) (htL : IsLowerSet t) :
    IsCoinitial (s ∩ t) :=
  inter_comm t s ▸ ht.inter_of_isLowerSet_left htL hs

end Preorder

end IsCoinitial

namespace Set.Finite

variable {P : Type*} [Preorder P]

/-- A finite bounded indexed intersection of coinitial lower sets is coinitial. -/
theorem isCoinitial_biInter {ι : Type*} {u : Set ι} (hu : u.Finite) {D : ι → Set P}
    (hd : ∀ i ∈ u, IsCoinitial (D i)) (hl : ∀ i ∈ u, IsLowerSet (D i)) :
    IsCoinitial (⋂ i ∈ u, D i) := by
  induction u, hu using Set.Finite.induction_on with
  | empty =>
    simp only [mem_empty_iff_false, iInter_of_empty, iInter_univ]
    exact fun p ↦ ⟨p, mem_univ p, le_rfl⟩
  | @insert a s _ _ ih =>
    simp only [mem_insert_iff, forall_eq_or_imp] at hd hl
    simp only [biInter_insert]
    exact (hd.1).inter_of_isLowerSet_left hl.1 (ih hd.2 hl.2)

/-- A finite intersection of a family of coinitial lower sets is coinitial. -/
theorem isCoinitial_sInter {𝒟 : Set (Set P)} (h𝒟 : 𝒟.Finite)
    (hd : ∀ D ∈ 𝒟, IsCoinitial D) (hl : ∀ D ∈ 𝒟, IsLowerSet D) :
    IsCoinitial (⋂₀ 𝒟) := by
  rw [sInter_eq_biInter]
  exact h𝒟.isCoinitial_biInter hd hl

end Set.Finite
