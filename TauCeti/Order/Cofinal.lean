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

* `isCoinitial_empty_iff`, `IsCoinitial.mono`, `IsCoinitial.nonempty`: duals of the basic
  `IsCofinal` lemmas.
* `IsCoinitialFor.inter_of_isLowerSet_left`, `IsCoinitial.inter_of_isLowerSet_left`,
  `IsCoinitial.biInter_of_finite`: intersections of coinitial lower sets remain coinitial.
* `IsCoinitial.toCofinal`: packages a coinitial set in `P` as an `Order.Cofinal Pᵒᵈ`.
-/

public section

open Set

/-- The empty set is coinitial if and only if the ambient type is empty. -/
theorem isCoinitial_empty_iff {P : Type*} [LE P] : IsCoinitial (∅ : Set P) ↔ IsEmpty P :=
  isCofinal_empty_iff (α := Pᵒᵈ)

namespace IsCoinitial

section LE

variable {P : Type*} [LE P] {s t : Set P}

/-- A superset of a coinitial set is coinitial. -/
theorem mono (hs : IsCoinitial s) (hst : s ⊆ t) : IsCoinitial t :=
  IsCofinal.mono (α := Pᵒᵈ) hst hs

/-- A coinitial set in a nonempty type is nonempty. -/
theorem nonempty [Nonempty P] (hs : IsCoinitial s) : s.Nonempty :=
  IsCofinal.nonempty (α := Pᵒᵈ) hs

end LE

end IsCoinitial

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

/-- Local coinitiality below `p` is preserved under intersecting a locally coinitial lower set with
another locally coinitial set. -/
theorem inter_of_isLowerSet_left_Iic {p : P} {s t : Set P} (hs : IsCoinitialFor (Set.Iic p) s)
    (hsL : IsLowerSet s) (ht : IsCoinitialFor (Set.Iic p) t) :
    IsCoinitialFor (Set.Iic p) (s ∩ t) :=
  inter_of_isLowerSet_left (IsLowerSet.Iic p) hs hsL ht

end IsCoinitialFor

namespace IsCoinitial

section Preorder

variable {P : Type*} [Preorder P]

/-- Every coinitial set is coinitial below any element. -/
theorem isCoinitialFor_Iic {s : Set P} (hs : IsCoinitial s) (p : P) :
    IsCoinitialFor (Set.Iic p) s :=
  fun q _ ↦ hs q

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
    IsCoinitial (s ∩ t) := fun p ↦
  IsCoinitialFor.inter_of_isLowerSet_left isLowerSet_univ (fun q _ ↦ hs q) hsL
    (fun q _ ↦ ht q) (mem_univ p)

/-- The intersection of a coinitial set and a coinitial lower set is coinitial. -/
theorem inter_of_isLowerSet_right (hs : IsCoinitial s) (ht : IsCoinitial t) (htL : IsLowerSet t) :
    IsCoinitial (s ∩ t) :=
  inter_comm t s ▸ ht.inter_of_isLowerSet_left htL hs

/-- A finite bounded indexed intersection of coinitial lower sets is coinitial. -/
theorem biInter_of_finite {ι : Type*} {u : Set ι} (hu : u.Finite) {D : ι → Set P}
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
theorem sInter_of_finite {𝒟 : Set (Set P)} (h𝒟 : 𝒟.Finite)
    (hd : ∀ D ∈ 𝒟, IsCoinitial D) (hl : ∀ D ∈ 𝒟, IsLowerSet D) :
    IsCoinitial (⋂₀ 𝒟) := by
  rw [sInter_eq_biInter]
  exact biInter_of_finite h𝒟 hd hl

end Preorder

end IsCoinitial
