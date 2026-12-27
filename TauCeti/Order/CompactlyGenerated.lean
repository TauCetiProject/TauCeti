/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Countable
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Order.Bounds.OrderIso

/-!
# Compact elements and independent families

This file records preservation of compact elements by order isomorphisms, lattice consequences
of independence that involve compact elements and compact generation, and irredundant finite
families realizing a compact element. It also defines countably generated elements, the suprema
of countable sets of compact elements.

## Main declarations

* `Set.exists_maximal_sSupIndep`: every set in a compactly generated lattice contains a
  maximal independent subset.
* `iSupIndep.finite_ne_bot_of_isCompactElement`: an independent family whose supremum
  is a compact element has only finitely many nonzero members. Compactness confines the whole
  family to a finite subfamily, and independence then forces every index outside it to be `⊥`.
  This is the compactness variant of Mathlib's
  `WellFoundedGT.finite_ne_bot_of_iSupIndep`, which instead assumes the ascending
  chain condition.
* `iSupIndep.iSup₂_inf_iSup_eq_iSup₂`: a partial supremum of an independent family
  meets the total supremum of a pointwise dominated family in its corresponding partial supremum.
* `iSupIndep.iSup₂_inf_iSup₂_eq_iSup₂_and`: two partial suprema of an independent
  family meet in the supremum over the intersection of their index predicates.
* `OrderIso.isCompactElement` and `OrderIso.isCompactElement_iff`: an order isomorphism of
  preorders preserves and reflects compactness of elements.
* `OrderIso.isCompactlyGenerated` and `OrderIso.isCompactlyGenerated_iff`: an order isomorphism
  of preorders transfers compact generation in both directions.
* `IsCompactElement.exists_fin_iSup_eq_of_sSup_eq`: a compact element that is the supremum of a set
  is the supremum of an irredundant finite family of its members.
* `TauCeti.IsCountablyGeneratedElement`: the supremum of a countable set of compact elements. In
  the lattice of submodules of a module, these are the countably generated submodules.
* `TauCeti.IsCountablyGeneratedElement.exists_countable_le_iSup`: a countably generated element
  below the supremum of a family lies below the supremum of a countable subfamily.
-/

public section

/-- An order isomorphism of preorders sends compact elements to compact elements. -/
theorem OrderIso.isCompactElement {α β : Type*} [Preorder α] [Preorder β]
    (f : α ≃o β) {a : α} (ha : IsCompactElement a) : IsCompactElement (f a) := by
  intro s u hs hdir hlub hle
  obtain ⟨x, ⟨y, hy, rfl⟩, hay⟩ := ha (f.symm '' s) (f.symm u) (hs.image _)
    (hdir.mono_comp fun _ _ h ↦ f.symm.monotone h)
    (f.symm.isLUB_image'.mpr hlub) (f.le_symm_apply.mpr hle)
  exact ⟨y, hy, f.le_symm_apply.mp hay⟩

/-- An order isomorphism of preorders preserves and reflects compactness of elements. -/
@[simp]
theorem OrderIso.isCompactElement_iff {α β : Type*} [Preorder α] [Preorder β]
    (f : α ≃o β) {a : α} : IsCompactElement (f a) ↔ IsCompactElement a :=
  ⟨fun h ↦ by simpa using f.symm.isCompactElement h, f.isCompactElement⟩

/-- An order isomorphism of preorders transfers compact generation. -/
theorem OrderIso.isCompactlyGenerated {α β : Type*} [Preorder α] [Preorder β] (f : α ≃o β)
    [IsCompactlyGenerated α] : IsCompactlyGenerated β where
  exists_isLUB b := by
    obtain ⟨s, hs, hlub⟩ := IsCompactlyGenerated.exists_isLUB (f.symm b)
    refine ⟨f '' s, ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact f.isCompactElement (hs a ha)
    · simpa only [f.apply_symm_apply] using f.isLUB_image'.2 hlub

/-- Order-isomorphic preorders are compactly generated together. -/
theorem OrderIso.isCompactlyGenerated_iff {α β : Type*} [Preorder α] [Preorder β] (f : α ≃o β) :
    IsCompactlyGenerated α ↔ IsCompactlyGenerated β :=
  ⟨fun _ ↦ f.isCompactlyGenerated, fun _ ↦ f.symm.isCompactlyGenerated⟩

/-- Every set in a compactly generated lattice has a maximal independent subset. -/
theorem Set.exists_maximal_sSupIndep {L : Type*} [CompleteLattice L] [IsCompactlyGenerated L]
    (s : Set L) :
    ∃ t : Set L, Maximal (fun t ↦ t ⊆ s ∧ sSupIndep t) t := by
  refine zorn_subset {t : Set L | t ⊆ s ∧ sSupIndep t} fun c hc hchain ↦ ?_
  exact ⟨⋃₀ c, ⟨Set.sUnion_subset fun _ ht ↦ (hc ht).1,
    iSupIndep_sUnion_of_directed hchain.directedOn fun _ ht ↦ (hc ht).2⟩,
    fun _ ↦ Set.subset_sUnion_of_mem⟩

/-- An independent family whose supremum is a compact element has only finitely many nonzero
members. -/
theorem iSupIndep.finite_ne_bot_of_isCompactElement {α ι : Type*} [CompleteLattice α]
    {a : ι → α} (ha : iSupIndep a)
    (hc : IsCompactElement (⨆ i, a i)) : {i | a i ≠ ⊥}.Finite := by
  obtain ⟨s, hs⟩ := hc.exists_finset_of_le_iSup a le_rfl
  refine s.finite_toSet.subset fun i hi ↦ ?_
  by_contra his
  exact hi ((ha.disjoint_biSup his).eq_bot_of_le ((le_iSup a i).trans hs))

/-- **A subfamily of an independent family truncates a dominated supremum.** If `B i ≤ A i` for
every `i` and the `A i` are independent, then the total supremum of the `B` meets the partial
supremum of the `A` over the indices satisfying `P` in exactly the partial supremum of the `B` over
those indices. -/
theorem iSupIndep.iSup₂_inf_iSup_eq_iSup₂ {α ι : Type*} [CompleteLattice α]
    [IsModularLattice α] [IsCompactlyGenerated α] {A B : ι → α}
    (hA : iSupIndep A) (hB : ∀ i, B i ≤ A i) (P : ι → Prop) :
    (⨆ (i) (_ : P i), A i) ⊓ ⨆ i, B i = ⨆ (i) (_ : P i), B i := by
  have hle : (⨆ (i) (_ : P i), B i) ≤ ⨆ (i) (_ : P i), A i := iSup₂_mono fun i _ ↦ hB i
  have hdisj : Disjoint (⨆ (i) (_ : P i), A i) (⨆ (i) (_ : ¬ P i), B i) := by
    have h₀ : Disjoint (⨆ (i) (_ : P i), A i) (⨆ (i) (_ : ¬ P i), A i) := by
      simpa only [Set.mem_ofPred_eq] using
        hA.disjoint_biSup_biSup (s := {i | P i}) (t := {i | ¬ P i})
          (Set.disjoint_left.2 fun i hi hi' ↦ hi' hi)
    exact h₀.mono_right (iSup₂_mono fun i _ ↦ hB i)
  rw [iSup_split B P, inf_comm, sup_inf_assoc_of_le _ hle, inf_comm, hdisj.eq_bot, sup_bot_eq]

/-- Two partial suprema of an independent family meet in the partial supremum selected by both
index predicates. -/
theorem iSupIndep.iSup₂_inf_iSup₂_eq_iSup₂_and {α ι : Type*} [CompleteLattice α]
    [IsModularLattice α] [IsCompactlyGenerated α] {A : ι → α}
    (hA : iSupIndep A) (P Q : ι → Prop) :
    (⨆ (i) (_ : P i), A i) ⊓ (⨆ (i) (_ : Q i), A i) =
      ⨆ (i) (_ : P i ∧ Q i), A i := by
  simpa only [iSup_and] using
    hA.iSup₂_inf_iSup_eq_iSup₂ (B := fun i ↦ ⨆ _ : Q i, A i) (fun _ ↦ iSup_le fun _ ↦ le_rfl) P

/-- **An irredundant finite family realizing a compact element.** If a compact element `a` is the
supremum of a set `s`, then `a` is the supremum of finitely many members of `s` none of which can
be omitted. -/
theorem IsCompactElement.exists_fin_iSup_eq_of_sSup_eq {α : Type*} [CompleteLattice α] {a : α}
    (ha : IsCompactElement a) {s : Set α} (hs : sSup s = a) :
    ∃ (n : ℕ) (u : Fin n → α), (∀ i, u i ∈ s) ∧ ⨆ i, u i = a ∧
      ∀ i, ⨆ (j) (_ : j ≠ i), u j ≠ a := by
  classical
  have hex : ∃ n, ∃ u : Fin n → α, (∀ i, u i ∈ s) ∧ ⨆ i, u i = a := by
    obtain ⟨t, ht⟩ := ha.exists_finset_of_le_iSup (fun x : s ↦ x.val)
      (by rw [← sSup_eq_iSup', hs])
    refine ⟨t.card, fun i ↦ (t.equivFin.symm i).val.val, fun i ↦ (t.equivFin.symm i).val.property,
      le_antisymm (iSup_le fun i ↦ (le_sSup (t.equivFin.symm i).val.property).trans hs.le)
        (ht.trans (iSup₂_le fun x hx ↦ ?_))⟩
    exact le_iSup_of_le (t.equivFin ⟨x, hx⟩) (by simp)
  obtain ⟨hu, hsup⟩ := (Nat.find_spec hex).choose_spec
  refine ⟨Nat.find hex, _, hu, hsup, fun i hi ↦ ?_⟩
  -- Dropping the `i`-th member would give a smaller family with the same supremum.
  let e := Fintype.equivFin {j // j ≠ i}
  refine Nat.find_min hex (show Fintype.card {j // j ≠ i} < Nat.find hex from ?_)
    ⟨fun k ↦ (Nat.find_spec hex).choose (e.symm k).val, fun k ↦ hu _, ?_⟩
  · rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    exact Nat.sub_one_lt_of_lt i.pos
  · refine Eq.trans ?_ hi
    rw [iSup_subtype']
    exact e.symm.iSup_comp (g := fun j : {j // j ≠ i} ↦ (Nat.find_spec hex).choose j.val)

namespace TauCeti

variable {α : Type*} [CompleteLattice α]

/-- An element of a complete lattice is *countably generated* if it is the supremum of a countable
set of compact elements. In a lattice of submodules, these are the countably generated
submodules. -/
def IsCountablyGeneratedElement (a : α) : Prop :=
  ∃ s : Set α, s.Countable ∧ (∀ c ∈ s, IsCompactElement c) ∧ sSup s = a

theorem isCountablyGeneratedElement_iff (a : α) :
    IsCountablyGeneratedElement a ↔
      ∃ s : Set α, s.Countable ∧ (∀ c ∈ s, IsCompactElement c) ∧ sSup s = a :=
  Iff.rfl

/-- A compact element is countably generated. -/
theorem _root_.IsCompactElement.isCountablyGeneratedElement {a : α} (ha : IsCompactElement a) :
    IsCountablyGeneratedElement a :=
  ⟨{a}, Set.countable_singleton a, by simpa using ha, sSup_singleton⟩

/-- The bottom element is countably generated. -/
@[simp]
theorem isCountablyGeneratedElement_bot : IsCountablyGeneratedElement (⊥ : α) :=
  IsCompactElement.bot.isCountablyGeneratedElement

/-- The supremum of a countable family of countably generated elements is countably generated. -/
theorem isCountablyGeneratedElement_iSup {ι : Sort*} [Countable ι] {f : ι → α}
    (hf : ∀ i, IsCountablyGeneratedElement (f i)) : IsCountablyGeneratedElement (⨆ i, f i) := by
  choose s hs hc hsup using hf
  refine ⟨⋃ i, s i, Set.countable_iUnion hs, ?_, by simp only [sSup_iUnion, hsup]⟩
  simp only [Set.mem_iUnion]
  rintro c ⟨i, hci⟩
  exact hc i c hci

/-- The supremum of countably many countably generated elements is countably generated. -/
theorem isCountablyGeneratedElement_biSup {ι : Type*} {J : Set ι} (hJ : J.Countable) {f : ι → α}
    (hf : ∀ i ∈ J, IsCountablyGeneratedElement (f i)) :
    IsCountablyGeneratedElement (⨆ i ∈ J, f i) := by
  have := hJ.to_subtype
  simpa only [iSup_subtype''] using
    isCountablyGeneratedElement_iSup (f := fun i : J ↦ f i) fun i ↦ hf i i.property

/-- The supremum of two countably generated elements is countably generated. -/
@[simp, grind .]
theorem IsCountablyGeneratedElement.sup {a b : α} (ha : IsCountablyGeneratedElement a)
    (hb : IsCountablyGeneratedElement b) : IsCountablyGeneratedElement (a ⊔ b) := by
  rw [sup_eq_iSup]
  exact isCountablyGeneratedElement_iSup (Bool.forall_bool.2 ⟨hb, ha⟩)

/-- A countably generated element below the supremum of a family lies below the supremum of a
countable subfamily. -/
theorem IsCountablyGeneratedElement.exists_countable_le_iSup {a : α}
    (ha : IsCountablyGeneratedElement a) {ι : Type*} {f : ι → α} (hle : a ≤ ⨆ i, f i) :
    ∃ J : Set ι, J.Countable ∧ a ≤ ⨆ i ∈ J, f i := by
  obtain ⟨s, hs, hc, rfl⟩ := ha
  have := hs.to_subtype
  choose F hF using fun c : s ↦
    (hc c c.property).exists_finset_of_le_iSup f ((le_sSup c.property).trans hle)
  refine ⟨⋃ c, (F c : Set ι), Set.countable_iUnion fun c ↦ (F c).countable_toSet,
    sSup_le fun c hcs ↦ (hF ⟨c, hcs⟩).trans (iSup₂_le fun i hi ↦ le_biSup f ?_)⟩
  exact Set.mem_iUnion.2 ⟨⟨c, hcs⟩, hi⟩

/-- An order isomorphism of complete lattices sends countably generated elements to countably
generated elements. -/
theorem _root_.OrderIso.isCountablyGeneratedElement {β : Type*} [CompleteLattice β] (e : α ≃o β)
    {a : α} (ha : IsCountablyGeneratedElement a) : IsCountablyGeneratedElement (e a) := by
  obtain ⟨s, hs, hc, rfl⟩ := ha
  refine ⟨e '' s, hs.image e, ?_, by rw [e.map_sSup, sSup_image]⟩
  rintro _ ⟨c, hcs, rfl⟩
  exact e.isCompactElement (hc c hcs)

/-- An order isomorphism of complete lattices preserves and reflects countable generation. -/
@[simp]
theorem _root_.OrderIso.isCountablyGeneratedElement_iff {β : Type*} [CompleteLattice β]
    (e : α ≃o β) {a : α} : IsCountablyGeneratedElement (e a) ↔ IsCountablyGeneratedElement a :=
  ⟨fun h ↦ by simpa using e.symm.isCountablyGeneratedElement h, e.isCountablyGeneratedElement⟩

/-- An element of `Set.Iic a` that is countably generated in the ambient lattice is countably
generated in `Set.Iic a`. -/
theorem _root_.Set.Iic.isCountablyGeneratedElement {a : α} {b : Set.Iic a}
    (hb : IsCountablyGeneratedElement (b : α)) : IsCountablyGeneratedElement b := by
  obtain ⟨s, hs, hc, hsup⟩ := hb
  have hle (c : α) (hcs : c ∈ s) : c ≤ a := (le_sSup hcs).trans (hsup.le.trans b.property)
  refine ⟨Subtype.val ⁻¹' s, hs.preimage Subtype.val_injective,
    fun c hcs ↦ Set.Iic.isCompactElement (hc c hcs), Subtype.ext ?_⟩
  rw [Set.Iic.coe_sSup, Set.image_preimage_eq_of_subset fun c hcs ↦ ⟨⟨c, hle c hcs⟩, rfl⟩, hsup]

/-- In a compactly generated lattice, an element of `Set.Iic a` is compact in `Set.Iic a` exactly
when it is compact in the ambient lattice. -/
theorem _root_.Set.Iic.isCompactElement_iff [IsCompactlyGenerated α] {a : α} {b : Set.Iic a} :
    IsCompactElement b ↔ IsCompactElement (b : α) := by
  refine ⟨fun hb ↦ ?_, Set.Iic.isCompactElement⟩
  rw [isCompactElement_iff_le_of_directed_sSup_le] at hb ⊢
  intro s hne hdir hs
  -- Cut the directed set `s` down to `Set.Iic a`: its supremum there is `a ⊓ sSup s ≥ b`.
  let g : α → Set.Iic a := fun x ↦ ⟨a ⊓ x, inf_le_left⟩
  have hT : DirectedOn (· ≤ ·) (g '' s) :=
    directedOn_image.2 (hdir.mono' fun _ _ _ _ h ↦ inf_le_inf_left a h)
  have hbT : b ≤ sSup (g '' s) := by
    rw [← Subtype.coe_le_coe, Set.Iic.coe_sSup, ← Set.image_comp, sSup_image]
    exact (le_inf b.property hs).trans_eq hdir.inf_sSup_eq
  obtain ⟨_, ⟨x, hxs, rfl⟩, hbx⟩ := hb _ (hne.image g) hT hbT
  exact ⟨x, hxs, (Subtype.coe_le_coe.2 hbx).trans inf_le_right⟩

/-- In a compactly generated lattice, an element of `Set.Iic a` is countably generated in
`Set.Iic a` exactly when it is countably generated in the ambient lattice. -/
theorem _root_.Set.Iic.isCountablyGeneratedElement_iff [IsCompactlyGenerated α] {a : α}
    {b : Set.Iic a} : IsCountablyGeneratedElement b ↔ IsCountablyGeneratedElement (b : α) := by
  refine ⟨fun ⟨s, hs, hc, hsup⟩ ↦ ?_, Set.Iic.isCountablyGeneratedElement⟩
  refine ⟨(↑) '' s, hs.image _, ?_, by rw [← hsup, Set.Iic.coe_sSup]⟩
  rintro _ ⟨c, hcs, rfl⟩
  exact Set.Iic.isCompactElement_iff.1 (hc c hcs)

end TauCeti
