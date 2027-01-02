/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Order.Interval.Finset.Defs
public import TauCeti.Order.Interval.Set.OrderIso
import Mathlib.Order.LatticeIntervals
import TauCeti.Order.Chain.Maximal
import TauCeti.Order.Hom.Set
import TauCeti.Order.Interval.Set.OrdConnected

/-!
# Flags through a given element

A flag `F` of an order that contains `a` is determined by its part below `a` and its part above `a`,
which are flags of `Set.Iic a` and of `Set.Ici a`, and every pair of such flags occurs. For an
element `u` of a closed interval `[a, b]` this says that the flags of `[a, b]` through `u` are the
pairs of a flag of `[a, u]` and a flag of `[u, b]`.

## Main definitions

* `Flag.ofIsChain`: a chain that contains every element comparable to all its elements, as a flag.
* `Flag.restrict F s h`: the trace of a flag `F` on a set `s`, as a flag of `s`.
* `Flag.memEquiv a : {F : Flag α // a ∈ F} ≃ Flag (Iic a) × Flag (Ici a)`.
* `Flag.memIccEquiv u : {F : Flag (Icc a b) // u ∈ F} ≃ Flag (Icc a u) × Flag (Icc u b)`.

## Main results

* `Flag.natCard_subtype_mem_Icc`: the number of flags of `[a, b]` through `u` is the product of the
  numbers of flags of `[a, u]` and of `[u, b]`.
* `Flag.existsUnique_mem_Icc_covBy`: every flag of `[a, b]` for `a < b` in a locally finite partial
  order contains a unique element covering `a`.
* `WCovBy.natCard_flag_Icc`: if `a ⩿ b`, then `[a, b]` has exactly one flag.
* `OrderIso.natCard_flag_Icc`: an order isomorphism preserves the number of flags of an interval.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.18.
* The restriction and concatenation of flags, and the count of flags of `[a, b]` for `a ⩿ b`, are
  adapted from `AxiomMath/EnumerativeCombinatorics` (Colin Defant, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`:
  `isMaxChain_preimage_of_le_or_le`, `eq_image_union_image_of_mem`, `preimage_inclusion_left_union`,
  `preimage_inclusion_right_union` and `numMaxChains_eq_one_of_isChain_univ` in
  `EnumerativeCombinatorics/Poset/MaximalChain.lean`, and `isMaxChain_image_inclusion_union` and
  `natCard_isMaxChain_mem_eq_mul` in
  `EnumerativeCombinatorics/IncidenceAlgebra/BinomialPoset.lean`.
-/

public section

open Set

namespace Flag

section LE

variable {α : Type*} [LE α]

/-- A chain that contains every element comparable to all its elements, as a flag. Conversely, in a
preorder every flag contains these elements, by `Flag.mem_iff_forall_le_or_ge`. -/
def ofIsChain (s : Set α) (hs : IsChain (· ≤ ·) s)
    (h : ∀ a, (∀ b ∈ s, a ≤ b ∨ b ≤ a) → a ∈ s) : Flag α :=
  ofIsMaxChain s ⟨hs, fun _ hD hsub ↦ hsub.antisymm fun a ha ↦ by_contra fun has ↦
    has (h a fun _ hb ↦ hD ha (hsub hb) (ne_of_mem_of_not_mem hb has).symm)⟩

@[simp, norm_cast]
theorem coe_ofIsChain (s : Set α) (hs h) : (ofIsChain s hs h : Set α) = s :=
  (rfl)

@[simp]
theorem mem_ofIsChain {s : Set α} {hs h} {a : α} : a ∈ ofIsChain s hs h ↔ a ∈ s :=
  Iff.rfl

/-- The trace of a flag `F` on a set `s` is a flag of `s`, if every element of `s` is comparable to
every element of `F` outside `s`. -/
def restrict (F : Flag α) (s : Set α) (h : ∀ x ∈ s, ∀ b ∈ F, b ∉ s → x ≤ b ∨ b ≤ x) : Flag s :=
  ofIsChain (Subtype.val ⁻¹' F) ((isChain_preimage_subtypeVal s F).2
    (F.chain_le.mono inter_subset_right)) fun x hx ↦ by
    -- `F` is maximal and `F ∪ {x}` is a chain.
    refine F.maxChain.maximal_isChain.mem_of_prop_insert (F.chain_le.insert fun b hb _ ↦ ?_)
    by_cases hbs : b ∈ s
    · exact hx ⟨b, hbs⟩ hb
    · exact h x x.property b hb hbs

@[simp, norm_cast]
theorem coe_restrict (F : Flag α) (s : Set α) (h) :
    (F.restrict s h : Set s) = Subtype.val ⁻¹' (F : Set α) :=
  (rfl)

@[simp]
theorem mem_restrict {F : Flag α} {s : Set α} {h} {x : s} : x ∈ F.restrict s h ↔ (x : α) ∈ F :=
  Iff.rfl

end LE

section Preorder

variable {α : Type*} [Preorder α]

@[simp]
theorem mem_map {β : Type*} [Preorder β] {e : α ≃o β} {F : Flag α} {x : β} :
    x ∈ map e F ↔ e.symm x ∈ F := by
  rw [← SetLike.mem_coe, coe_map, OrderIso.image_eq_preimage_symm, mem_preimage, SetLike.mem_coe]

/-- The union of a flag of `Set.Iic a` and a flag of `Set.Ici a`, as a flag. -/
private def glue {a : α} (F : Flag (Iic a)) (G : Flag (Ici a)) : Flag α := by
  refine ofIsChain (Subtype.val '' (F : Set (Iic a)) ∪ Subtype.val '' (G : Set (Ici a)))
    (isChain_union.2 ⟨(Subtype.val_monotone _).isChain_image F.chain_le,
      (Subtype.val_monotone _).isChain_image G.chain_le, ?_⟩) fun x h ↦ ?_
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ -
    exact .inl (x.property.trans y.property)
  · rcases h a (.inl ⟨⊤, F.top_mem, rfl⟩) with hx | hx
    · exact .inl ⟨⟨x, hx⟩, mem_iff_forall_le_or_ge.2 fun b hb ↦ h b (.inl ⟨b, hb, rfl⟩), rfl⟩
    · exact .inr ⟨⟨x, hx⟩, mem_iff_forall_le_or_ge.2 fun b hb ↦ h b (.inr ⟨b, hb, rfl⟩), rfl⟩

private theorem mem_glue {a : α} {F : Flag (Iic a)} {G : Flag (Ici a)} {x : α} :
    x ∈ glue F G ↔ (∃ h, ⟨x, h⟩ ∈ F) ∨ ∃ h, ⟨x, h⟩ ∈ G := by
  simp [glue]

/-- The flags through `a` correspond to the pairs of a flag of `Set.Iic a` and a flag of
`Set.Ici a`: a flag goes to its parts below and above `a`, and a pair goes to its union. -/
def memEquiv (a : α) : {F : Flag α // a ∈ F} ≃ Flag (Iic a) × Flag (Ici a) where
  toFun F :=
    (F.val.restrict (Iic a) fun _ hx _ hb hba ↦
      .inl (hx.trans ((F.val.le_or_le hb F.property).resolve_left hba)),
    F.val.restrict (Ici a) fun _ hx _ hb hab ↦
      .inr (((F.val.le_or_le hb F.property).resolve_right hab).trans hx))
  invFun p := ⟨glue p.1 p.2, mem_glue.2 (.inl ⟨le_rfl, p.1.top_mem⟩)⟩
  left_inv F := by
    refine Subtype.ext (SetLike.ext fun x ↦ ?_)
    simp only [mem_glue, mem_restrict, mem_Iic, mem_Ici, exists_prop, ← or_and_right,
      and_iff_right_iff_imp]
    exact fun hx ↦ F.val.le_or_le hx F.property
  right_inv p := by
    -- Each restriction of the union contains the given flag, which is maximal.
    refine Prod.ext (ext (p.1.maxChain.2 (chain_le _) fun x hx ↦ ?_).symm)
      (ext (p.2.maxChain.2 (chain_le _) fun x hx ↦ ?_).symm)
    · rw [SetLike.mem_coe, mem_restrict, mem_glue]
      exact .inl ⟨x.property, hx⟩
    · rw [SetLike.mem_coe, mem_restrict, mem_glue]
      exact .inr ⟨x.property, hx⟩

@[simp]
theorem mem_memEquiv_fst {a : α} {F : {F : Flag α // a ∈ F}} {x : Iic a} :
    x ∈ (memEquiv a F).1 ↔ (x : α) ∈ F.val :=
  Iff.rfl

@[simp]
theorem mem_memEquiv_snd {a : α} {F : {F : Flag α // a ∈ F}} {x : Ici a} :
    x ∈ (memEquiv a F).2 ↔ (x : α) ∈ F.val :=
  Iff.rfl

@[simp]
theorem mem_memEquiv_symm {a : α} {p : Flag (Iic a) × Flag (Ici a)} {x : α} :
    x ∈ ((memEquiv a).symm p).val ↔ (∃ h, ⟨x, h⟩ ∈ p.1) ∨ ∃ h, ⟨x, h⟩ ∈ p.2 :=
  mem_glue

/-- The flags of `[a, b]` through `u` correspond to the pairs of a flag of `[a, u]` and a flag of
`[u, b]`. -/
def memIccEquiv {a b : α} (u : Icc a b) :
    {F : Flag (Icc a b) // u ∈ F} ≃ Flag (Icc a (u : α)) × Flag (Icc (u : α) b) :=
  (memEquiv u).trans ((map (Icc.iicOrderIso u)).prodCongr (map (Icc.iciOrderIso u)))

@[simp]
theorem mem_memIccEquiv_fst {a b : α} {u : Icc a b} {F : {F : Flag (Icc a b) // u ∈ F}}
    {x : Icc a (u : α)} :
    x ∈ (memIccEquiv u F).1 ↔ inclusion (Icc_subset_Icc_right u.property.2) x ∈ F.val := by
  simp [memIccEquiv]

@[simp]
theorem mem_memIccEquiv_snd {a b : α} {u : Icc a b} {F : {F : Flag (Icc a b) // u ∈ F}}
    {x : Icc (u : α) b} :
    x ∈ (memIccEquiv u F).2 ↔ inclusion (Icc_subset_Icc_left u.property.1) x ∈ F.val := by
  simp [memIccEquiv]

@[simp]
theorem mem_memIccEquiv_symm {a b : α} {u : Icc a b}
    {p : Flag (Icc a (u : α)) × Flag (Icc (u : α) b)} {x : Icc a b} :
    x ∈ ((memIccEquiv u).symm p).val ↔
      (∃ h : (x : α) ≤ u, ⟨x, x.property.1, h⟩ ∈ p.1) ∨
        ∃ h : (u : α) ≤ x, ⟨x, h, x.property.2⟩ ∈ p.2 := by
  simp [memIccEquiv]

/-- The number of flags of `[a, b]` through `u` is the product of the numbers of flags of `[a, u]`
and of `[u, b]`. -/
theorem natCard_subtype_mem_Icc {a b : α} (u : Icc a b) :
    Nat.card {F : Flag (Icc a b) // u ∈ F} =
      Nat.card (Flag (Icc a (u : α))) * Nat.card (Flag (Icc (u : α) b)) := by
  rw [Nat.card_congr (memIccEquiv u), Nat.card_prod]

end Preorder

section LocallyFinite

variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]

/-- In a locally finite partial order, every flag of `[a, b]` for `a < b` contains a unique element
covering `a`. -/
theorem existsUnique_mem_Icc_covBy {a b : α} (F : Flag (Icc a b)) (hab : a < b) :
    ∃! x : Icc a b, x ∈ F ∧ a ⋖ (x : α) := by
  have haF : (⟨a, le_rfl, hab.le⟩ : Icc a b) ∈ F :=
    F.mem_iff_forall_le_or_ge.2 fun y _ => Or.inl y.property.1
  obtain hmax | ⟨x, hxF, hax⟩ :=
    IsMaxChain.isMax_or_exists_covBy F.maxChain (Set.toFinite (F : Set (Icc a b))) haF
  · have hba : (⟨b, hab.le, le_rfl⟩ : Icc a b) ≤ ⟨a, le_rfl, hab.le⟩ :=
      hmax (show (⟨a, le_rfl, hab.le⟩ : Icc a b) ≤ ⟨b, hab.le, le_rfl⟩ from hab.le)
    exact ((not_le_of_gt hab) hba).elim
  · have hcov : a ⋖ (x : α) := by
      simpa using (OrdConnected.coe_covBy_coe (s := Set.Icc a b)).2 hax
    refine ⟨x, ⟨hxF, hcov⟩, fun y hy => ?_⟩
    have hval : a ⋖ (y : α) := hy.2
    rcases F.le_or_le hy.1 hxF with hxy | hyx
    · rcases hcov.eq_or_eq hval.le (show (y : α) ≤ (x : α) from hxy) with hya | hyx'
      · exact (hval.lt.ne' hya).elim
      · exact Subtype.ext hyx'
    · rcases hval.eq_or_eq hcov.le (show (x : α) ≤ (y : α) from hyx) with hxa | hxy'
      · exact (hcov.lt.ne' hxa).elim
      · exact Subtype.ext hxy'.symm

end LocallyFinite

end Flag

/-- If `a ⩿ b`, then the interval `[a, b]` has exactly one flag. -/
theorem WCovBy.natCard_flag_Icc {α : Type*} [Preorder α] {a b : α} (h : a ⩿ b) :
    Nat.card (Flag (Icc a b)) = 1 := by
  -- Any two elements of `[a, b]` are comparable, so every flag contains all of them.
  have key (F : Flag (Icc a b)) (x : Icc a b) : x ∈ F := by
    refine F.mem_iff_forall_le_or_ge.2 fun y _ ↦ ?_
    by_cases hxa : (x : α) ≤ a
    · exact .inl (Subtype.coe_le_coe.1 (hxa.trans y.property.1))
    · refine .inr (Subtype.coe_le_coe.1 (y.property.2.trans ?_))
      by_contra hbx
      exact h.2 (x.property.1.lt_of_not_ge hxa) (x.property.2.lt_of_not_ge hbx)
  have : Subsingleton (Flag (Icc a b)) := ⟨fun F G ↦ SetLike.ext fun x ↦ by simp [key]⟩
  exact Nat.card_unique

/-- An order isomorphism preserves the number of flags of a closed interval. -/
@[simp]
theorem OrderIso.natCard_flag_Icc {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q)
    (a b : P) :
    Nat.card (Flag (Set.Icc (e a) (e b))) = Nat.card (Flag (Set.Icc a b)) := by
  let eI : Set.Icc a b ≃o Set.Icc (e a) (e b) :=
    e.subtypeEquiv fun x => by simp only [Set.mem_Icc, e.le_iff_le]
  rw [← Nat.card_congr (Flag.map eI)]
