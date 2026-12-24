/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Cover
public import Mathlib.Order.Preorder.Chain
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Order.Interval.Set.OrderIso
import Mathlib.Order.Zorn

/-!
# Flags through a given element

A flag `F` of an order that contains `a` is determined by its part below `a` and its part above `a`,
which are flags of `Set.Iic a` and of `Set.Ici a`, and every pair of such flags occurs. For an
element `u` of a closed interval `[a, b]` this says that the flags of `[a, b]` through `u` are the
pairs of a flag of `[a, u]` and a flag of `[u, b]`.

## Main definitions

* `Flag.ofIsChain`: a chain that contains every element comparable to all its elements, as a flag.
* `Flag.memEquiv a : {F : Flag α // a ∈ F} ≃ Flag (Iic a) × Flag (Ici a)`.
* `Flag.memIccEquiv u : {F : Flag (Icc a b) // u ∈ F} ≃ Flag (Icc a u) × Flag (Icc u b)`.

## Main results

* `Flag.natCard_subtype_mem_Icc`: the number of flags of `[a, b]` through `u` is the product of the
  numbers of flags of `[a, u]` and of `[u, b]`.
* `WCovBy.natCard_flag_Icc`: if `a ⩿ b`, then `[a, b]` has exactly one flag.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.18.
* The restriction and concatenation of flags are adapted from `AxiomMath/EnumerativeCombinatorics`
  (Colin Defant, Apache-2.0), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`:
  `isMaxChain_preimage_of_le_or_le`, `eq_image_union_image_of_mem`, `preimage_inclusion_left_union`,
  `preimage_inclusion_right_union` and `numMaxChains_eq_one_of_isChain_univ` in
  `EnumerativeCombinatorics/Poset/MaximalChain.lean`, and `isMaxChain_image_inclusion_union` and
  `natCard_isMaxChain_mem_eq_mul` in
  `EnumerativeCombinatorics/IncidenceAlgebra/BinomialPoset.lean`.
-/

public section

open Set

namespace Flag

section Preorder

variable {α : Type*} [Preorder α]

@[simp]
theorem mem_map {β : Type*} [Preorder β] {e : α ≃o β} {F : Flag α} {x : β} :
    x ∈ map e F ↔ e.symm x ∈ F := by
  rw [← SetLike.mem_coe, coe_map, OrderIso.image_eq_preimage_symm, mem_preimage, SetLike.mem_coe]

/-- A chain that contains every element comparable to all its elements, as a flag. Conversely every
flag contains these elements, by `Flag.mem_iff_forall_le_or_ge`. -/
def ofIsChain (s : Set α) (hs : IsChain (· ≤ ·) s)
    (h : ∀ a, (∀ b ∈ s, a ≤ b ∨ b ≤ a) → a ∈ s) : Flag α :=
  ofIsMaxChain s
    ⟨hs, fun _ hD hsub ↦ hsub.antisymm fun a ha ↦ h a fun _ hb ↦ hD.total ha (hsub hb)⟩

@[simp, norm_cast]
theorem coe_ofIsChain (s : Set α) (hs h) : (ofIsChain s hs h : Set α) = s :=
  (rfl)

@[simp]
theorem mem_ofIsChain {s : Set α} {hs h} {a : α} : a ∈ ofIsChain s hs h ↔ a ∈ s :=
  Iff.rfl

/-- The trace of a flag `F` on a set `s` is a flag of `s`, if every element of `s` is comparable to
every element of `F` outside `s`. -/
private def restrict (F : Flag α) (s : Set α)
    (h : ∀ x ∈ s, ∀ b ∈ F, b ∉ s → x ≤ b ∨ b ≤ x) : Flag s :=
  ofIsChain (Subtype.val ⁻¹' F) (fun _ hx _ hy _ ↦ F.le_or_le hx hy) fun x hx ↦ by
    refine mem_iff_forall_le_or_ge.2 fun b hb ↦ ?_
    by_cases hbs : b ∈ s
    · exact hx ⟨b, hbs⟩ hb
    · exact h x x.property b hb hbs

private theorem mem_restrict {F : Flag α} {s : Set α}
    {h : ∀ x ∈ s, ∀ b ∈ F, b ∉ s → x ≤ b ∨ b ≤ x} {x : s} : x ∈ F.restrict s h ↔ (x : α) ∈ F :=
  Iff.rfl

/-- The union of a flag of `Set.Iic a` and a flag of `Set.Ici a`, as a flag. -/
private def glue {a : α} (F : Flag (Iic a)) (G : Flag (Ici a)) : Flag α := by
  refine ofIsChain {x | (∃ h, ⟨x, h⟩ ∈ F) ∨ ∃ h, ⟨x, h⟩ ∈ G} ?_ fun x h ↦ ?_
  · rintro x (⟨hx, hxF⟩ | ⟨hx, hxG⟩) y (⟨hy, hyF⟩ | ⟨hy, hyG⟩) -
    · exact F.le_or_le hxF hyF
    · exact .inl (hx.trans hy)
    · exact .inr (hy.trans hx)
    · exact G.le_or_le hxG hyG
  · have ha : (⟨a, le_rfl⟩ : Iic a) ∈ F := mem_iff_forall_le_or_ge.2 fun b _ ↦ .inr b.property
    rcases h a (.inl ⟨le_rfl, ha⟩) with hx | hx
    · exact .inl ⟨hx, mem_iff_forall_le_or_ge.2 fun b hb ↦ h b (.inl ⟨b.property, hb⟩)⟩
    · exact .inr ⟨hx, mem_iff_forall_le_or_ge.2 fun b hb ↦ h b (.inr ⟨b.property, hb⟩)⟩

private theorem mem_glue {a : α} {F : Flag (Iic a)} {G : Flag (Ici a)} {x : α} :
    x ∈ glue F G ↔ (∃ h, ⟨x, h⟩ ∈ F) ∨ ∃ h, ⟨x, h⟩ ∈ G :=
  Iff.rfl

/-- The flags through `a` correspond to the pairs of a flag of `Set.Iic a` and a flag of
`Set.Ici a`: a flag goes to its parts below and above `a`, and a pair goes to its union. -/
def memEquiv (a : α) : {F : Flag α // a ∈ F} ≃ Flag (Iic a) × Flag (Ici a) where
  toFun F :=
    (F.val.restrict (Iic a) fun _ hx _ hb hba ↦
      .inl (hx.trans ((F.val.le_or_le hb F.property).resolve_left hba)),
    F.val.restrict (Ici a) fun _ hx _ hb hab ↦
      .inr (((F.val.le_or_le hb F.property).resolve_right hab).trans hx))
  invFun p := ⟨glue p.1 p.2, .inl ⟨le_rfl, mem_iff_forall_le_or_ge.2 fun b _ ↦ .inr b.property⟩⟩
  left_inv F := by
    refine Subtype.ext (SetLike.ext fun x ↦ ?_)
    simp only [mem_glue, mem_restrict, mem_Iic, mem_Ici, exists_prop, ← or_and_right,
      and_iff_right_iff_imp]
    exact fun hx ↦ F.val.le_or_le hx F.property
  right_inv p := by
    refine Prod.ext (SetLike.ext fun x ↦ ?_) (SetLike.ext fun x ↦ ?_) <;>
      simp only [mem_glue, mem_restrict, Subtype.coe_eta]
    · refine ⟨?_, fun hx ↦ .inl ⟨x.property, hx⟩⟩
      rintro (⟨-, hx⟩ | ⟨hax, -⟩)
      · exact hx
      · exact mem_iff_forall_le_or_ge.2 fun b _ ↦ .inr (b.property.trans hax)
    · refine ⟨?_, fun hx ↦ .inr ⟨x.property, hx⟩⟩
      rintro (⟨hxa, -⟩ | ⟨-, hx⟩)
      · exact mem_iff_forall_le_or_ge.2 fun b _ ↦ .inl (hxa.trans b.property)
      · exact hx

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
  Iff.rfl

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
