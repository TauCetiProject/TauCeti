/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Order.WithBot
import Mathlib.Order.ConditionallyCompleteLattice.WithTop
import Mathlib.Order.Hom.WithTopBot
import TauCeti.Data.Set.Card
import TauCeti.Order.Chain.Maximal

/-!
# Maximal chains after adjoining a least or a greatest element

The maximal chains of `WithBot α` are the maximal chains of `α` with `⊥` added, and those of
`WithTop α` are the maximal chains of `α` with `⊤` added. So all maximal chains of `α` have `n + 1`
elements if and only if all maximal chains of `WithBot α`, or of `WithTop α`, have `n + 2`.

## Main results

* `OrderEmbedding.isMaxChain_iff_of_range_eq_compl`: the maximal chains after adjoining any one
  element that is comparable to all others.
* `OrderEmbedding.forall_isMaxChain_ncard_eq_iff_of_range_eq_compl`: their common size.
* `WithBot.isMaxChain_iff`, `WithTop.isMaxChain_iff`: the maximal chains.
* `WithBot.forall_isMaxChain_ncard_eq_iff`, `WithTop.forall_isMaxChain_ncard_eq_iff`: their common
  size.
-/

public section

open Set TauCeti

variable {α : Type*} [Preorder α]

namespace OrderEmbedding

variable {β : Type*} [Preorder β] {t : β}

/-- Let `β` be `α` with one element `t` added that is comparable to every element. The maximal
chains of `β` are those of `α` with `t` added. -/
theorem isMaxChain_iff_of_range_eq_compl (f : α ↪o β) (hf : range f = {t}ᶜ)
    (ht : ∀ x, t ≤ x ∨ x ≤ t) {D : Set β} :
    IsMaxChain (· ≤ ·) D ↔ t ∈ D ∧ IsMaxChain (· ≤ ·) (f ⁻¹' D) := by
  have eq_or (x : β) : x = t ∨ ∃ a, f a = x :=
    or_iff_not_imp_left.mpr fun h => hf.symm.subset h
  simp only [isMaxChain_le_iff_forall]
  refine ⟨fun ⟨hD, hmax⟩ => ⟨hmax t fun y _ => ht y, fun x hx y hy _ => ?_, fun x hx => ?_⟩,
    fun ⟨htD, hC, hmax⟩ => ⟨fun x hx y hy _ => ?_, fun x hx => ?_⟩⟩
  · simpa using hD.total hx hy
  · refine hmax _ fun y hy => ?_
    obtain rfl | ⟨y, rfl⟩ := eq_or y
    · exact (ht _).symm
    · simpa using hx y hy
  · obtain rfl | ⟨x, rfl⟩ := eq_or x
    · exact ht y
    obtain rfl | ⟨y, rfl⟩ := eq_or y
    · exact (ht _).symm
    · simpa using hC.total hx hy
  · obtain rfl | ⟨x, rfl⟩ := eq_or x
    · exact htD
    · exact hmax x fun y hy => by simpa using hx _ hy

/-- Let `β` be `α` with one element `t` added that is comparable to every element. All maximal
chains of `β` have `n + 2` elements if and only if all maximal chains of `α` have `n + 1`. -/
theorem forall_isMaxChain_ncard_eq_iff_of_range_eq_compl (f : α ↪o β)
    (hf : range f = {t}ᶜ) (ht : ∀ x, t ≤ x ∨ x ≤ t) {n : ℕ} :
    (∀ D : Set β, IsMaxChain (· ≤ ·) D → D.ncard = n + 2) ↔
      ∀ C : Set α, IsMaxChain (· ≤ ·) C → C.ncard = n + 1 := by
  refine ⟨fun h C hC => ?_, fun h D hD => ?_⟩
  · have hpre : f ⁻¹' insert t (f '' C) = C := by
      have hne (x : α) : f x ≠ t := hf.subset (mem_range_self x)
      ext
      simp [hne]
    have hcard := h (insert t (f '' C))
      ((f.isMaxChain_iff_of_range_eq_compl hf ht).mpr ⟨mem_insert _ _, hpre.symm ▸ hC⟩)
    have hfin := (finite_of_ncard_ne_zero (hcard.trans_ne (by omega))).preimage f.injective.injOn
    rw [f.injective.ncard_eq_ncard_preimage_add_one hf (mem_insert _ _) hfin, hpre] at hcard
    omega
  · obtain ⟨htD, hC⟩ := (f.isMaxChain_iff_of_range_eq_compl hf ht).mp hD
    have hcard := h _ hC
    have hfin := finite_of_ncard_ne_zero (hcard.trans_ne (by omega))
    rw [f.injective.ncard_eq_ncard_preimage_add_one hf htD hfin, hcard]

end OrderEmbedding

namespace WithBot

/-- A subset of `WithBot α` is a maximal chain if and only if it contains `⊥` and its elements in
`α` form a maximal chain. -/
theorem isMaxChain_iff {D : Set (WithBot α)} :
    IsMaxChain (· ≤ ·) D ↔ ⊥ ∈ D ∧ IsMaxChain (· ≤ ·) ((↑) ⁻¹' D : Set α) :=
  coeOrderHom.isMaxChain_iff_of_range_eq_compl isCompl_range_coe.eq_compl fun _ => .inl bot_le

/-- All maximal chains of `WithBot α` have `n + 2` elements if and only if all maximal chains of `α`
have `n + 1` elements. -/
theorem forall_isMaxChain_ncard_eq_iff {n : ℕ} :
    (∀ D : Set (WithBot α), IsMaxChain (· ≤ ·) D → D.ncard = n + 2) ↔
      ∀ C : Set α, IsMaxChain (· ≤ ·) C → C.ncard = n + 1 :=
  coeOrderHom.forall_isMaxChain_ncard_eq_iff_of_range_eq_compl isCompl_range_coe.eq_compl
    fun _ => .inl bot_le

end WithBot

namespace WithTop

/-- A subset of `WithTop α` is a maximal chain if and only if it contains `⊤` and its elements in
`α` form a maximal chain. -/
theorem isMaxChain_iff {D : Set (WithTop α)} :
    IsMaxChain (· ≤ ·) D ↔ ⊤ ∈ D ∧ IsMaxChain (· ≤ ·) ((↑) ⁻¹' D : Set α) :=
  coeOrderHom.isMaxChain_iff_of_range_eq_compl isCompl_range_coe.eq_compl fun _ => .inr le_top

/-- All maximal chains of `WithTop α` have `n + 2` elements if and only if all maximal chains of `α`
have `n + 1` elements. -/
theorem forall_isMaxChain_ncard_eq_iff {n : ℕ} :
    (∀ D : Set (WithTop α), IsMaxChain (· ≤ ·) D → D.ncard = n + 2) ↔
      ∀ C : Set α, IsMaxChain (· ≤ ·) C → C.ncard = n + 1 :=
  coeOrderHom.forall_isMaxChain_ncard_eq_iff_of_range_eq_compl isCompl_range_coe.eq_compl
    fun _ => .inr le_top

end WithTop
