/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Order.WithBot
import TauCeti.Order.Chain.Maximal

/-!
# Maximal chains after adjoining a least or a greatest element

The maximal chains of `WithBot α` are the maximal chains of `α` with `⊥` added, and those of
`WithTop α` are the maximal chains of `α` with `⊤` added. So all maximal chains of `α` have `n + 1`
elements if and only if all maximal chains of `WithBot α`, or of `WithTop α`, have `n + 2`.

## Main results

* `WithBot.isMaxChain_iff`, `WithTop.isMaxChain_iff`: the maximal chains.
* `WithBot.forall_isMaxChain_ncard_eq_iff`, `WithTop.forall_isMaxChain_ncard_eq_iff`: their common
  size.
-/

public section

open Set TauCeti

variable {α : Type*} [Preorder α]

namespace WithBot

/-- A subset of `WithBot α` is a maximal chain if and only if it contains `⊥` and its elements in
`α` form a maximal chain. -/
theorem isMaxChain_iff {D : Set (WithBot α)} :
    IsMaxChain (· ≤ ·) D ↔ ⊥ ∈ D ∧ IsMaxChain (· ≤ ·) ((↑) ⁻¹' D : Set α) := by
  refine ⟨fun hD => ⟨hD.bot_mem, isMaxChain_le_iff_forall.mpr ⟨?_, fun x hx => ?_⟩⟩,
    fun ⟨hbot, hC⟩ => isMaxChain_le_iff_forall.mpr ⟨?_, fun x hx => ?_⟩⟩
  · exact fun x hx y hy hxy => by
      simpa using hD.isChain hx hy (WithBot.coe_injective.ne hxy)
  · refine (isMaxChain_le_iff_forall.mp hD).2 x fun y hy => ?_
    cases y with
    | bot => simp
    | coe y => simpa using hx y hy
  · intro x hx y hy hxy
    cases x with
    | bot => simp
    | coe x =>
      cases y with
      | bot => simp
      | coe y => simpa using hC.isChain hx hy fun h => hxy (congrArg _ h)
  · cases x with
    | bot => exact hbot
    | coe x => exact (isMaxChain_le_iff_forall.mp hC).2 x fun y hy => by simpa using hx y hy

omit [Preorder α] in
private theorem ncard_eq {D : Set (WithBot α)} (hD : ⊥ ∈ D)
    (hfin : ((↑) ⁻¹' D : Set α).Finite) : D.ncard = ((↑) ⁻¹' D : Set α).ncard + 1 := by
  have h : D = insert ⊥ ((↑) '' ((↑) ⁻¹' D : Set α)) := by
    ext x
    cases x <;> simp [hD]
  conv_lhs => rw [h]
  rw [ncard_insert_of_notMem (by simp) (hfin.image _),
    ncard_image_of_injective _ WithBot.coe_injective]

/-- All maximal chains of `WithBot α` have `n + 2` elements if and only if all maximal chains of `α`
have `n + 1` elements. -/
theorem forall_isMaxChain_ncard_eq_iff {n : ℕ} :
    (∀ D : Set (WithBot α), IsMaxChain (· ≤ ·) D → D.ncard = n + 2) ↔
      ∀ C : Set α, IsMaxChain (· ≤ ·) C → C.ncard = n + 1 := by
  refine ⟨fun h C hC => ?_, fun h D hD => ?_⟩
  · have hpre : ((↑) ⁻¹' insert ⊥ ((↑) '' C : Set (WithBot α)) : Set α) = C := by
      ext
      simp
    have hcard := h (insert ⊥ ((↑) '' C)) (isMaxChain_iff.mpr ⟨mem_insert _ _, hpre.symm ▸ hC⟩)
    have hfin := (finite_of_ncard_ne_zero (hcard.trans_ne (by omega))).preimage
      WithBot.coe_injective.injOn
    rw [ncard_eq (mem_insert _ _) hfin, hpre] at hcard
    omega
  · obtain ⟨hbot, hC⟩ := isMaxChain_iff.mp hD
    have hcard := h _ hC
    rw [ncard_eq hbot (finite_of_ncard_ne_zero (hcard.trans_ne (by omega))), hcard]

end WithBot

namespace WithTop

/-- A subset of `WithTop α` is a maximal chain if and only if it contains `⊤` and its elements in
`α` form a maximal chain. -/
theorem isMaxChain_iff {D : Set (WithTop α)} :
    IsMaxChain (· ≤ ·) D ↔ ⊤ ∈ D ∧ IsMaxChain (· ≤ ·) ((↑) ⁻¹' D : Set α) := by
  refine ⟨fun hD => ⟨hD.top_mem, isMaxChain_le_iff_forall.mpr ⟨?_, fun x hx => ?_⟩⟩,
    fun ⟨htop, hC⟩ => isMaxChain_le_iff_forall.mpr ⟨?_, fun x hx => ?_⟩⟩
  · exact fun x hx y hy hxy => by
      simpa using hD.isChain hx hy (WithTop.coe_injective.ne hxy)
  · refine (isMaxChain_le_iff_forall.mp hD).2 x fun y hy => ?_
    cases y with
    | top => simp
    | coe y => simpa using hx y hy
  · intro x hx y hy hxy
    cases x with
    | top => simp
    | coe x =>
      cases y with
      | top => simp
      | coe y => simpa using hC.isChain hx hy fun h => hxy (congrArg _ h)
  · cases x with
    | top => exact htop
    | coe x => exact (isMaxChain_le_iff_forall.mp hC).2 x fun y hy => by simpa using hx y hy

omit [Preorder α] in
private theorem ncard_eq {D : Set (WithTop α)} (hD : ⊤ ∈ D)
    (hfin : ((↑) ⁻¹' D : Set α).Finite) : D.ncard = ((↑) ⁻¹' D : Set α).ncard + 1 := by
  have h : D = insert ⊤ ((↑) '' ((↑) ⁻¹' D : Set α)) := by
    ext x
    cases x <;> simp [hD]
  conv_lhs => rw [h]
  rw [ncard_insert_of_notMem (by simp) (hfin.image _),
    ncard_image_of_injective _ WithTop.coe_injective]

/-- All maximal chains of `WithTop α` have `n + 2` elements if and only if all maximal chains of `α`
have `n + 1` elements. -/
theorem forall_isMaxChain_ncard_eq_iff {n : ℕ} :
    (∀ D : Set (WithTop α), IsMaxChain (· ≤ ·) D → D.ncard = n + 2) ↔
      ∀ C : Set α, IsMaxChain (· ≤ ·) C → C.ncard = n + 1 := by
  refine ⟨fun h C hC => ?_, fun h D hD => ?_⟩
  · have hpre : ((↑) ⁻¹' insert ⊤ ((↑) '' C : Set (WithTop α)) : Set α) = C := by
      ext
      simp
    have hcard := h (insert ⊤ ((↑) '' C)) (isMaxChain_iff.mpr ⟨mem_insert _ _, hpre.symm ▸ hC⟩)
    have hfin := (finite_of_ncard_ne_zero (hcard.trans_ne (by omega))).preimage
      WithTop.coe_injective.injOn
    rw [ncard_eq (mem_insert _ _) hfin, hpre] at hcard
    omega
  · obtain ⟨htop, hC⟩ := isMaxChain_iff.mp hD
    have hcard := h _ hC
    rw [ncard_eq htop (finite_of_ncard_ne_zero (hcard.trans_ne (by omega))), hcard]

end WithTop
