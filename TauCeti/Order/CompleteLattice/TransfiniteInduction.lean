/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Order.WellFounded

/-!
# Transfinite induction on a supremum of a well-ordered family

Let `a` be an element of a complete lattice `α` and `y : ι → α` a family indexed by an ordered type
`ι`. For a lower set `s ⊆ ι`, the supremum of `a` and the `y j` with `j ∈ s` is the supremum of
`a` and the partial suprema `a ⊔ ⨆ k ≤ j, y k` with `j ∈ s` (`IsLowerSet.sup_biSup_eq_sSup`),
which form a chain when `ι` is linearly ordered (`TauCeti.isChain_insert_image_sup_biSup_le`).

When `ι` is well ordered, this gives a transfinite induction principle
(`TauCeti.sup_iSup_induction`): a property that holds for `a`, passes to suprema of nonempty chains,
and passes from `a ⊔ ⨆ j < i, y j` to `a ⊔ ⨆ j ≤ i, y j`, holds for `a ⊔ ⨆ i, y i`. In a lattice of
subobjects, this is transfinite induction on a well-ordered family of generators.
-/

public section

open Set

variable {α ι : Type*} [CompleteLattice α]

/-- For a lower set `s`, the supremum of `a` and the `y j` with `j ∈ s` is the supremum of `a` and
the partial suprema `a ⊔ ⨆ k ≤ j, y k` with `j ∈ s`. -/
theorem IsLowerSet.sup_biSup_eq_sSup [Preorder ι] {s : Set ι} (hs : IsLowerSet s) (a : α)
    (y : ι → α) :
    a ⊔ ⨆ j ∈ s, y j = sSup (insert a ((fun j ↦ a ⊔ ⨆ k ≤ j, y k) '' s)) := by
  rw [sSup_insert, sSup_image]
  refine le_antisymm (sup_le_sup_left (iSup₂_mono fun j _ ↦ ?_) a)
    (sup_le le_sup_left (iSup₂_le fun j hj ↦ sup_le_sup_left (biSup_mono fun k hk ↦ hs hk hj) a))
  exact le_sup_of_le_right (le_iSup₂_of_le j le_rfl le_rfl)

namespace TauCeti

/-- The element `a` together with the partial suprema `a ⊔ ⨆ k ≤ j, y k` for `j ∈ s` form a
chain. -/
theorem isChain_insert_image_sup_biSup_le [LinearOrder ι] (a : α) (y : ι → α) (s : Set ι) :
    IsChain (· ≤ ·) (insert a ((fun j ↦ a ⊔ ⨆ k ≤ j, y k) '' s)) :=
  (Monotone.isChain_image (fun _ _ hij ↦ sup_le_sup_left (biSup_mono fun _ hk ↦ hk.trans hij) a)
    (isChain_of_trichotomous s)).insert fun _ ⟨_, _, hb⟩ _ ↦ .inl (hb ▸ le_sup_left)

/-- **Transfinite induction on a supremum of a well-ordered family.** Let `P` be a property of
elements of a complete lattice that holds for `a`, holds for the supremum of every nonempty chain
of elements with property `P`, and passes from `a ⊔ ⨆ j < i, y j` to `a ⊔ ⨆ j ≤ i, y j` for every
`i`. Then `P` holds for `a ⊔ ⨆ i, y i`. -/
theorem sup_iSup_induction [LinearOrder ι] [WellFoundedLT ι] (a : α) (y : ι → α) {P : α → Prop}
    (ha : P a)
    (hchain : ∀ c : Set α, c.Nonempty → IsChain (· ≤ ·) c → (∀ b ∈ c, P b) → P (sSup c))
    (hstep : ∀ i, P (a ⊔ ⨆ j < i, y j) → P (a ⊔ ⨆ j ≤ i, y j)) :
    P (a ⊔ ⨆ i, y i) := by
  have key {s : Set ι} (hs : IsLowerSet s) (hP : ∀ j ∈ s, P (a ⊔ ⨆ k ≤ j, y k)) :
      P (a ⊔ ⨆ j ∈ s, y j) := by
    rw [hs.sup_biSup_eq_sSup]
    exact hchain _ (insert_nonempty _ _) (isChain_insert_image_sup_biSup_le a y s)
      (forall_mem_insert.2 ⟨ha, forall_mem_image.2 hP⟩)
  have hle (i : ι) : P (a ⊔ ⨆ j ≤ i, y j) := by
    induction i using WellFoundedLT.induction with
    | _ i ih => exact hstep i (key (.Iio i) ih)
  simpa using key isLowerSet_univ fun j _ ↦ hle j

end TauCeti
