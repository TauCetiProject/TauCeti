/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Aleph
public import TauCeti.ModelTheory.SetTheory.ElementarySubstructure

/-!
# Example: a countable elementary substructure of `H_ℵ₂`

Every countable elementary substructure `X` of `H_ℵ₂` contains the uncountable ordinal `ℵ₁.ord` as
a member, yet does not include `ℵ₁.ord` as a subset because `ℵ₁.ord` is uncountable. By downward
Löwenheim–Skolem, such a countable elementary substructure exists.
-/

public section

universe u

namespace TauCeti

open FirstOrder Language Cardinal Ordinal
open scoped ZFSet

/-- Every countable elementary substructure of `H_ℵ₂` has `ℵ₁.ord` as a member, and not as a
subset. -/
theorem mem_and_not_subset_of_countable_elementarySubstructure_hereditarilyLT_alephTwo
    (X : Language.set.ElementarySubstructure (H_ (ℵ_ 2 : Cardinal.{u})))
    (hX : (X : Set (H_ (ℵ_ 2 : Cardinal.{u}))).Countable) :
    (ℵ₁ : Cardinal.{u}).ord.toZFSet ∈ Subtype.val '' (X : Set (H_ (ℵ_ 2 : Cardinal.{u}))) ∧
      ¬ (((ℵ₁ : Cardinal.{u}).ord.toZFSet : Set ZFSet.{u}) ⊆
        Subtype.val '' (X : Set (H_ (ℵ_ 2 : Cardinal.{u})))) := by
  have h12 : (ℵ₁ : Cardinal.{u}) < ℵ_ 2 := aleph_lt_aleph.2 one_lt_two
  refine ⟨ZFSet.toZFSet_ord_alephOne_mem_elementarySubstructure h12 X, fun hsub ↦ ?_⟩
  have hcard : #((ℵ₁ : Cardinal.{u}).ord.toZFSet : Set ZFSet.{u}) ≤ ℵ₀ :=
    (mk_le_mk_of_subset hsub).trans (mk_image_le.trans (mk_le_aleph0_iff.2 hX))
  rw [SetLike.coe_sort_coe, ZFSet.cardinalMk_coe_sort, Ordinal.card_toZFSet, card_ord] at hcard
  simp at hcard

/-- There exists a countable elementary substructure of `H_ℵ₂` having `ℵ₁.ord` as a member and not
as a subset. -/
theorem exists_countable_elementarySubstructure_hereditarilyLT_alephTwo :
    ∃ X : Language.set.ElementarySubstructure (H_ (ℵ_ 2 : Cardinal.{u})),
      (X : Set (H_ (ℵ_ 2 : Cardinal.{u}))).Countable ∧
      (ℵ₁ : Cardinal.{u}).ord.toZFSet ∈ Subtype.val '' (X : Set (H_ (ℵ_ 2 : Cardinal.{u}))) ∧
      ¬ (((ℵ₁ : Cardinal.{u}).ord.toZFSet : Set ZFSet.{u}) ⊆
        Subtype.val '' (X : Set (H_ (ℵ_ 2 : Cardinal.{u})))) := by
  obtain ⟨X, -, hcard⟩ :=
    ZFSet.exists_elementarySubstructure_hereditarilyLT_card_le (ℵ_ 2 : Cardinal.{u}) ∅
  have hX : (X : Set (H_ (ℵ_ 2 : Cardinal.{u}))).Countable := by
    rw [← le_aleph0_iff_set_countable]
    simpa using hcard
  exact ⟨X, hX,
    mem_and_not_subset_of_countable_elementarySubstructure_hereditarilyLT_alephTwo X hX⟩

end TauCeti
