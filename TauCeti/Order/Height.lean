/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Height
import Mathlib.Order.SuccPred.ENat
public import Mathlib.Data.Finset.Card

/-!
# Bounds on the height of a relation

Finite chains suffice to test a finite bound. For a partial order, a strictly
increasing map into a finite set bounds the height by the size of that set.
-/

public section

namespace Set

variable {k : ℕ}

/-- To bound the height of an arbitrary relation by a natural number,
it suffices to check finite chains. -/
theorem chainHeight_le_natCast_iff {α : Type*} {s : Set α} {r : α → α → Prop} :
    s.chainHeight r ≤ k ↔
      ∀ C : Finset α, (C : Set α) ⊆ s → IsChain r (C : Set α) → C.card ≤ k := by
  constructor
  · intro h C hs hc
    simpa using (encard_le_chainHeight_of_isChain s C hs hc).trans h
  intro h
  by_contra! hlt
  have hle : ((k + 1 : ℕ) : ℕ∞) ≤ s.chainHeight r := by
    rw [Nat.cast_succ, ENat.add_one_le_iff (ENat.natCast_lt_top k).ne]
    exact hlt
  obtain ⟨t, hs, ht, hc⟩ := exists_isChain_of_le_chainHeight (k + 1) hle
  have hf : t.Finite := encard_ne_top_iff.mp (ht.trans_ne (ENat.natCast_lt_top _).ne)
  obtain ⟨C, rfl⟩ := hf.exists_finset_coe
  rw [encard_coe_eq_coe_finsetCard, Nat.cast_inj] at ht
  have hb := h C hs hc
  omega

/-- A strictly increasing map to a finite set bounds the size of every chain. -/
theorem chainHeight_le_card_of_strictMonoOn {A β : Type*} [PartialOrder A] [Preorder β] {P : Set A}
    (r : A → β) (h : StrictMonoOn r P) {s : Finset β} (hs : MapsTo r P s) :
    P.chainHeight (· ≤ ·) ≤ s.card := by
  apply chainHeight_le_natCast_iff.mpr
  intro C hC hc
  refine Finset.card_le_card_of_injOn r (fun _ hi ↦ hs (hC hi)) ?_
  intro i hi j hj he
  by_contra hne
  rcases hc.total hi hj with hle | hle
  · exact (h (hC hi) (hC hj) (lt_of_le_of_ne hle hne)).ne he
  · exact (h (hC hj) (hC hi) (lt_of_le_of_ne hle (Ne.symm hne))).ne he.symm

end Set
