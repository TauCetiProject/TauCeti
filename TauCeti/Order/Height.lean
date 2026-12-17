/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Height
import Mathlib.Order.SuccPred.ENat
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Order.Preorder.Finite

/-!
# Bounds on the height of a relation

Finite chains suffice to test a finite bound. For a partial order, an
integer rank that increases strictly on the set gives such a bound.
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

/-- An integer rank from `1` to `k` bounds the size of every flag if
strict inclusion strictly increases rank. -/
theorem chainHeight_le_of_rank {A : Type*} [PartialOrder A] {P : Set A}
    (r : A → ℕ) (h : StrictMonoOn r P) (hb : ∀ i ∈ P, r i ∈ Icc 1 k) :
    P.chainHeight (· ≤ ·) ≤ k := by
  apply chainHeight_le_natCast_iff.mpr
  intro C hs hc
  rw [← Finset.card_range k]
  refine Finset.card_le_card_of_injOn (fun i ↦ r i - 1) ?_ ?_
  · intro i hi
    have ⟨_, _⟩ := hb i (hs hi)
    exact Finset.mem_range.mpr (by omega : r i - 1 < k)
  intro i hi j hj he
  have hri := (hb i (hs hi)).1
  have hrj := (hb j (hs hj)).1
  dsimp only at he
  by_contra hne
  rcases hc.total hi hj with hle | hle
  · have := h (hs hi) (hs hj) (lt_of_le_of_ne hle hne)
    omega
  · have := h (hs hj) (hs hi) (lt_of_le_of_ne hle (Ne.symm hne))
    omega

end Set
