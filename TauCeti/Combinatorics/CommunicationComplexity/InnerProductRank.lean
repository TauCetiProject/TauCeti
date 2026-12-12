/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import TauCeti.Combinatorics.CommunicationComplexity.InnerProduct
public import TauCeti.Combinatorics.CommunicationComplexity.Rank

/-!
# Deterministic communication complexity of the inner product

The sign matrix of inner product has full rank over the reals. Each row is twice the
corresponding row of the communication matrix of the negation, minus its all-ones row.
Thus the latter matrix already has full rank. For nonempty strings the other output
contributes positive rank, so the rank bound forces more than `n` bits of communication.

## References

* Troy Lee and Adi Shraibman, *Lower Bounds in Communication Complexity*, Foundations and Trends
  in Theoretical Computer Science 3(4), 2009, p. 23.
-/

public section

namespace TauCeti.CommunicationComplexity

open Matrix

/-- The real communication matrix of the negated inner product has full rank. -/
theorem rank_commMatrix_not_innerProduct (n : ℕ) :
    (commMatrix ℝ fun x y => !innerProduct n x y).rank = 2 ^ n := by
  let C := commMatrix ℝ fun x y => !innerProduct n x y
  let H := Matrix.of fun x y => boolSign (innerProduct n x y)
  have hH : Function.Injective H.mulVec :=
    (rank_eq_card_iff_mulVec_injective H).mp
      (rank_of_det_ne_zero (isHadamard_innerProduct.det_ne_zero (by simp)))
  have h (u : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
      H.mulVec u x = 2 * C.mulVec u x - C.mulVec u (fun _ => false) := by
    simp only [mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hz : innerProduct n (fun _ => false) y = false := by
      simp [← Bool.not_eq_true, innerProduct_eq_true_iff]
    simp only [H, C, Matrix.of_apply, commMatrix_apply, hz]
    cases innerProduct n x y <;> simp
    ring
  suffices Function.Injective C.mulVec by
    simpa using (rank_eq_card_iff_mulVec_injective C).mpr this
  intro u v huv
  apply hH
  funext x
  rw [h, h, huv]

/-- Computing the inner product of two nonempty `n`-bit strings costs exactly `n + 1` bits
when both players learn the output. -/
theorem commComplexity_innerProduct {n : ℕ} (hn : n ≠ 0) :
    commComplexity (innerProduct n) = n + 1 := by
  refine le_antisymm (commComplexity_le_add_one_of_card_le_two_pow _ (by simp)) ?_
  have h := (rank_add_rank_le_partitionNumber ℝ (innerProduct n)).trans
    (partitionNumber_le_two_pow_commComplexity _)
  rw [rank_commMatrix_not_innerProduct] at h
  have hpos : 0 < (commMatrix ℝ (innerProduct n)).rank := by
    rw [Nat.pos_iff_ne_zero, ne_eq, Matrix.rank_eq_zero_iff]
    intro he
    let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have hi := congrArg (fun M : Matrix _ _ ℝ => M (fun j => decide (j = i)) (fun _ => true)) he
    simp [innerProduct_eq_true_iff, Finset.filter_eq'] at hi
  exact Nat.succ_le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (lt_of_lt_of_le (Nat.lt_add_of_pos_left hpos) h))

/-- Empty strings have constant inner product, requiring no communication. -/
@[simp]
theorem commComplexity_innerProduct_zero : commComplexity (innerProduct 0) = 0 := by
  have h : innerProduct 0 = fun _ _ => false := by
    funext x y
    simp [← Bool.not_eq_true, innerProduct_eq_true_iff]
  rw [h, commComplexity_const]

end TauCeti.CommunicationComplexity
