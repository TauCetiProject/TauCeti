/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CommunicationComplexity.InnerProduct.Basic
public import TauCeti.Combinatorics.CommunicationComplexity.Rank
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# The communication complexity of the inner product

Alice and Bob hold `n`-bit strings `x` and `y` and want to learn the inner product `⟨x, y⟩` modulo
`2`. For `n ≥ 1` this needs `n + 1` bits: Alice sends her string and Bob announces the answer, and
no protocol does better.

The lower bound is the rank bound over `ℝ`. Let `M` and `M'` be the `0`–`1` matrices of the inner
product and of its negation. Their difference `M' - M` is the Hadamard matrix of the signs
`(-1) ^ ⟨x, y⟩` and their sum is the all-ones matrix. It follows that `M'` has full rank `2 ^ n`,
while `M`, whose column at the zero string vanishes, has rank `2 ^ n - 1`. So every partition of
the inputs into monochromatic rectangles has at least `2 ^ (n + 1) - 1` parts, which is more than
`2 ^ n` for `n ≥ 1`.

## Main statements

* `TauCeti.CommunicationComplexity.rank_commMatrix_innerProduct` and
  `TauCeti.CommunicationComplexity.rank_commMatrix_not_innerProduct`: the `0`–`1` matrices of the
  inner product and of its negation have ranks `2 ^ n - 1` and `2 ^ n` over `ℝ`.
* `TauCeti.CommunicationComplexity.commComplexity_innerProduct`: `D(IP_n) = n + 1` for `n ≥ 1`.
* `TauCeti.CommunicationComplexity.commComplexity_innerProduct_zero`: `D(IP_0) = 0`.

## References

* Troy Lee and Adi Shraibman, *Lower Bounds in Communication Complexity*, Foundations and Trends
  in Theoretical Computer Science 3(4), 2009, Theorem 2.3, p. 16, and p. 23, where the lower bound
  `n` is derived from the sign matrix.
-/

public section

open Matrix

namespace TauCeti.CommunicationComplexity

/-- The `0`–`1` matrix of the negation of the inner product of `n`-bit strings has full rank
`2 ^ n` over `ℝ`. -/
theorem rank_commMatrix_not_innerProduct (n : ℕ) :
    (commMatrix ℝ fun x y => !innerProduct n x y).rank = 2 ^ n := by
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  refine hcard ▸ (rank_le_card_width _).antisymm (not_lt.1 fun hlt => ?_)
  obtain ⟨v, hv, h0⟩ := (rank_lt_card_iff_exists_mulVec_eq_zero _).1 hlt
  refine hv (Matrix.eq_zero_of_mulVec_eq_zero (isHadamard_innerProduct.det_ne_zero (by simp)) ?_)
  -- the difference of the two `0`–`1` matrices is the sign matrix `H` and their sum is the
  -- all-ones matrix, so `H *ᵥ v` is the constant vector `-∑ y, v y`
  have hH : (Matrix.of fun x y => boolSign (innerProduct n x y)) *ᵥ v = fun _ => -∑ y, v y := by
    have hsum := congrArg (· *ᵥ v) (commMatrix_add_commMatrix_not ℝ (innerProduct n))
    simp only [add_mulVec, h0, add_zero] at hsum
    rw [← commMatrix_not_sub_commMatrix, sub_mulVec, h0, hsum]
    ext
    simp [mulVec, dotProduct]
  -- the row of `H` at the zero string is constantly `1`, so `∑ y, v y = -∑ y, v y`
  have hrow : ∑ y, v y = -∑ y, v y := by
    simpa [mulVec, dotProduct] using congrFun hH fun _ => false
  rw [hH, self_eq_neg.1 hrow, neg_zero, Pi.zero_def]

/-- The `0`–`1` matrix of the inner product of `n`-bit strings has rank `2 ^ n - 1` over `ℝ`. -/
theorem rank_commMatrix_innerProduct (n : ℕ) :
    (commMatrix ℝ (innerProduct n)).rank = 2 ^ n - 1 := by
  -- the column at the zero string vanishes, so the rank is not full
  have hlt : (commMatrix ℝ (innerProduct n)).rank < Fintype.card (Fin n → Bool) :=
    (rank_lt_card_iff_exists_mulVec_eq_zero _).2
      ⟨Pi.single (fun _ => false) 1, by simp, by ext; simp⟩
  have hle := rank_commMatrix_not_le_rank_add_one ℝ (innerProduct n)
  rw [rank_commMatrix_not_innerProduct] at hle
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hlt
  omega

/-- A partition of the pairs of `n`-bit strings into monochromatic rectangles of the inner product
has at least `2 ^ (n + 1) - 1` parts. -/
theorem two_pow_succ_sub_one_le_partitionNumber_innerProduct (n : ℕ) :
    2 ^ (n + 1) - 1 ≤ partitionNumber (innerProduct n) := by
  have h := rank_add_rank_le_partitionNumber ℝ (innerProduct n)
  rw [rank_commMatrix_innerProduct, rank_commMatrix_not_innerProduct] at h
  have := Nat.two_pow_pos n
  omega

/-- For `n ≥ 1`, the communication complexity of the inner product of `n`-bit strings is
`n + 1`. -/
theorem commComplexity_innerProduct {n : ℕ} (hn : n ≠ 0) :
    commComplexity (innerProduct n) = n + 1 := by
  refine le_antisymm (commComplexity_le_add_one_of_card_le_two_pow _ (by simp)) ?_
  have h := (two_pow_succ_sub_one_le_partitionNumber_innerProduct n).trans
    (partitionNumber_le_two_pow_commComplexity _)
  have hn' : 2 ≤ 2 ^ n := Nat.le_self_pow hn 2
  exact (Nat.pow_lt_pow_iff_right Nat.one_lt_two).1 (show 2 ^ n < _ by omega)

/-- For `n = 0` there is a single string, the inner product is constantly `false`, and its
communication complexity is `0`. -/
@[simp]
theorem commComplexity_innerProduct_zero : commComplexity (innerProduct 0) = 0 := by
  have h : innerProduct 0 = fun _ _ => false := funext₂ fun x y => by
    rw [Subsingleton.elim x fun _ => false, innerProduct_false_left]
  rw [h, commComplexity_const]

end TauCeti.CommunicationComplexity
