/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import TauCeti.Combinatorics.CommunicationComplexity.PartitionNumber
public import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# The rank bound for communication complexity

Each monochromatic rectangle contributes a matrix of rank at most one to exactly one of the
two outputs. Adding over a partition bounds the sum of the ranks of the communication matrices
of a function and its negation over any field. Together with
`TauCeti.CommunicationComplexity.partitionNumber_le_two_pow_commComplexity`, this gives the
log-rank lower bound on the number of bits exchanged.

## References

* Troy Lee and Adi Shraibman, *Lower Bounds in Communication Complexity*, Foundations and Trends
  in Theoretical Computer Science 3(4), 2009, Theorem 2.3, p. 16.
-/

public section

namespace TauCeti.CommunicationComplexity

open Finset Matrix

variable {X Y : Type*}

/-- The communication matrix of `f`, with a one at each input where `f` is true. -/
def commMatrix (K : Type*) [Zero K] [One K] (f : X → Y → Bool) : Matrix X Y K :=
  Matrix.of fun x y => if f x y then 1 else 0

@[simp]
theorem commMatrix_apply {K : Type*} [Zero K] [One K] (f : X → Y → Bool) (x : X) (y : Y) :
    commMatrix K f x y = if f x y then 1 else 0 := by
  rfl

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- Each part on which `f` is true contributes one outer product to its communication matrix. -/
private theorem rank_commMatrix_le_card_filter {K : Type*} [CommSemiring K] [StrongRankCondition K]
    (P : Finpartition (univ : Finset (X × Y))) (A : Finset (X × Y) → Finset X)
    (B : Finset (X × Y) → Finset Y) (hAB : ∀ R ∈ P.parts, R = A R ×ˢ B R)
    (c : Finset (X × Y) → Prop) [DecidablePred c] {f : X → Y → Bool}
    (hc : ∀ R ∈ P.parts, ∀ q ∈ R, f q.1 q.2 = true ↔ c R) :
    (commMatrix K f).rank ≤ #{R ∈ P.parts | c R} := by
  let u (R : Finset (X × Y)) (x : X) : K := if x ∈ A R then 1 else 0
  let v (R : Finset (X × Y)) (y : Y) : K := if y ∈ B R then 1 else 0
  have h : commMatrix K f = ∑ R ∈ P.parts with c R, vecMulVec (u R) (v R) := by
    ext x y
    have entry (R) (hR : R ∈ P.parts) :
        vecMulVec (u R) (v R) x y = if (x, y) ∈ R then 1 else 0 := by
      have hxy : (x, y) ∈ R ↔ x ∈ A R ∧ y ∈ B R := by
        conv => lhs; rw [hAB R hR]
        exact mem_product
      simp only [vecMulVec, Matrix.of_apply, u, v, hxy, ite_mul, one_mul, zero_mul, ite_and]
    obtain ⟨R, hR, hxy⟩ := P.exists_mem (mem_univ (x, y))
    rw [sum_filter, Matrix.sum_apply, sum_eq_single_of_mem R hR]
    · have hcxy : f x y = true ↔ c R := hc R hR _ hxy
      by_cases h : c R <;> simp [h, hcxy, entry R hR, hxy]
    · intro S hS hne
      have hn : (x, y) ∉ S := fun hS' => hne (P.eq_of_mem_parts hS hR hS' hxy)
      split <;> simp [entry S hS, hn]
  rw [h, ← cRank_toNat_eq_rank]
  simpa using Cardinal.toNat_le_toNat
    (cRank_sum_vecMulVec_le (P.parts.filter c) u v) (by simp)

/-- The Mehlhorn–Schmidt rank bound. The ranks of the two output matrices sum to at most
the number of parts in an optimal monochromatic rectangle partition. This holds over every
field, and more generally over commutative semirings with the strong rank condition. -/
theorem rank_add_rank_le_partitionNumber (K : Type*) [CommSemiring K] [StrongRankCondition K]
    (f : X → Y → Bool) :
    (commMatrix K f).rank + (commMatrix K fun x y => !f x y).rank ≤ partitionNumber f := by
  obtain ⟨P, hcard, hP⟩ := exists_finpartition_card_eq_partitionNumber f
  have h : ∀ R ∈ P.parts, ∃ (A : Finset X) (B : Finset Y) (b : Bool),
      R = A ×ˢ B ∧ ∀ q ∈ R, f q.1 q.2 = b := by
    intro R hR
    obtain ⟨⟨A, B, hAB⟩, b, hb⟩ := isMonoRectangle_iff.mp (hP R hR)
    exact ⟨A, B, b, hAB, hb⟩
  choose! A B b hAB hb using h
  rw [← hcard, ← card_filter_add_card_filter_not (fun R => b R = true)]
  refine add_le_add (rank_commMatrix_le_card_filter P A B hAB _ ?_)
    (rank_commMatrix_le_card_filter P A B hAB _ ?_)
  · intro R hR q hq
    rw [hb R hR q hq]
  · intro R hR q hq
    simp [hb R hR q hq]

end TauCeti.CommunicationComplexity
