/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CommunicationComplexity.PartitionNumber
public import TauCeti.Combinatorics.Design.Basic
public import TauCeti.Data.Bool.Sign
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# The rank bound

The communication matrix `M_f` of `f : X → Y → Bool` has rows indexed by `X`, columns indexed by
`Y`, and the entry `1` where `f` is `true` and `0` where it is `false`. In a partition of `X × Y`
into monochromatic rectangles of `f`, the matrix `M_f` is the sum of the indicator matrices of the
rectangles on which `f` is `true`, and the matrix `M_¬f` of the negation of `f` is the sum over the
other rectangles. The indicator matrix of a rectangle is an outer product, so it has rank at most
`1`, and `rank M_f + rank M_¬f ≤ χ(f)`. With the partition bound `χ(f) ≤ 2 ^ D(f)` this bounds
the communication complexity from below by `log₂ (rank M_f + rank M_¬f)`.

The bound holds over every field, and more generally over every commutative semiring with the
strong rank condition. The ranks depend on the field, so the choice of the field matters.

## Main definitions

* `TauCeti.CommunicationComplexity.commMatrix R f`: the communication matrix of `f` over `R`.

## Main statements

* `TauCeti.CommunicationComplexity.rank_add_rank_le_partitionNumber`: the rank bound
  `rank M_f + rank M_¬f ≤ χ(f)`.
* `TauCeti.CommunicationComplexity.rank_add_rank_le_two_pow_commComplexity`: hence
  `rank M_f + rank M_¬f ≤ 2 ^ D(f)`.
* `TauCeti.CommunicationComplexity.rank_commMatrix_not_le_rank_add_one`: over a field,
  `rank M_¬f ≤ rank M_f + 1`.

## References

* Troy Lee and Adi Shraibman, *Lower Bounds in Communication Complexity*, Foundations and Trends
  in Theoretical Computer Science 3(4), 2009, Theorem 2.3, p. 16. The bound is due to Kurt
  Mehlhorn and Erik M. Schmidt (1982).
* Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, draft of January
  2007, Chapter 12, Theorem 12.10, p. 12.4.
-/

public section

open Finset Matrix

namespace TauCeti.CommunicationComplexity

variable {X Y : Type*}

section Defs

variable (R : Type*)

/-- The communication matrix of `f` over `R`: the entry at `(x, y)` is `1` where `f x y` is `true`
and `0` where it is `false`. -/
def commMatrix [Zero R] [One R] (f : X → Y → Bool) : Matrix X Y R :=
  Design.incMatrix R fun x y => f x y = true

/-- The communication matrix of `f` is the incidence matrix `Design.incMatrix` of the relation
`f x y = true`, so results on `Design.incMatrix` apply to it. -/
theorem commMatrix_def [Zero R] [One R] (f : X → Y → Bool) :
    commMatrix R f = Design.incMatrix R fun x y => f x y = true :=
  (rfl)

/-- The entries of the communication matrix. -/
@[simp]
theorem commMatrix_apply [Zero R] [One R] (f : X → Y → Bool) (x : X) (y : Y) :
    commMatrix R f x y = if f x y then 1 else 0 := by
  rw [commMatrix_def, Design.incMatrix_apply]

/-- The communication matrices of `f` and of its negation add up to the all-ones matrix. -/
theorem commMatrix_add_commMatrix_not [AddZeroClass R] [One R] (f : X → Y → Bool) :
    commMatrix R f + commMatrix R (fun x y => !f x y) = Matrix.of fun _ _ => 1 := by
  ext x y
  cases h : f x y <;> simp [h]

end Defs

/-- Over `ℝ`, the communication matrix of the negation of `f` minus that of `f` is the matrix of
the signs `±1` of the values of `f`. -/
theorem commMatrix_not_sub_commMatrix (f : X → Y → Bool) :
    commMatrix ℝ (fun x y => !f x y) - commMatrix ℝ f = Matrix.of fun x y => boolSign (f x y) := by
  ext x y
  cases h : f x y <;> simp [h]

section RankBound

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] {R : Type*} [CommSemiring R]
  [StrongRankCondition R]

/-- In a partition of `X × Y` into monochromatic rectangles of `f`, the rank of the communication
matrix of `f` is at most the number of rectangles on which `f` is `true`. -/
private theorem rank_commMatrix_le_card_filter {f : X → Y → Bool}
    {P : Finpartition (univ : Finset (X × Y))} (hP : ∀ S ∈ P.parts, IsMonoRectangle f S) :
    (commMatrix R f).rank ≤ #{S ∈ P.parts | ∀ q ∈ S, f q.1 q.2 = true} := by
  choose! A B hAB using fun S hS => (isMonoRectangle_iff.1 (hP S hS)).1
  -- `M_f` is the sum of the indicator matrices `1_A 1_Bᵀ` of the rectangles where `f` is `true`
  have hsum : commMatrix R f = ∑ S ∈ P.parts with ∀ q ∈ S, f q.1 q.2 = true,
      vecMulVec (fun x => if x ∈ A S then 1 else 0) (fun y => if y ∈ B S then 1 else 0) := by
    ext x y
    have hmem := P.mem_part (mem_univ (x, y))
    have hpart := P.part_mem.2 (mem_univ (x, y))
    -- `f` is `true` on the part of `(x, y)` exactly when it is `true` at `(x, y)`
    have hcolor : (∀ q ∈ P.part (x, y), f q.1 q.2 = true) ↔ f x y = true := by
      obtain ⟨-, b, hb⟩ := isMonoRectangle_iff.1 (hP _ hpart)
      exact ⟨fun h => h _ hmem, fun h q hq => (hb q hq).trans ((hb _ hmem).symm.trans h)⟩
    -- the entry at `(x, y)` of the indicator matrix of `S` is `1` exactly for the part of `(x, y)`
    have hentry : ∀ S ∈ P.parts,
        vecMulVec (fun x => if x ∈ A S then (1 : R) else 0) (fun y => if y ∈ B S then 1 else 0) x y
          = if P.part (x, y) = S then 1 else 0 := fun S hS => by
      have hiff : P.part (x, y) = S ↔ x ∈ A S ∧ y ∈ B S := by
        rw [P.part_eq_iff_mem hS, ← mem_product (p := (x, y)), ← hAB S hS]
      simp only [vecMulVec_apply, ite_zero_mul_ite_zero, one_mul, hiff]
    rw [Matrix.sum_apply, sum_congr rfl fun S hS => hentry S (mem_filter.1 hS).1, sum_ite_eq]
    simp only [mem_filter, hpart, true_and, hcolor, commMatrix_apply]
  rw [hsum, ← cRank_toNat_eq_rank]
  simpa using Cardinal.toNat_le_toNat (cRank_sum_vecMulVec_le _ _ _) (Cardinal.natCast_lt_aleph0)

variable (R)

/-- The **rank bound** of Mehlhorn and Schmidt, with both colours: over every field, and over every
commutative semiring with the strong rank condition, `rank M_f + rank M_¬f ≤ χ(f)`. -/
theorem rank_add_rank_le_partitionNumber (f : X → Y → Bool) :
    (commMatrix R f).rank + (commMatrix R fun x y => !f x y).rank ≤ partitionNumber f := by
  obtain ⟨P, hcard, hP⟩ := exists_finpartition_card_eq_partitionNumber f
  have hP' : ∀ S ∈ P.parts, IsMonoRectangle (fun x y => !f x y) S := fun S hS => by
    obtain ⟨hS, b, hb⟩ := isMonoRectangle_iff.1 (hP S hS)
    exact isMonoRectangle_iff.2 ⟨hS, !b, fun q hq => congrArg _ (hb q hq)⟩
  refine (Nat.add_le_add (rank_commMatrix_le_card_filter hP)
    (rank_commMatrix_le_card_filter hP')).trans ?_
  -- no part is counted twice, since the parts are nonempty
  rw [← hcard, ← card_union_of_disjoint]
  · exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  · refine disjoint_filter.2 fun S hS h h' => ?_
    obtain ⟨q, hq⟩ := P.nonempty_of_mem_parts hS
    simpa [h q hq] using h' q hq

end RankBound

/-- The rank bound for the communication complexity: `rank M_f + rank M_¬f ≤ 2 ^ D(f)`, that is
`D(f) ≥ log₂ (rank M_f + rank M_¬f)`. -/
theorem rank_add_rank_le_two_pow_commComplexity [Finite X] [Finite Y] (R : Type*) [CommSemiring R]
    [StrongRankCondition R] (f : X → Y → Bool) :
    (commMatrix R f).rank + (commMatrix R fun x y => !f x y).rank ≤ 2 ^ commComplexity f := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  exact (rank_add_rank_le_partitionNumber R f).trans (partitionNumber_le_two_pow_commComplexity f)

/-- Over a field, negating `f` increases the rank of its communication matrix by at most `1`,
since the two matrices add up to the all-ones matrix. -/
theorem rank_commMatrix_not_le_rank_add_one [Finite Y] (K : Type*) [Field K] (f : X → Y → Bool) :
    (commMatrix K fun x y => !f x y).rank ≤ (commMatrix K f).rank + 1 := by
  have h : commMatrix K (fun x y => !f x y) = -commMatrix K f + vecMulVec 1 1 := by
    rw [eq_neg_add_iff_add_eq, commMatrix_add_commMatrix_not]
    ext
    simp [vecMulVec_apply]
  rw [h, ← rank_neg (commMatrix K f)]
  exact (rank_add_le _ _).trans (Nat.add_le_add_left (rank_vecMulVec_le _ _) _)

end TauCeti.CommunicationComplexity
