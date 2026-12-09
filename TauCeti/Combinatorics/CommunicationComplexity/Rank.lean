/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Combinatorics.CommunicationComplexity.PartitionNumber
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# The rank bound in communication complexity

The communication matrix of a Boolean function records its values as zeros and ones.
In a monochromatic rectangle partition, each part contributes an outer product
of its two coordinate indicators to the matrix for its color. Consequently the
ranks of the matrices of a function and its negation add up to at most the
partition number. Combining this with the partition bound gives an upper bound
of `2 ^ D(f)` on the sum, where `D(f)` is the deterministic communication
complexity of `f`. The rank bounds hold over a commutative semiring satisfying
the strong rank condition, in particular over any field.

## References

* Troy Lee and Adi Shraibman, *Lower Bounds in Communication Complexity*, Foundations and Trends
  in Theoretical Computer Science 3(4), 2009, Theorem 2.3 (the two-rank bound over the reals).
* Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, draft of January
  2007, Theorem 12.10, p. 12.4 (the one-rank bound).
* The rank bound is due to Kurt Mehlhorn and Erik M. Schmidt.
-/

public section

open Finset

namespace TauCeti.CommunicationComplexity

variable {X Y : Type*}

/-- The communication matrix of a Boolean function, with rows indexed by Alice's inputs,
columns indexed by Bob's inputs, and entries `1` for `true` and `0` for `false`. -/
def commMatrix (K : Type*) [Zero K] [One K] (f : X → Y → Bool) : Matrix X Y K :=
  Matrix.of fun x y => if f x y then 1 else 0

/-- The entry of the communication matrix at the input pair `(x, y)`. -/
@[simp] theorem commMatrix_apply (K : Type*) [Zero K] [One K] (f : X → Y → Bool) (x : X) (y : Y) :
    commMatrix K f x y = if f x y then 1 else 0 := (rfl)

variable {K : Type*} [CommSemiring K] [StrongRankCondition K]
  [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- The rank of the matrix selecting one color is at most the number of parts of that color. -/
private theorem rank_commMatrix_beq_le_card_filter {f : X → Y → Bool}
    (P : Finpartition (univ : Finset (X × Y)))
    (hrectangle : ∀ R ∈ P.parts, ∃ (A : Finset X) (B : Finset Y), R = A ×ˢ B)
    (color : Finset (X × Y) → Bool)
    (hcolor : ∀ R ∈ P.parts, ∀ q ∈ R, f q.1 q.2 = color R) (b : Bool) :
    (commMatrix K fun x y => f x y == b).rank ≤ #(P.parts.filter fun R => color R = b) := by
  let u (R : Finset (X × Y)) (x : X) : K := if x ∈ R.image Prod.fst then 1 else 0
  let v (R : Finset (X × Y)) (y : Y) : K := if y ∈ R.image Prod.snd then 1 else 0
  have hentry (R) (hR : R ∈ P.parts) (x : X) (y : Y) :
      Matrix.vecMulVec (u R) (v R) x y = if (x, y) ∈ R then 1 else 0 := by
    obtain ⟨A, B, rfl⟩ := hrectangle R hR
    obtain ⟨hA, hB⟩ := nonempty_product.mp (P.nonempty_of_mem_parts hR)
    simp only [Matrix.vecMulVec_apply, u, v, product_image_fst hB, product_image_snd hA,
      mem_product]
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [hx, hy]
  have hmatrix : (commMatrix K fun x y => f x y == b) =
      ∑ R ∈ P.parts.filter (fun R => color R = b), Matrix.vecMulVec (u R) (v R) := by
    -- At each entry, only the part containing that input pair can contribute.
    ext x y
    simp only [commMatrix_apply, beq_iff_eq, Matrix.sum_apply]
    rw [sum_congr rfl (fun R hR => hentry R (mem_filter.mp hR).1 x y), sum_filter]
    have hpart : P.part (x, y) ∈ P.parts := P.part_mem.mpr (mem_univ _)
    rw [sum_eq_single_of_mem _ hpart]
    · have hmem := P.mem_part (mem_univ (x, y))
      simp [hcolor _ hpart _ hmem, hmem]
    · intro R hR hne
      have hnot : (x, y) ∉ R := fun hmem => hne (P.part_eq_of_mem hR hmem).symm
      simp [hnot]
  rw [hmatrix]
  simpa using Cardinal.toNat_le_toNat (Matrix.cRank_sum_vecMulVec_le _ u v)
    (Cardinal.natCast_lt_aleph0)

end TauCeti.CommunicationComplexity

namespace Finpartition

open TauCeti.CommunicationComplexity

variable {K X Y : Type*} [CommSemiring K] [StrongRankCondition K]
  [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- The ranks of the two communication matrices are bounded by the number of parts
in any monochromatic rectangle partition. -/
theorem rank_add_rank_le_card_parts (P : Finpartition (univ : Finset (X × Y)))
    {f : X → Y → Bool} (hP : ∀ R ∈ P.parts, IsMonoRectangle f R) :
    (commMatrix K f).rank + (commMatrix K fun x y => !f x y).rank ≤ P.parts.card := by
  classical
  have hex (R : Finset (X × Y)) : ∃ b : Bool, R ∈ P.parts → ∀ q ∈ R, f q.1 q.2 = b := by
    by_cases hR : R ∈ P.parts
    · obtain ⟨_, b, hb⟩ := isMonoRectangle_iff.mp (hP R hR)
      exact ⟨b, fun _ => hb⟩
    · exact ⟨false, fun h => (hR h).elim⟩
  choose color hcolor using hex
  have hrectangle R hR := (isMonoRectangle_iff.mp (hP R hR)).1
  have htrue := rank_commMatrix_beq_le_card_filter (K := K) P hrectangle color hcolor true
  have hfalse := rank_commMatrix_beq_le_card_filter (K := K) P hrectangle color hcolor false
  calc
    _ ≤ #(P.parts.filter fun R => color R = true) +
        #(P.parts.filter fun R => color R = false) := by
      simpa using Nat.add_le_add htrue hfalse
    _ = P.parts.card := by
      simpa using card_filter_add_card_filter_not (s := P.parts) (fun R => color R = true)

end Finpartition

namespace TauCeti.CommunicationComplexity

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- The two-rank bound. The ranks of the communication matrices of a Boolean function
and its negation add up to at most its monochromatic rectangle partition number. -/
theorem rank_add_rank_le_partitionNumber (K : Type*) [CommSemiring K] [StrongRankCondition K]
    (f : X → Y → Bool) :
    (commMatrix K f).rank + (commMatrix K fun x y => !f x y).rank ≤ partitionNumber f := by
  obtain ⟨P, hcard, hP⟩ := exists_finpartition_card_eq_partitionNumber f
  exact (P.rank_add_rank_le_card_parts hP).trans_eq hcard

end TauCeti.CommunicationComplexity
