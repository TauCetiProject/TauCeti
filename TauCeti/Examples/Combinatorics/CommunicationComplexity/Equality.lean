/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.Combinatorics.CommunicationComplexity.Disjointness
public import TauCeti.Combinatorics.CommunicationComplexity.Equality
public import TauCeti.Combinatorics.CommunicationComplexity.Rank
import TauCeti.Order.Partition.Fibre
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Examples of equality: a three-element set and short strings

Alice and Bob each hold an element of `Fin 3` and want to know whether the two are equal. The
trivial protocol, in which Alice sends her input in `2` bits and Bob sends the answer, costs `3`
bits, and no protocol does better. The `0`–`1` matrix of equality is the identity matrix `I` and
that of its negation is `J - I`, with `J` the all-ones matrix. Over `ℝ` both have rank `3`, so
the rank bound gives `6` monochromatic rectangles, and indeed the three diagonal pairs together
with the three rows of off-diagonal pairs partition `Fin 3 × Fin 3` into `6` monochromatic
rectangles. Over `𝔽₂` the three rows of `J - I` add up to `0`, its rank drops to `2`, and the rank
bound gives only `5`: the rank bound depends on the field.

For strings of length `1`, `2` and `3`, equality and disjointness have communication complexity
`2`, `3` and `4`.

## References

* Troy Lee and Adi Shraibman, *Lower Bounds in Communication Complexity*, Foundations and Trends
  in Theoretical Computer Science 3(4), 2009, Chapter 2 (the partition and rank bounds).
* Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, draft of January
  2007, Chapter 12.
-/

public section

open Finset TauCeti TauCeti.CommunicationComplexity Matrix

namespace TauCeti.Examples.CommunicationComplexity

/-- Equality on the three-element set `Fin 3`. -/
def eqThree (x y : Fin 3) : Bool :=
  decide (x = y)

/-- Equality on `Fin 3` is `true` exactly at equal inputs. -/
@[simp]
theorem eqThree_eq_true {x y : Fin 3} : eqThree x y = true ↔ x = y :=
  decide_eq_true_iff

/-- Equality on `Fin 3` is `false` exactly at distinct inputs. -/
@[simp]
theorem eqThree_eq_false {x y : Fin 3} : eqThree x y = false ↔ x ≠ y :=
  decide_eq_false_iff_not

/-! ### The rank bound for equality on a three-element set -/

/-- The `0`–`1` matrix of equality on `Fin 3` is the identity matrix. -/
theorem commMatrix_eqThree (R : Type*) [Zero R] [One R] : commMatrix R eqThree = 1 := by
  ext x y
  simp [eqThree, Matrix.one_apply]

/-- Over every field, and every semiring with the strong rank condition, the `0`–`1` matrix of
equality on `Fin 3` has rank `3`. -/
theorem rank_commMatrix_eqThree (R : Type*) [Semiring R] [StrongRankCondition R] :
    (commMatrix R eqThree).rank = 3 := by
  rw [commMatrix_eqThree, rank_one, Fintype.card_fin]

/-- The `0`–`1` matrix of the negation of equality on `Fin 3` is `J - I`, with zero diagonal and
all other entries `1`. -/
theorem commMatrix_not_eqThree (R : Type*) [Zero R] [One R] :
    commMatrix R (fun x y => !eqThree x y) = !![0, 1, 1; 1, 0, 1; 1, 1, 0] := by
  ext x y
  fin_cases x <;> fin_cases y <;> simp [eqThree]

/-- Over `ℝ`, the matrix `J - I` of the negation of equality on `Fin 3` has full rank `3`: its
determinant is `2`. -/
theorem rank_commMatrix_not_eqThree_real : (commMatrix ℝ fun x y => !eqThree x y).rank = 3 := by
  rw [rank_of_isUnit _ ?_, Fintype.card_fin]
  rw [isUnit_iff_isUnit_det, commMatrix_not_eqThree, det_fin_three]
  norm_num

/-- Over `𝔽₂`, the matrix `J - I` of the negation of equality on `Fin 3` has rank `2`: its three
rows add up to `0`, and negating a function changes the rank of its `0`–`1` matrix by at most
`1`. -/
theorem rank_commMatrix_not_eqThree_zmod_two :
    (commMatrix (ZMod 2) fun x y => !eqThree x y).rank = 2 := by
  have hlt : (commMatrix (ZMod 2) fun x y => !eqThree x y).rank < Fintype.card (Fin 3) := by
    refine (rank_lt_card_iff_exists_mulVec_eq_zero _).2 ⟨fun _ => 1, fun h => ?_, ?_⟩
    · exact one_ne_zero (congrFun h 0)
    · rw [commMatrix_not_eqThree]
      decide
  have hle := rank_commMatrix_not_le_rank_add_one (ZMod 2) fun x y => !eqThree x y
  simp only [Bool.not_not, rank_commMatrix_eqThree] at hle
  rw [Fintype.card_fin] at hlt
  omega

/-- Over `ℝ` the rank bound for equality on `Fin 3` is `3 + 3 = 6`. -/
example : (commMatrix ℝ eqThree).rank + (commMatrix ℝ fun x y => !eqThree x y).rank = 6 := by
  rw [rank_commMatrix_eqThree, rank_commMatrix_not_eqThree_real]

/-- Over `𝔽₂` the rank bound for equality on `Fin 3` is only `3 + 2 = 5`. -/
example :
    (commMatrix (ZMod 2) eqThree).rank + (commMatrix (ZMod 2) fun x y => !eqThree x y).rank =
      5 := by
  rw [rank_commMatrix_eqThree, rank_commMatrix_not_eqThree_zmod_two]

/-! ### The partition number and the communication complexity -/

/-- The partition of `Fin 3 × Fin 3` into the three diagonal pairs and the three rows of
off-diagonal pairs: the pairs `(x, y)` and `(x', y')` lie in one part when `x = x'` and the two
pairs are both diagonal or both off-diagonal. -/
def eqThreePartition : Finpartition (univ : Finset (Fin 3 × Fin 3)) :=
  fibrePartition fun q : Fin 3 × Fin 3 => (q.1, eqThree q.1 q.2)

/-- The parts of `eqThreePartition`. -/
theorem parts_eqThreePartition : eqThreePartition.parts =
    {({0} : Finset (Fin 3)) ×ˢ {0}, ({1} : Finset (Fin 3)) ×ˢ {1}, ({2} : Finset (Fin 3)) ×ˢ {2},
      ({0} : Finset (Fin 3)) ×ˢ {1, 2}, ({1} : Finset (Fin 3)) ×ˢ {0, 2},
      ({2} : Finset (Fin 3)) ×ˢ {0, 1}} := by
  have h : eqThreePartition.parts = univ.image fun a : Fin 3 × Fin 3 =>
      ({b | (b.1, eqThree b.1 b.2) = (a.1, eqThree a.1 a.2)} : Finset _) := by
    ext B
    simp [eqThreePartition]
  rw [h]
  decide

/-- The parts of `eqThreePartition` are monochromatic rectangles of equality on `Fin 3`. -/
theorem isMonoRectangle_of_mem_parts_eqThreePartition {R : Finset (Fin 3 × Fin 3)}
    (hR : R ∈ eqThreePartition.parts) : IsMonoRectangle eqThree R := by
  simp only [parts_eqThreePartition, mem_insert, mem_singleton] at hR
  rcases hR with rfl | rfl | rfl | rfl | rfl | rfl
  iterate 3 rw [singleton_product_singleton]; exact isMonoRectangle_singleton _ _
  all_goals exact isMonoRectangle_product_iff.2 ⟨false, by decide⟩

/-- The partition number of equality on `Fin 3` is `6`: the rank bound over `ℝ` is attained by
`eqThreePartition`. -/
theorem partitionNumber_eqThree : partitionNumber eqThree = 6 := by
  refine le_antisymm ?_ ?_
  · refine (eqThreePartition.partitionNumber_le_card_parts
      fun _ => isMonoRectangle_of_mem_parts_eqThreePartition).trans_eq ?_
    rw [parts_eqThreePartition]
    decide
  · have h := rank_add_rank_le_partitionNumber ℝ eqThree
    rwa [rank_commMatrix_eqThree, rank_commMatrix_not_eqThree_real] at h

/-- The communication complexity of equality on `Fin 3` is `3`: the trivial protocol costs
`⌈log₂ 3⌉ + 1 = 3` bits, and the rank bound over `ℝ` gives `6 ≤ 2 ^ D`. -/
theorem commComplexity_eqThree : commComplexity eqThree = 3 := by
  refine le_antisymm (commComplexity_le_add_one_of_card_le_two_pow eqThree (k := 2) (by simp)) ?_
  have h := rank_add_rank_le_two_pow_commComplexity ℝ eqThree
  rw [rank_commMatrix_eqThree, rank_commMatrix_not_eqThree_real] at h
  exact (Nat.pow_lt_pow_iff_right Nat.one_lt_two).1 (show 2 ^ 2 < _ by omega)

/-! ### Equality and disjointness of short strings -/

/-- Equality of `1`-bit strings has communication complexity `2`. -/
example : commComplexity (equality 1) = 2 := commComplexity_equality one_ne_zero

/-- Equality of `2`-bit strings has communication complexity `3`. -/
example : commComplexity (equality 2) = 3 := commComplexity_equality two_ne_zero

/-- Equality of `3`-bit strings has communication complexity `4`. -/
example : commComplexity (equality 3) = 4 := commComplexity_equality three_ne_zero

/-- Disjointness of `1`-bit strings has communication complexity `2`. -/
example : commComplexity (disjointness 1) = 2 := commComplexity_disjointness one_ne_zero

/-- Disjointness of `2`-bit strings has communication complexity `3`. -/
example : commComplexity (disjointness 2) = 3 := commComplexity_disjointness two_ne_zero

/-- Disjointness of `3`-bit strings has communication complexity `4`. -/
example : commComplexity (disjointness 3) = 4 := commComplexity_disjointness three_ne_zero

end TauCeti.Examples.CommunicationComplexity
