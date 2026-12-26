/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.MarginMatrix
public import TauCeti.Data.Matrix.LineSum.Decomposition

/-!
# Counting matrices with constant line sums by their irreducible components

Let `r ≠ 0`. A matrix over `ℕ` with all row and column sums equal to `r` is built from irreducible
matrices with the same line sum, one for each part of a partition of its rows and columns
(`TauCeti.lineSumBlocksEquiv`). So the number of these matrices, or more generally their weighted
count with a weight for each irreducible component, is a sum over the partitions of the rows and
columns together of products over the parts. This is the form in which the numbers of irreducible
matrices enter the exponential formula for matrices with constant line sums.

The entries may lie in any canonically ordered cancellative additive monoid in which every element
has finitely many decompositions as a sum of two elements. The part `B` of a partition of `ι ⊕ κ`
has the rows `B.toLeft` and the columns `B.toRight`. The irreducible matrices with these rows and
columns are counted by `Nat.card`; there are none unless `B` has as many rows as columns, so only
the partitions whose parts all have this property contribute.

## Main results

* `Finpartition.card_filter_supportPartition_eq`: the number of matrices with given irreducible
  components.
* `TauCeti.sum_marginMatrices_prod_supportPartition`: the weighted count of the matrices with
  constant line sums.
* `TauCeti.card_marginMatrices_const_eq_sum`: the number of these matrices.
* `TauCeti.card_filter_marginMatrices_forall_ne_eq_sum`: the number of those with no entry equal to
  the line sum.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, 2nd edition, §5.5, Proposition 5.5.8 and
  Corollary 5.5.9.
* The first two results are adapted from
  `card_lineSumMatrices_filter_isIrreducibleComponent_pairSlice` and
  `sum_lineSumMatrices_prod_irreducibleComponents_eq_sum_rPartition` in
  `EnumerativeCombinatorics/ExponentialFormula/LineSumIrreducible.lean` of
  <https://github.com/AxiomMath/EnumerativeCombinatorics> (Colin Defant, Apache-2.0, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`), where the sum is over the balanced partitions of
  `Fin 2 × Fin n` and the weight depends only on the number of rows.
-/

public section

open Finset Matrix TauCeti

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [AddCommMonoid M] [PartialOrder M] [IsOrderedCancelAddMonoid M] [CanonicallyOrderedAdd M]
  [HasAntidiagonal M] [DecidableEq M] {r : M}

/-- For `r ≠ 0`, the number of matrices with all line sums equal to `r` whose irreducible components
are the parts of a given partition `P` of the rows and columns together is the product over the
parts `B` of the numbers of irreducible matrices with line sum `r`, rows `B.toLeft` and columns
`B.toRight`. -/
theorem Finpartition.card_filter_supportPartition_eq (P : Finpartition (univ : Finset (ι ⊕ κ)))
    (hr : r ≠ 0) :
    #{A ∈ marginMatrices (fun _ : ι => r) (fun _ : κ => r) | A.supportPartition = P} =
      ∏ B ∈ P.parts,
        Nat.card {X : Matrix B.toLeft B.toRight M //
          X.IsIrreducibleLineSumComponent r univ univ} := by
  rw [← prod_coe_sort P.parts, ← Nat.card_pi, ← Nat.card_congr (P.lineSumBlocksEquiv hr)]
  exact (Nat.subtype_card _ fun A => by rw [mem_filter, mem_marginMatrices]).symm

namespace TauCeti

/-- **Attaching irreducible matrices to the parts of a partition, with weights**: for `r ≠ 0` and a
weight `w`, the sum over the matrices with all line sums equal to `r` of the product of the weights
of the irreducible components is a sum over the partitions `P` of the rows and columns together. The
term of `P` is the product, over the parts `B` of `P`, of the weight of `B` and the number of
irreducible matrices with line sum `r`, rows `B.toLeft` and columns `B.toRight`. -/
theorem sum_marginMatrices_prod_supportPartition {R : Type*} [CommSemiring R] (hr : r ≠ 0)
    (w : Finset (ι ⊕ κ) → R) :
    ∑ A ∈ marginMatrices (fun _ : ι => r) (fun _ : κ => r),
        ∏ B ∈ A.supportPartition.parts, w B =
      ∑ P : Finpartition (univ : Finset (ι ⊕ κ)), ∏ B ∈ P.parts,
        (Nat.card {X : Matrix B.toLeft B.toRight M //
          X.IsIrreducibleLineSumComponent r univ univ} : R) * w B := by
  rw [← sum_fiberwise _ fun A => A.supportPartition]
  refine sum_congr rfl fun P _ => ?_
  rw [prod_mul_distrib, ← Nat.cast_prod, ← P.card_filter_supportPartition_eq hr, ← nsmul_eq_mul]
  exact sum_eq_card_nsmul fun A hA => by rw [(mem_filter.1 hA).2]

/-- For `r ≠ 0`, the number of matrices with all line sums equal to `r`, as a sum over the
partitions of the rows and columns together. -/
theorem card_marginMatrices_const_eq_sum (hr : r ≠ 0) :
    #(marginMatrices (fun _ : ι => r) (fun _ : κ => r)) =
      ∑ P : Finpartition (univ : Finset (ι ⊕ κ)), ∏ B ∈ P.parts,
        Nat.card {X : Matrix B.toLeft B.toRight M //
          X.IsIrreducibleLineSumComponent r univ univ} := by
  simpa using sum_marginMatrices_prod_supportPartition (R := ℕ) (ι := ι) (κ := κ) hr fun _ => 1

/-- For `r ≠ 0`, the number of matrices with all line sums equal to `r` and no entry equal to `r`,
as a sum over the partitions of the rows and columns together without a part that contains just one
row. -/
theorem card_filter_marginMatrices_forall_ne_eq_sum
    [DecidablePred fun A : Matrix ι κ M => ∀ i j, A i j ≠ r] (hr : r ≠ 0) :
    #{A ∈ marginMatrices (fun _ : ι => r) (fun _ : κ => r) | ∀ i j, A i j ≠ r} =
      ∑ P : Finpartition (univ : Finset (ι ⊕ κ)) with ∀ B ∈ P.parts, #B.toLeft ≠ 1,
        ∏ B ∈ P.parts, Nat.card {X : Matrix B.toLeft B.toRight M //
          X.IsIrreducibleLineSumComponent r univ univ} := by
  simp only [← Finpartition.card_filter_supportPartition_eq _ hr]
  rw [card_eq_sum_card_fiberwise (f := fun A => A.supportPartition)
    (t := {P | ∀ B ∈ P.parts, #B.toLeft ≠ 1}) fun A hA => ?_]
  · refine sum_congr rfl fun P hP => ?_
    congr 1
    ext A
    simp only [mem_filter, mem_marginMatrices, mem_univ, true_and] at hP ⊢
    refine and_congr_left fun h => and_iff_left_of_imp fun hA => ?_
    exact (hA.forall_apply_ne_iff hr).2 (h ▸ hP)
  · obtain ⟨hA, hne⟩ := mem_filter.1 hA
    simpa using ((mem_marginMatrices.1 hA).forall_apply_ne_iff hr).1 hne

end TauCeti
