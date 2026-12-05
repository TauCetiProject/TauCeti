/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Partitions
public import TauCeti.Combinatorics.Enumerative.Partition.Dominance
public import TauCeti.Data.List.Sort

/-!
# The composition obtained by merging a row Garnir belt

At a cell `(i + 1, j)` of a Young diagram, merge the suffix of row `i` beginning at
column `j` with the prefix of row `i + 1` ending there. The resulting consecutive blocks
have lengths `j`, `rowLen i + 1`, and `rowLen (i + 1) - (j + 1)`, together with all
unchanged rows. Zero-length pieces are omitted.

This file constructs that composition and proves that its sorted partition is strictly
larger than the original shape in lexicographic order. This is the shape increase in the
initial Garnir straightening argument for Murphy elements. It does not assert dominance:
for shape `(3,3)` and column `1` the sorted new shape is `(4,1,1)`, which does not dominate
`(3,3)`. The refinement from lexicographic straightening to dominance requires a separate
argument.

## References

* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), proof of Lemma 3.12.
-/

public section

namespace YoungDiagram

open TauCeti
open scoped List

/-- The row lengths after merging the row Garnir belt, with zero-length pieces omitted.
Rows before `i` and after `i + 1` are retained in their original order. -/
def rowGarnirBlocks (μ : YoungDiagram) (i j : ℕ) : List ℕ :=
  (μ.rowLens.take i ++ [j, μ.rowLen i + 1, μ.rowLen (i + 1) - (j + 1)] ++
    μ.rowLens.drop (i + 2)).filter (· != 0)

/-- The explicit list of nonzero block sizes in a row Garnir composition. -/
theorem rowGarnirBlocks_def (μ : YoungDiagram) (i j : ℕ) :
    μ.rowGarnirBlocks i j =
      (μ.rowLens.take i ++ [j, μ.rowLen i + 1, μ.rowLen (i + 1) - (j + 1)] ++
        μ.rowLens.drop (i + 2)).filter (· != 0) :=
  (rfl)

/-- Every block retained in a row Garnir composition is positive. -/
theorem pos_of_mem_rowGarnirBlocks {μ : YoungDiagram} {i j a : ℕ}
    (ha : a ∈ μ.rowGarnirBlocks i j) : 0 < a := by
  have := (List.mem_filter.mp ha).2
  simpa using Nat.pos_of_ne_zero (by simpa using this)

/-- Merging the Garnir belt and retaining the other row pieces preserves the total size. -/
@[simp]
theorem sum_rowGarnirBlocks {μ : YoungDiagram} {i j : ℕ} (hc : (i + 1, j) ∈ μ) :
    (μ.rowGarnirBlocks i j).sum = μ.card := by
  have hj := mem_iff_lt_rowLen.mp hc
  have hi : i + 1 < μ.rowLens.length := by
    rw [length_rowLens]
    exact rowLen_pos_iff.mp (by omega)
  have h₁ := List.sum_take_succ μ.rowLens i (by omega)
  have h₂ := List.sum_take_succ μ.rowLens (i + 1) hi
  have h₃ := List.sum_take_add_sum_drop μ.rowLens (i + 2)
  simp only [get_rowLens] at h₁ h₂
  rw [rowGarnirBlocks_def, List.sum_filter_bne_zero]
  simp only [List.sum_append, List.sum_cons, List.sum_nil]
  rw [sum_rowLens_eq_card] at h₃
  simp only [Nat.add_assoc, Nat.reduceAdd] at h₂
  omega

/-- The composition of the diagram's size obtained by merging its row Garnir belt and
retaining every other row piece. -/
def rowGarnirComposition (μ : YoungDiagram) (i j : ℕ) (hc : (i + 1, j) ∈ μ) :
    Composition μ.card where
  blocks := μ.rowGarnirBlocks i j
  blocks_pos := pos_of_mem_rowGarnirBlocks
  blocks_sum := sum_rowGarnirBlocks hc

/-- The blocks of the row Garnir composition are the nonzero row pieces in their
consecutive order. -/
@[simp]
theorem rowGarnirComposition_blocks (μ : YoungDiagram) (i j : ℕ) (hc : (i + 1, j) ∈ μ) :
    (μ.rowGarnirComposition i j hc).blocks = μ.rowGarnirBlocks i j :=
  (rfl)

/-- Sorting the row Garnir composition gives a partition of the original diagram's size. -/
def rowGarnirShape (μ : YoungDiagram) (i j : ℕ) (hc : (i + 1, j) ∈ μ) : μ.card.Partition :=
  Nat.Partition.ofComposition μ.card (μ.rowGarnirComposition i j hc)

/-- The parts of the row Garnir shape are exactly the merged belt and the remaining row
pieces, counted with multiplicity. -/
@[simp]
theorem rowGarnirShape_parts (μ : YoungDiagram) (i j : ℕ) (hc : (i + 1, j) ∈ μ) :
    (μ.rowGarnirShape i j hc).parts = (μ.rowGarnirBlocks i j : Multiset ℕ) :=
  (rfl)

/-- The unchanged earlier rows together with the merged belt occur in the Garnir blocks.
This retains multiplicities even when several earlier rows have equal lengths. -/
private theorem take_append_singleton_subperm_rowGarnirBlocks (μ : YoungDiagram) (i j : ℕ) :
    μ.rowLens.take i ++ [μ.rowLen i + 1] <+~ μ.rowGarnirBlocks i j := by
  have hp : (μ.rowLens.take i).filter (· != 0) = μ.rowLens.take i := by
    apply List.filter_eq_self.mpr
    intro a ha
    exact by simpa using (μ.pos_of_mem_rowLens a (List.mem_of_mem_take ha)).ne'
  rw [rowGarnirBlocks_def, List.filter_append, List.filter_append, hp]
  apply List.Subperm.trans _ (List.sublist_append_left _ _).subperm
  apply (List.subperm_append_left _).mpr
  apply List.Sublist.subperm
  apply List.singleton_sublist.mpr
  simp

open scoped TauCeti.PartitionLex in
/-- The sorted shape obtained by merging a row Garnir belt is strictly larger in
lexicographic order. Dominance is not asserted. -/
theorem shapePartition_lt_rowGarnirShape {μ : YoungDiagram} {i j : ℕ}
    (hc : (i + 1, j) ∈ μ) : shapePartition μ < μ.rowGarnirShape i j hc := by
  rw [TauCeti.PartitionLex.partition_lt_iff, shapePartition_parts_sort]
  have hi : i < μ.rowLens.length := by
    rw [length_rowLens]
    have hj := mem_iff_lt_rowLen.mp hc
    have hpos : 0 < μ.rowLen (i + 1) := by omega
    have := rowLen_pos_iff.mp hpos
    omega
  have hlt : μ.rowLens < μ.rowLens.take i ++ [μ.rowLen i + 1] := by
    conv_lhs => rw [← List.take_append_drop i μ.rowLens, List.drop_eq_getElem_cons hi]
    apply (List.lt_iff_lex_lt _ _).mpr
    apply List.Lex.append_left
    exact .rel (by rw [get_rowLens]; omega)
  apply hlt.trans_le
  apply (Multiset.pairwise_sort _ (· ≥ ·)).sortedGE.lex_le_of_subperm
  apply (take_append_singleton_subperm_rowGarnirBlocks μ i j).trans
  apply List.Perm.subperm
  apply Multiset.coe_eq_coe.mp
  exact (Multiset.sort_eq _ _).symm

end YoungDiagram
