/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.Combinatorics.Young.PlanePartition.Basic
import Mathlib.Data.List.ToFinsupp
import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.Combinatorics.Young.Partitions

/-!
# Plane partitions with at most one row

A plane partition with at most one row is a weakly decreasing sequence of natural numbers with
finitely many nonzero terms, that is, a partition of its size: the parts are the nonzero entries
`π (0, 0) ≥ π (0, 1) ≥ ⋯` of the row. This file gives the resulting equivalence with the
partitions of all natural numbers, and describes it in both directions.

## Main definitions

* `TauCeti.PlanePartition.oneRowEquiv`: the plane partitions with at most one row are the
  partitions of all natural numbers.

## Main results

* `TauCeti.PlanePartition.fst_oneRowEquiv`, `TauCeti.PlanePartition.parts_oneRowEquiv`: the
  number partitioned is the size, and the parts are the nonzero entries of the row.
* `TauCeti.PlanePartition.val_oneRowEquiv_symm_apply`: the first row of the plane partition of a
  partition lists the parts in decreasing order, followed by zeros.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Section 7.20.
-/

public section

open Finset

namespace TauCeti.PlanePartition

/-- The Young diagram whose row lengths are the entries of row `0` of a plane partition. -/
private def rowDiagram (π : PlanePartition) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun j : Fin π.numCols => π (0, j))
    fun _ _ h => π.antitone ⟨le_rfl, h⟩

private theorem rowLen_rowDiagram (π : PlanePartition) (j : ℕ) :
    π.rowDiagram.rowLen j = π (0, j) :=
  YoungDiagram.rowLen_ofRowLensFin_of_eq_zero_of_le (g := fun j => π (0, j)) _
    (fun j hj => numCols_le_iff.1 le_rfl 0 j hj) j

private theorem colLen_rowDiagram (π : PlanePartition) : π.rowDiagram.colLen 0 = π.numCols :=
  eq_of_forall_lt_iff fun j => by
    rw [← YoungDiagram.rowLen_pos_iff, rowLen_rowDiagram, lt_numCols_iff, Nat.pos_iff_ne_zero]

private theorem card_rowDiagram {π : PlanePartition} (h : π.numRows ≤ 1) :
    π.rowDiagram.card = π.size := by
  have hzero (c : ℕ × ℕ) (hc : c ∉ ({0} : Finset ℕ) ×ˢ range π.numCols) : π c = 0 := by
    obtain ⟨i, j⟩ := c
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact numCols_le_iff.1 le_rfl 0 j (by simpa using hc)
    · exact numRows_le_iff.1 h i j hi
  rw [size_eq_sum hzero, sum_product, sum_singleton]
  exact (YoungDiagram.card_ofRowLensFin _ _).trans (Fin.sum_univ_eq_sum_range (fun j => π (0, j)) _)

private theorem uncurry_single_rowLens_apply (μ : YoungDiagram) (i j : ℕ) :
    (Finsupp.single 0 μ.rowLens.toFinsupp).uncurry (i, j) = if i = 0 then μ.rowLen j else 0 := by
  simp only [Finsupp.uncurry_apply_pair, Finsupp.single_apply]
  split_ifs
  · rw [List.toFinsupp_apply, YoungDiagram.getD_rowLens]
  · rw [_root_.zero_apply]

/-- The plane partition whose only row lists the row lengths of a Young diagram. -/
private noncomputable def ofRowDiagram (μ : YoungDiagram) : PlanePartition where
  entries := (Finsupp.single 0 μ.rowLens.toFinsupp).uncurry
  antitone_entries := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨hi, hj⟩
    have h : μ.rowLen j' ≤ μ.rowLen j := μ.rowLen_anti _ _ hj
    grind [uncurry_single_rowLens_apply]

private theorem ofRowDiagram_apply (μ : YoungDiagram) (i j : ℕ) :
    ofRowDiagram μ (i, j) = if i = 0 then μ.rowLen j else 0 :=
  uncurry_single_rowLens_apply μ i j

/-- Plane partitions with at most one row are Young diagrams, the entries being the row lengths. -/
private noncomputable def rowDiagramEquiv :
    {π : PlanePartition // π.numRows ≤ 1} ≃ YoungDiagram where
  toFun π := π.val.rowDiagram
  invFun μ := ⟨ofRowDiagram μ, numRows_le_iff.2 fun i j hi => by
    rw [ofRowDiagram_apply, ite_eq_right (Nat.pos_iff_ne_zero.1 hi)]⟩
  left_inv π := by
    refine Subtype.ext (ext fun i j => ?_)
    rw [ofRowDiagram_apply, rowLen_rowDiagram]
    split_ifs with hi
    · rw [hi]
    · exact (numRows_le_iff.1 π.property i j (Nat.pos_iff_ne_zero.2 hi)).symm
  right_inv μ := YoungDiagram.rowLen_injective <| funext fun j => by
    rw [rowLen_rowDiagram, ofRowDiagram_apply, ite_eq_left rfl]

/-- **Plane partitions with at most one row are partitions**: a plane partition `π` with at most
one row corresponds to the partition of its size whose parts are the nonzero entries
`π (0, 0) ≥ π (0, 1) ≥ ⋯` of the row. -/
noncomputable def oneRowEquiv : {π : PlanePartition // π.numRows ≤ 1} ≃ Σ n : ℕ, n.Partition :=
  rowDiagramEquiv.trans <| (Equiv.sigmaFiberEquiv YoungDiagram.card).symm.trans <|
    Equiv.sigmaCongrRight fun _ => YoungDiagram.equivPartition

/-- The partition of a plane partition with at most one row has the row diagram as its Young
diagram. -/
private theorem oneRowEquiv_eq (π : {π : PlanePartition // π.numRows ≤ 1}) :
    oneRowEquiv π = ⟨π.val.rowDiagram.card, π.val.rowDiagram.toPartition rfl⟩ :=
  -- unfolds the three equivalences that compose `oneRowEquiv`
  (rfl)

/-- The row of the plane partition of a partition lists the row lengths of its Young diagram. -/
private theorem val_oneRowEquiv_symm (p : Σ n : ℕ, n.Partition) :
    (oneRowEquiv.symm p).val = ofRowDiagram (YoungDiagram.ofPartition p.2) :=
  -- unfolds the three equivalences that compose `oneRowEquiv`
  (rfl)

/-- The partition of a plane partition with at most one row is a partition of its size. -/
@[simp]
theorem fst_oneRowEquiv (π : {π : PlanePartition // π.numRows ≤ 1}) :
    (oneRowEquiv π).1 = π.val.size := by
  simpa only [oneRowEquiv_eq] using card_rowDiagram π.property

/-- The parts of the partition of a plane partition with at most one row are the nonzero entries
of the row. -/
@[simp]
theorem parts_oneRowEquiv (π : {π : PlanePartition // π.numRows ≤ 1}) :
    (oneRowEquiv π).2.parts = (Multiset.range π.val.numCols).map fun j => π.val (0, j) := by
  refine (congrArg (fun p : Σ n : ℕ, n.Partition => p.2.parts) (oneRowEquiv_eq π)).trans ?_
  simp [YoungDiagram.coe_rowLens, colLen_rowDiagram, rowLen_rowDiagram]

/-- The first row of the plane partition of a partition lists its parts in decreasing order,
followed by zeros, and the other rows are zero. -/
@[simp]
theorem val_oneRowEquiv_symm_apply (p : Σ n : ℕ, n.Partition) (i j : ℕ) :
    (oneRowEquiv.symm p).val (i, j) =
      if i = 0 then (p.2.parts.sort (· ≥ ·)).getD j 0 else 0 := by
  rw [val_oneRowEquiv_symm, ofRowDiagram_apply, YoungDiagram.rowLen_ofPartition]

/-- The size of the plane partition of a partition is the number partitioned. -/
@[simp]
theorem size_oneRowEquiv_symm (p : Σ n : ℕ, n.Partition) :
    (oneRowEquiv.symm p).val.size = p.1 := by
  rw [← fst_oneRowEquiv, Equiv.apply_symm_apply]

/-- The plane partition of a partition has one column for each part. -/
@[simp]
theorem numCols_oneRowEquiv_symm (p : Σ n : ℕ, n.Partition) :
    (oneRowEquiv.symm p).val.numCols = p.2.parts.card := by
  have h := parts_oneRowEquiv (oneRowEquiv.symm p)
  rw [Equiv.apply_symm_apply] at h
  rw [h, Multiset.card_map, Multiset.card_range]

/-- The largest entry of the plane partition of a partition is the largest part, or zero for the
empty partition. -/
@[simp]
theorem maxPart_oneRowEquiv_symm (p : Σ n : ℕ, n.Partition) :
    (oneRowEquiv.symm p).val.maxPart = p.2.parts.sup := by
  rw [← apply_zero_zero, val_oneRowEquiv_symm, ofRowDiagram_apply, ite_eq_left rfl,
    YoungDiagram.rowLen_zero_ofPartition]

end TauCeti.PlanePartition
