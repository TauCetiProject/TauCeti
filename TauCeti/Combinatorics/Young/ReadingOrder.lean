/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Intervals
public import Mathlib.Order.Prod.Lex.Basic
public import TauCeti.Combinatorics.Young.Diagram

/-!
# The reading order of the cells

The **reading order** of the cells of a Young diagram, or of a skew shape, reads the rows from the
bottom row up, each from left to right. This file gives it in two forms.

* `Prod.bottomUpLabel` identifies the cells `(i, j)` in `ℕ × ℕ` with the lexicographic product
  `ℕᵒᵈ ×ₗ ℕ`, whose order is the reading order. As a labelling of the cells of a shape it increases
  from left to right along each row (`Prod.bottomUpLabel_lt_of_row`) and decreases from top to
  bottom (`Prod.bottomUpLabel_lt_of_lt`), so that the P-partitions for it are the semistandard
  tableaux.
* `YoungDiagram.skewReadingCells` lists the cells of the skew shape `outer / inner` in reading
  order. The Knuth reading word of a tableau lists its entries along these cells.

## Main definitions

* `Prod.bottomUpLabel`: the labelling of the cells that reads the rows from the bottom up.
* `YoungDiagram.skewReadingCells`: the cells of a skew shape in reading order.

## References

* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. The list of cells
  `YoungDiagram.skewReadingCells` and its lemmas correspond to
  `EnumerativeCombinatorics.cellsInReadingOrder` and its lemmas in
  `EnumerativeCombinatorics/YoungTableau/JeuDeTaquin/ReadingOrder.lean`, there for any finite set of
  cells.

The labelling by rows from the bottom up is adapted from the skew-shape formalization by Jeremy Meza
in Tau Ceti pull request #56448.
-/

public section

/-! ### The labelling of the cells by rows from the bottom up -/

namespace Prod

/-- The labelling of cells that **reads the rows from the bottom up**, each row from left to right:
the cell `(i, j)` has the label `(i, j)`, compared lexicographically for the reversed order of the
rows. Every label belongs to exactly one cell, `Prod.bottomUpLabel.symm` of the label. -/
def bottomUpLabel : ℕ × ℕ ≃ ℕᵒᵈ ×ₗ ℕ :=
  (Equiv.prodCongr OrderDual.toDual (Equiv.refl ℕ)).trans toLex

/-- The bottom-up label of the cell `(i, j)` is `(i, j)`, in the lexicographic order for the
reversed order of the rows. -/
theorem bottomUpLabel_apply (c : ℕ × ℕ) : c.bottomUpLabel = toLex (OrderDual.toDual c.1, c.2) :=
  (rfl)

/-- The cell with the bottom-up label `(i, j)` is `(i, j)`. -/
theorem bottomUpLabel_symm_apply (k : ℕᵒᵈ ×ₗ ℕ) :
    bottomUpLabel.symm k = (OrderDual.ofDual (ofLex k).1, (ofLex k).2) :=
  (rfl)

/-- The bottom-up label of `c` is smaller than that of `d` exactly when `c` lies in a lower row, or
in the same row and further left. -/
@[simp]
theorem bottomUpLabel_lt_bottomUpLabel_iff {c d : ℕ × ℕ} :
    c.bottomUpLabel < d.bottomUpLabel ↔ d.1 < c.1 ∨ c.1 = d.1 ∧ c.2 < d.2 := by
  simp only [bottomUpLabel_apply, Prod.Lex.toLex_lt_toLex, OrderDual.toDual_lt_toDual,
    OrderDual.toDual_inj]

/-- The bottom-up label of `c` is at most that of `d` exactly when `c` lies in a lower row, or in
the same row and weakly further left. -/
@[simp]
theorem bottomUpLabel_le_bottomUpLabel_iff {c d : ℕ × ℕ} :
    c.bottomUpLabel ≤ d.bottomUpLabel ↔ d.1 < c.1 ∨ c.1 = d.1 ∧ c.2 ≤ d.2 := by
  simp only [bottomUpLabel_apply, Prod.Lex.toLex_le_toLex, OrderDual.toDual_lt_toDual,
    OrderDual.toDual_inj]

/-- The bottom-up labels increase from left to right along each row. -/
theorem bottomUpLabel_lt_of_row {c d : ℕ × ℕ} (hrow : c.1 = d.1) (hcol : c.2 < d.2) :
    c.bottomUpLabel < d.bottomUpLabel :=
  bottomUpLabel_lt_bottomUpLabel_iff.mpr (.inr ⟨hrow, hcol⟩)

/-- The bottom-up labels decrease from top to bottom. -/
theorem bottomUpLabel_lt_of_lt {c d : ℕ × ℕ} (hrow : c.1 < d.1) :
    d.bottomUpLabel < c.bottomUpLabel :=
  bottomUpLabel_lt_bottomUpLabel_iff.mpr (.inl hrow)

end Prod

/-! ### The cells of a skew shape in reading order -/

namespace YoungDiagram

open List

/-- The cells of the skew shape `outer / inner` in **reading order**: the rows from the bottom row
up, each from left to right. The Knuth reading word of a tableau of this shape lists its entries in
these cells (`TauCeti.SkewSemistandardYoungTableau.knuthReadingWord_eq_map_skewReadingCells`). -/
def skewReadingCells (inner outer : YoungDiagram) : List (ℕ × ℕ) :=
  (range (outer.colLen 0)).reverse.flatMap fun i =>
    (Ico (inner.rowLen i) (outer.rowLen i)).map (Prod.mk i)

/-- Unfolds `YoungDiagram.skewReadingCells`. -/
theorem skewReadingCells_def (inner outer : YoungDiagram) :
    inner.skewReadingCells outer = (range (outer.colLen 0)).reverse.flatMap fun i =>
      (Ico (inner.rowLen i) (outer.rowLen i)).map (Prod.mk i) := (rfl)

/-- The cells in reading order are the cells of the skew shape. -/
@[simp]
theorem mem_skewReadingCells {inner outer : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ inner.skewReadingCells outer ↔ c ∈ outer.cells \ inner.cells := by
  obtain ⟨i, j⟩ := c
  have h (hj : j < outer.rowLen i) : i < outer.colLen 0 := rowLen_pos_iff.mp (by omega)
  simp only [skewReadingCells_def, mem_flatMap, mem_reverse, mem_range, mem_map, Ico.mem,
    Prod.mk.injEq, Finset.mem_sdiff, mem_cells, mem_iff_lt_rowLen]
  grind

/-- In reading order, a cell comes before the cells in higher rows and before the cells to its right
in its row. -/
theorem pairwise_skewReadingCells (inner outer : YoungDiagram) :
    (inner.skewReadingCells outer).Pairwise fun a b => b.1 < a.1 ∨ a.1 = b.1 ∧ a.2 < b.2 := by
  refine pairwise_flatMap.mpr ⟨fun i _ => pairwise_map.mpr ?_, pairwise_reverse.mpr <|
    pairwise_lt_range.imp fun {i i'} hi a ha b hb => ?_⟩
  · exact (Ico.pairwise_lt _ _).imp fun h => .inr ⟨rfl, h⟩
  · obtain ⟨-, -, rfl⟩ := mem_map.mp ha
    obtain ⟨-, -, rfl⟩ := mem_map.mp hb
    exact .inl hi

/-- Every cell of a skew shape is read once. -/
@[simp]
theorem nodup_skewReadingCells (inner outer : YoungDiagram) :
    (inner.skewReadingCells outer).Nodup :=
  (inner.pairwise_skewReadingCells outer).imp fun h => by grind

/-- There are as many cells in reading order as the skew shape has cells. -/
@[simp]
theorem length_skewReadingCells (inner outer : YoungDiagram) :
    (inner.skewReadingCells outer).length = (outer.cells \ inner.cells).card := by
  rw [← toFinset_card_of_nodup (inner.nodup_skewReadingCells outer)]
  congr 1
  ext c
  rw [mem_toFinset, mem_skewReadingCells]

end YoungDiagram
