/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.CyclicInterval.Noninterleaving
public import TauCeti.KnotTheory.Grid.Diagram.Basic

/-!
# Grid diagram commutation moves

This file starts the commutation-move API for grid diagrams. The total row and column swap
operations used as underlying relabelings live in `TauCeti.KnotTheory.Grid.Diagram.Basic`, next to
the general row and column relabeling API. Here we add the move-specific hypothesis: two rows or
columns are commutable when their marking segments do not interleave around the torus.

For columns, the vertical segment in column `c` has endpoints `G.O c` and `G.X c`, and two columns
are non-interleaving when each pair of endpoints lies on one side of the other column's endpoint
pair. The row version is the same definition after reading, in each row, the unique columns
containing the `O` and `X` markings.

The predicates are intentionally just the combinatorial hypotheses. The pentagon-counting maps and
chain homotopies for commutation invariance are built on them elsewhere.

## Main definitions

* `TauCeti.GridDiagram.columnArc`: the open cyclic interval between the two markings in a column.
* `TauCeti.GridDiagram.rowArc`: the open cyclic interval between the two markings in a row.
* `TauCeti.GridDiagram.ColumnsNoninterleaving`: the hypothesis for a column commutation.
* `TauCeti.GridDiagram.RowsNoninterleaving`: the hypothesis for a row commutation.

## Main results

* `TauCeti.GridDiagram.columnsNoninterleaving_comm` and
  `TauCeti.GridDiagram.rowsNoninterleaving_comm`: non-interleaving is symmetric in the two rows or
  columns.
* `TauCeti.GridDiagram.rowsNoninterleaving_transpose` and
  `TauCeti.GridDiagram.columnsNoninterleaving_transpose`: diagonal reflection exchanges row and
  column non-interleaving.
* `TauCeti.GridDiagram.columnsNoninterleaving_of_X_eq_finRotate_O` and
  `TauCeti.GridDiagram.rowsNoninterleaving_of_X_eq_finRotate_O`: a column (or row) whose two
  markings are adjacent, with the `X`-marking cyclically after the `O`-marking, is
  non-interleaving with every column (or row).
* `TauCeti.GridDiagram.rowsNoninterleaving_of_apply`: row non-interleaving read off the columns
  of the markings in the two rows.

## References

This file isolates the non-interleaving condition for row and column commutations in the grid
homology construction of Ozsváth--Stipsicz--Szabó, *Grid Homology for Knots and Links*, Chapter 3.
-/

@[expose] public section

namespace TauCeti

namespace GridDiagram

variable {n : ℕ} (G : GridDiagram n)

/-- The open vertical arc from the `O` marking to the `X` marking in a column of a grid diagram.

This is the one-dimensional cyclic interval in the row coordinate. Its opposite arc is obtained by
swapping the two markings, not by changing the column. -/
noncomputable def columnArc (c : Fin n) : Finset (Fin n) :=
  Grid.cIoo (G.O c) (G.X c)

/-- Membership in a column arc is membership in the open cyclic interval from that column's `O`
row to its `X` row. -/
@[simp]
theorem mem_columnArc (c r : Fin n) : r ∈ columnArc G c ↔ r ∈ Grid.cIoo (G.O c) (G.X c) :=
  Iff.rfl

/-- The `O` endpoint of a column is not in its own open column arc. -/
theorem O_notMem_columnArc (c : Fin n) : G.O c ∉ columnArc G c := by
  simp [columnArc]

/-- The `X` endpoint of a column is not in its own open column arc. -/
theorem X_notMem_columnArc (c : Fin n) : G.X c ∉ columnArc G c := by
  simp [columnArc]

/-- The open horizontal arc from the `O` marking to the `X` marking in a row of a grid diagram.

This is the column-coordinate version of `columnArc`: it starts at the unique column containing
the row's `O` marking and ends at the unique column containing the row's `X` marking. -/
noncomputable def rowArc (r : Fin n) : Finset (Fin n) :=
  Grid.cIoo (G.O.transpose r) (G.X.transpose r)

/-- Membership in a row arc is membership in the open cyclic interval from that row's `O` column
to its `X` column. -/
@[simp]
theorem mem_rowArc (r c : Fin n) :
    c ∈ rowArc G r ↔ c ∈ Grid.cIoo (G.O.transpose r) (G.X.transpose r) :=
  Iff.rfl

/-- The `O` endpoint of a row is not in its own open row arc. -/
theorem OColumn_notMem_rowArc (r : Fin n) : G.O.transpose r ∉ rowArc G r := by
  simp [rowArc]

/-- The `X` endpoint of a row is not in its own open row arc. -/
theorem XColumn_notMem_rowArc (r : Fin n) : G.X.transpose r ∉ rowArc G r := by
  simp [rowArc]

/-- Two columns of a grid diagram have non-interleaving marking segments.

The condition is phrased in both directions: the two endpoints in column `a` lie on the same side
of the endpoint pair in column `b`, and conversely.

When the two columns share a row `r`, holding the `X` of one column `c` and the `O` of the other
column `c'`, the condition says that `G.O c` is not in the open arc from `r` to `G.X c'`. So it
holds in one cyclic order of the other two markings and fails in the other order.
Ozsváth–Stipsicz–Szabó treat the exchange of two such consecutive columns separately, as a
switch. -/
def ColumnsNoninterleaving (a b : Fin n) : Prop :=
  Grid.Noninterleaving (G.O a) (G.X a) (G.O b) (G.X b)

/-- Two rows of a grid diagram have non-interleaving marking segments. When the `X` of one row and
the `O` of the other are in the same column, this depends on the cyclic order of the other two
markings, as for `TauCeti.GridDiagram.ColumnsNoninterleaving`. -/
def RowsNoninterleaving (a b : Fin n) : Prop :=
  Grid.Noninterleaving (G.O.transpose a) (G.X.transpose a)
    (G.O.transpose b) (G.X.transpose b)

/-- The defining endpoint-side conditions for column non-interleaving. -/
theorem columnsNoninterleaving_iff (a b : Fin n) :
    ColumnsNoninterleaving G a b ↔
      (G.O a ∈ columnArc G b ↔ G.X a ∈ columnArc G b) ∧
        (G.O b ∈ columnArc G a ↔ G.X b ∈ columnArc G a) := by
  rfl

/-- The defining endpoint-side conditions for row non-interleaving. -/
theorem rowsNoninterleaving_iff (a b : Fin n) :
    RowsNoninterleaving G a b ↔
      (G.O.transpose a ∈ rowArc G b ↔ G.X.transpose a ∈ rowArc G b) ∧
        (G.O.transpose b ∈ rowArc G a ↔ G.X.transpose b ∈ rowArc G a) := by
  rfl

/-- A column is non-interleaving with itself. -/
@[simp]
theorem columnsNoninterleaving_self (a : Fin n) : ColumnsNoninterleaving G a a := by
  simp [ColumnsNoninterleaving]

/-- A row is non-interleaving with itself. -/
@[simp]
theorem rowsNoninterleaving_self (a : Fin n) : RowsNoninterleaving G a a := by
  simp [RowsNoninterleaving]

/-- A column whose `X`-marking lies directly above its `O`-marking is non-interleaving with
every column. -/
theorem columnsNoninterleaving_of_X_eq_finRotate_O {a : Fin n}
    (h : G.X a = finRotate n (G.O a)) (b : Fin n) : ColumnsNoninterleaving G a b := by
  rcases eq_or_ne b a with rfl | hba
  · exact G.columnsNoninterleaving_self b
  · exact Grid.noninterleaving_of_eq_finRotate h (fun h' ↦ hba (G.O.toPerm.injective h'))
      (fun h' ↦ hba (G.X.toPerm.injective h'))

/-- A row whose `X`-marking lies directly right of its `O`-marking is non-interleaving with every
row. -/
theorem rowsNoninterleaving_of_X_eq_finRotate_O {a : Fin n}
    (h : G.X.transpose a = finRotate n (G.O.transpose a)) (b : Fin n) :
    RowsNoninterleaving G a b := by
  rcases eq_or_ne b a with rfl | hba
  · exact G.rowsNoninterleaving_self b
  · exact Grid.noninterleaving_of_eq_finRotate h
      (fun h' ↦ hba (G.O.transpose.toPerm.injective h'))
      (fun h' ↦ hba (G.X.transpose.toPerm.injective h'))

/-- Two rows do not interleave when the columns of their markings, `c` and `d` for the first and
`c'` and `d'` for the second, do not interleave. -/
theorem rowsNoninterleaving_of_apply {G : GridDiagram n} {a b c d c' d' : Fin n}
    (hc : G.O c = a) (hd : G.X d = a) (hc' : G.O c' = b) (hd' : G.X d' = b)
    (h : Grid.Noninterleaving c d c' d') : G.RowsNoninterleaving a b := by
  have key : ∀ (x : GridState n) {r e : Fin n}, x e = r → x.transpose r = e := fun x r e he => by
    rw [GridState.transpose_apply, Equiv.symm_apply_eq]
    exact he.symm
  rw [RowsNoninterleaving, key _ hc, key _ hd, key _ hc', key _ hd']
  exact h

/-- Column non-interleaving is symmetric in the two columns. -/
theorem columnsNoninterleaving_comm {a b : Fin n} :
    ColumnsNoninterleaving G a b ↔ ColumnsNoninterleaving G b a := by
  exact Grid.noninterleaving_comm

/-- Row non-interleaving is symmetric in the two rows. -/
theorem rowsNoninterleaving_comm {a b : Fin n} :
    RowsNoninterleaving G a b ↔ RowsNoninterleaving G b a := by
  exact Grid.noninterleaving_comm

/-- Diagonal reflection turns the row arc in the reflected diagram into the column arc in the
original diagram. -/
@[simp]
theorem rowArc_transpose (c : Fin n) : rowArc G.transpose c = columnArc G c := by
  simp [rowArc, columnArc]

/-- Diagonal reflection turns the column arc in the reflected diagram into the row arc in the
original diagram. -/
@[simp]
theorem columnArc_transpose (r : Fin n) : columnArc G.transpose r = rowArc G r := by
  simp only [columnArc, rowArc, transpose_O, transpose_X]

/-- Diagonal reflection exchanges row non-interleaving with column non-interleaving. -/
@[simp]
theorem rowsNoninterleaving_transpose (a b : Fin n) :
    RowsNoninterleaving G.transpose a b ↔ ColumnsNoninterleaving G a b :=
  by simp [RowsNoninterleaving, ColumnsNoninterleaving]

/-- Diagonal reflection exchanges column non-interleaving with row non-interleaving. -/
@[simp]
theorem columnsNoninterleaving_transpose (a b : Fin n) :
    ColumnsNoninterleaving G.transpose a b ↔ RowsNoninterleaving G a b :=
  by
    simp only [RowsNoninterleaving, ColumnsNoninterleaving, transpose_O, transpose_X]

end GridDiagram

end TauCeti
