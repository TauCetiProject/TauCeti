/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.KnotTheory.Grid.Commutation.Relabeling

/-!
# Elementary grid commutation moves

This file packages row and column commutations as relations between grid diagrams. Two columns
are eligible for an elementary commutation when they are cyclically adjacent, their marking
segments are non-interleaving, and the target diagram is obtained by swapping them. Row
commutations are defined dually.

Cyclic adjacency is represented without an extra predicate: an edge of the cyclically ordered
set `Fin n` is the pair `a`, `finRotate n a`. Requiring these endpoints to be distinct excludes
the degenerate one-column identity swap. The resulting relations are symmetric because a swap
is an involution and preserves non-interleaving of the swapped pair.

## Main definitions

* `TauCeti.GridDiagram.IsColumnCommutation`: one elementary column commutation.
* `TauCeti.GridDiagram.ColumnTurn`: a column, distinct from its successor, together with the
  square row of a turn point at which the curve replacing the grid line between them crosses it;
  all that the pentagon-counting maps and their chain-map property depend on.
* `TauCeti.GridDiagram.ColumnCommutationData`: a column commutation together with the two turn
  rows and the placement of the adjacent-column markings in the resulting bigons; it extends
  `ColumnTurn`.
* `TauCeti.GridDiagram.ColumnTurn.withTurnRow`: the turn at the same columns in another row.
* `TauCeti.GridDiagram.IsRowCommutation`: one elementary row commutation.
* `TauCeti.GridDiagram.IsCommutation`: one elementary commutation of either kind.

## Main results

* `TauCeti.GridDiagram.isColumnCommutation_comm` and
  `TauCeti.GridDiagram.isRowCommutation_comm`: elementary moves are reversible.
* `TauCeti.GridDiagram.ColumnCommutationData.reverse`: the validated data for the reverse
  column commutation.
* `TauCeti.GridDiagram.ColumnCommutationData.ofNoninterleaving`,
  `TauCeti.GridDiagram.isColumnCommutation_iff_exists_columnCommutationData`: every elementary
  column commutation admits validated commutation data.
* `TauCeti.GridDiagram.isRowCommutation_transpose` and
  `TauCeti.GridDiagram.isColumnCommutation_transpose`: diagonal reflection exchanges the two
  kinds of commutation.
* `TauCeti.GridDiagram.isCommutation_comm`: the combined commutation relation is symmetric.
* `TauCeti.GridDiagram.IsCommutation.apply_eq_of_transpose`: invariance under the diagonal
  reflection and under column commutations gives invariance under all commutations.

## References

The pentagon-counting chain maps of commutation invariance are attached to the elementary moves
defined here. The definition follows Ozsváth--Stipsicz--Szabó, *Grid Homology for Knots and Links*,
Chapter 3.
-/

public section

namespace TauCeti

namespace GridDiagram

variable {n : ℕ}

/-- Two grid diagrams differ by one elementary column commutation.

The columns are consecutive in the cyclic order on `Fin n`, have non-interleaving marking
segments in the source diagram, and are swapped to obtain the target diagram.

This includes some exchanges of columns with an `X` and an `O` in the same row, those with one of
the two cyclic orders of the other markings. Ozsváth–Stipsicz–Szabó call all such exchanges switches
and do not count them as commutations. -/
def IsColumnCommutation (G G' : GridDiagram n) : Prop :=
  ∃ a : Fin n, a ≠ finRotate n a ∧
    ColumnsNoninterleaving G a (finRotate n a) ∧
      G' = G.swapColumns a (finRotate n a)

/-- Characterization of an elementary column commutation by its exchanged columns. -/
theorem isColumnCommutation_iff (G G' : GridDiagram n) :
    IsColumnCommutation G G' ↔
      ∃ a : Fin n, a ≠ finRotate n a ∧
        ColumnsNoninterleaving G a (finRotate n a) ∧
          G' = G.swapColumns a (finRotate n a) :=
  Iff.rfl

/-- Swapping a cyclically adjacent non-interleaving pair of columns is a column commutation. -/
theorem isColumnCommutation_swapColumns (G : GridDiagram n) (a : Fin n)
    (ha : a ≠ finRotate n a) (hG : ColumnsNoninterleaving G a (finRotate n a)) :
    IsColumnCommutation G (G.swapColumns a (finRotate n a)) :=
  ⟨a, ha, hG, rfl⟩

/-- A turn for exchanging two adjacent columns: the column `column`, distinct from its cyclic
successor, and a square row `turnRow`.

When the columns `column` and `finRotate n column` are exchanged, the vertical grid line between
them is replaced by a curve `γ` which leaves the markings of `column` on its right and those of
the successor on its left, so that reading the markings off with `γ` in place of the grid line
exchanges the two columns. Such a curve may cross the grid line several times. The turn is an
intersection in the square row `turnRow` at which `γ` crosses from the left of the grid line to
its right going upwards; a marking of `column` in that row lies below it and a marking of the
successor above it. Every row can serve as such a turn, whether or not the two marking segments
interleave. The pentagons turning there, the pentagon-counting maps they define, and the fact
that these maps intertwine the unblocked differentials depend on nothing else. Validated
commutation data (`TauCeti.GridDiagram.ColumnCommutationData`) extends a turn by the second
intersection and the placement of the markings in the two bigons, which the homotopy inverse of a
commutation uses. -/
@[ext]
structure ColumnTurn (n : ℕ) where
  /-- The first of the two adjacent columns being exchanged. -/
  column : Fin n
  /-- The square row containing the distinguished intersection used by the pentagon maps. -/
  turnRow : Fin n
  /-- The adjacent columns are distinct. -/
  column_ne_next : column ≠ finRotate n column

/-- A grid with a turn for exchanging two adjacent columns has at least two columns. -/
theorem ColumnTurn.one_lt (C : ColumnTurn n) : 1 < n := by
  by_contra h
  exact C.column_ne_next (Fin.ext (by
    have := C.column.isLt
    have := (finRotate n C.column).isLt
    omega))

/-- The turn at the same pair of columns as `C`, turning in row `t` instead.

It is reducible, so that the pentagons of this turn are the pentagons at the column `C.column`
turning in row `t`. -/
abbrev ColumnTurn.withTurnRow (C : ColumnTurn n) (t : Fin n) : ColumnTurn n :=
  ⟨C.column, t, C.column_ne_next⟩

/-- The turn in another row exchanges the same columns. -/
@[simp]
theorem ColumnTurn.withTurnRow_column (C : ColumnTurn n) (t : Fin n) :
    (C.withTurnRow t).column = C.column :=
  (rfl)

/-- The turn in row `t` turns in row `t`. -/
@[simp]
theorem ColumnTurn.withTurnRow_turnRow (C : ColumnTurn n) (t : Fin n) :
    (C.withTurnRow t).turnRow = t :=
  (rfl)

/-- Validated geometric data for a column commutation.

The column `column` and its cyclic successor are distinct and non-interleaving. The curves in the
combined diagram meet in the square rows `turnRow` and `oppositeTurnRow`. Going upwards from the
opposite turn to `turnRow` gives the bigon containing both markings of `column`; going upwards
from `turnRow` to the opposite turn gives the bigon containing both markings of the successor.
At an intersection row, which side of the intersection contains a marking is determined by its
column, so the terminal row of either discrete interval is admitted. -/
structure ColumnCommutationData (G : GridDiagram n) extends ColumnTurn n where
  /-- The square row containing the other intersection of the two vertical curves. -/
  oppositeTurnRow : Fin n
  /-- The two marking segments satisfy the hypothesis for a column commutation. -/
  noninterleaving : ColumnsNoninterleaving G column (finRotate n column)
  /-- The `O`-marking of the first column lies in the bigon below the distinguished turn. -/
  O_column_below : G.O column ∈ insert turnRow (Grid.cIco oppositeTurnRow turnRow)
  /-- The `X`-marking of the first column lies in the bigon below the distinguished turn. -/
  X_column_below : G.X column ∈ insert turnRow (Grid.cIco oppositeTurnRow turnRow)
  /-- The `O`-marking of the successor column lies in the bigon above the distinguished turn. -/
  O_next_above :
    G.O (finRotate n column) ∈ insert oppositeTurnRow (Grid.cIco turnRow oppositeTurnRow)
  /-- The `X`-marking of the successor column lies in the bigon above the distinguished turn. -/
  X_next_above :
    G.X (finRotate n column) ∈ insert oppositeTurnRow (Grid.cIco turnRow oppositeTurnRow)

namespace ColumnCommutationData

variable {G : GridDiagram n}

/-- Validated column-commutation data is in particular a turn, so the pentagon maps of a turn
apply to it. -/
instance : CoeOut (ColumnCommutationData G) (ColumnTurn n) :=
  ⟨toColumnTurn⟩

/-- Two validated column commutations are equal when their geometric data agree. -/
@[ext]
theorem ext {C D : ColumnCommutationData G} (hcolumn : C.column = D.column)
    (hturnRow : C.turnRow = D.turnRow)
    (hoppositeTurnRow : C.oppositeTurnRow = D.oppositeTurnRow) : C = D := by
  obtain ⟨⟨⟩⟩ := C
  obtain ⟨⟨⟩⟩ := D
  simp_all

private theorem hext {G H : GridDiagram n} {C : ColumnCommutationData G}
    {D : ColumnCommutationData H} (hdiagram : G = H) (hcolumn : C.column = D.column)
    (hturnRow : C.turnRow = D.turnRow)
    (hoppositeTurnRow : C.oppositeTurnRow = D.oppositeTurnRow) : HEq C D := by
  subst H
  exact heq_of_eq (ext hcolumn hturnRow hoppositeTurnRow)

/-- The two intersection rows of validated commutation data are distinct: otherwise both
markings of the first column would occupy the same square. -/
theorem turnRow_ne_oppositeTurnRow (C : ColumnCommutationData G) :
    C.turnRow ≠ C.oppositeTurnRow := by
  intro h
  have hO := C.O_column_below
  have hX := C.X_column_below
  rw [← h] at hO hX
  simp only [Grid.cIco_self, Finset.mem_insert, Finset.notMem_empty, or_false] at hO hX
  exact G.disjoint C.column (hO.trans hX.symm)

/-- Validated column-commutation data determines an elementary column commutation. -/
theorem isColumnCommutation (C : ColumnCommutationData G) :
    IsColumnCommutation G (G.swapColumns C.column (finRotate n C.column)) :=
  G.isColumnCommutation_swapColumns C.column C.column_ne_next C.noninterleaving

/-- The validated data for the reverse column commutation, using the other intersection as its
distinguished turn. -/
def reverse (C : ColumnCommutationData G) :
    ColumnCommutationData (G.swapColumns C.column (finRotate n C.column)) where
  column := C.column
  turnRow := C.oppositeTurnRow
  oppositeTurnRow := C.turnRow
  column_ne_next := C.column_ne_next
  noninterleaving := by
    simpa [columnsNoninterleaving_comm] using C.noninterleaving
  O_column_below := by
    simpa using C.O_next_above
  X_column_below := by
    simpa using C.X_next_above
  O_next_above := by
    simpa using C.O_column_below
  X_next_above := by
    simpa using C.X_column_below

/-- Reversing commutation data preserves the first column. -/
@[simp]
theorem reverse_column (C : ColumnCommutationData G) : C.reverse.column = C.column :=
  (rfl)

/-- Reversing commutation data uses the other intersection as its distinguished turn. -/
@[simp]
theorem reverse_turnRow (C : ColumnCommutationData G) : C.reverse.turnRow = C.oppositeTurnRow :=
  (rfl)

/-- Reversing commutation data makes the old distinguished turn the other intersection. -/
@[simp]
theorem reverse_oppositeTurnRow (C : ColumnCommutationData G) :
    C.reverse.oppositeTurnRow = C.turnRow :=
  (rfl)

/-- Reversing validated commutation data twice recovers the original data. -/
@[simp]
theorem reverse_reverse (C : ColumnCommutationData G) :
    _root_.cast (congrArg ColumnCommutationData (by simp)) C.reverse.reverse = C := by
  rw [eq_comm, eq_cast_iff_heq]
  apply HEq.symm
  apply hext (by simp) <;> simp

/-- Validated commutation data for every adjacent non-interleaving pair of columns.

The two rows of the markings of `a` serve as the turn rows. Non-interleaving puts both markings
of the successor column on one side of them, which fixes which of the two rows is the
distinguished turn. -/
noncomputable def ofNoninterleaving (a : Fin n) (ha : a ≠ finRotate n a)
    (hG : ColumnsNoninterleaving G a (finRotate n a)) : ColumnCommutationData G := by
  classical
  have hOX := G.disjoint a
  have hb := ((columnsNoninterleaving_iff G _ _).mp hG).2
  simp only [mem_columnArc] at hb
  exact if h : G.O (finRotate n a) ∈ Grid.cIoo (G.O a) (G.X a) then
    { column := a
      turnRow := G.O a
      oppositeTurnRow := G.X a
      column_ne_next := ha
      noninterleaving := hG
      O_column_below := Finset.mem_insert_self _ _
      X_column_below := Finset.mem_insert_of_mem (Grid.left_mem_cIco hOX.symm)
      O_next_above := Finset.mem_insert_of_mem (Grid.cIoo_subset_cIco _ _ h)
      X_next_above := Finset.mem_insert_of_mem (Grid.cIoo_subset_cIco _ _ (hb.mp h)) }
  else
    have memOpposite {x : Fin n} (hx : x ∉ Grid.cIoo (G.O a) (G.X a)) :
        x ∈ insert (G.O a) (Grid.cIco (G.X a) (G.O a)) := by
      rcases (Grid.not_mem_cIoo_iff hOX).mp hx with hx | hx | hx
      · rw [hx]
        exact Finset.mem_insert_self _ _
      · rw [hx]
        exact Finset.mem_insert_of_mem (Grid.left_mem_cIco hOX.symm)
      · exact Finset.mem_insert_of_mem (Grid.cIoo_subset_cIco _ _ hx)
    { column := a
      turnRow := G.X a
      oppositeTurnRow := G.O a
      column_ne_next := ha
      noninterleaving := hG
      O_column_below := Finset.mem_insert_of_mem (Grid.left_mem_cIco hOX)
      X_column_below := Finset.mem_insert_self _ _
      O_next_above := memOpposite h
      X_next_above := memOpposite (mt hb.mpr h) }

/-- The data built from a non-interleaving pair commutes the given column. -/
@[simp]
theorem ofNoninterleaving_column (a : Fin n) (ha : a ≠ finRotate n a)
    (hG : ColumnsNoninterleaving G a (finRotate n a)) :
    (ofNoninterleaving a ha hG).column = a := by
  unfold ofNoninterleaving
  split_ifs <;> rfl

/-- The distinguished turn of the data built from a non-interleaving pair is not in the row of the
`X`-marking of the successor column. -/
theorem ofNoninterleaving_turnRow_ne {a : Fin n} (ha : a ≠ finRotate n a)
    (hG : ColumnsNoninterleaving G a (finRotate n a)) :
    (ofNoninterleaving a ha hG).turnRow ≠ G.X (finRotate n a) := by
  unfold ofNoninterleaving
  split_ifs with h
  · have hb := ((columnsNoninterleaving_iff G _ _).mp hG).2
    simp only [mem_columnArc] at hb
    exact Ne.symm (Grid.ne_left_of_mem_cIoo (hb.mp h))
  · exact fun h => ha (G.X.toPerm.injective h)

end ColumnCommutationData

/-- Every elementary column commutation is realised by validated column-commutation data. -/
theorem isColumnCommutation_iff_exists_columnCommutationData {G G' : GridDiagram n} :
    IsColumnCommutation G G' ↔
      ∃ C : ColumnCommutationData G, G' = G.swapColumns C.column (finRotate n C.column) := by
  constructor
  · rintro ⟨a, ha, hG, rfl⟩
    exact ⟨.ofNoninterleaving a ha hG, by rw [ColumnCommutationData.ofNoninterleaving_column]⟩
  · rintro ⟨C, rfl⟩
    exact C.isColumnCommutation

/-- An elementary column commutation is reversible. -/
theorem isColumnCommutation_comm {G G' : GridDiagram n} :
    IsColumnCommutation G G' ↔ IsColumnCommutation G' G := by
  constructor
  · rintro ⟨a, ha, hnon, rfl⟩
    refine ⟨a, ha, ?_, by simp⟩
    simpa [columnsNoninterleaving_comm] using hnon
  · rintro ⟨a, ha, hnon, rfl⟩
    refine ⟨a, ha, ?_, by simp⟩
    simpa [columnsNoninterleaving_comm] using hnon

/-- Two grid diagrams differ by one elementary row commutation.

The rows are consecutive in the cyclic order on `Fin n`, have non-interleaving marking
segments in the source diagram, and are swapped to obtain the target diagram.

As for `TauCeti.GridDiagram.IsColumnCommutation`, this includes some exchanges of rows with an `X`
and an `O` in the same column, which Ozsváth–Stipsicz–Szabó call switches. -/
def IsRowCommutation (G G' : GridDiagram n) : Prop :=
  ∃ a : Fin n, a ≠ finRotate n a ∧
    RowsNoninterleaving G a (finRotate n a) ∧
      G' = G.swapRows a (finRotate n a)

/-- Characterization of an elementary row commutation by its exchanged rows. -/
theorem isRowCommutation_iff (G G' : GridDiagram n) :
    IsRowCommutation G G' ↔
      ∃ a : Fin n, a ≠ finRotate n a ∧
        RowsNoninterleaving G a (finRotate n a) ∧
          G' = G.swapRows a (finRotate n a) :=
  Iff.rfl

/-- Swapping a cyclically adjacent non-interleaving pair of rows is a row commutation. -/
theorem isRowCommutation_swapRows (G : GridDiagram n) (a : Fin n)
    (ha : a ≠ finRotate n a) (hG : RowsNoninterleaving G a (finRotate n a)) :
    IsRowCommutation G (G.swapRows a (finRotate n a)) :=
  ⟨a, ha, hG, rfl⟩

/-- An elementary row commutation is reversible. -/
theorem isRowCommutation_comm {G G' : GridDiagram n} :
    IsRowCommutation G G' ↔ IsRowCommutation G' G := by
  constructor
  · rintro ⟨a, ha, hnon, rfl⟩
    refine ⟨a, ha, ?_, by simp⟩
    simpa [rowsNoninterleaving_comm] using hnon
  · rintro ⟨a, ha, hnon, rfl⟩
    refine ⟨a, ha, ?_, by simp⟩
    simpa [rowsNoninterleaving_comm] using hnon

/-- Diagonal reflection turns a row commutation into a column commutation. -/
@[simp]
theorem isRowCommutation_transpose (G G' : GridDiagram n) :
    IsRowCommutation G.transpose G'.transpose ↔ IsColumnCommutation G G' := by
  constructor
  · rintro ⟨a, ha, hnon, hswap⟩
    refine ⟨a, ha, ?_, ?_⟩
    · simpa using hnon
    · have := congrArg GridDiagram.transpose hswap
      simpa using this
  · rintro ⟨a, ha, hnon, hswap⟩
    refine ⟨a, ha, ?_, ?_⟩
    · simpa using hnon
    · simpa using congrArg GridDiagram.transpose hswap

/-- Diagonal reflection turns a column commutation into a row commutation. -/
@[simp]
theorem isColumnCommutation_transpose (G G' : GridDiagram n) :
    IsColumnCommutation G.transpose G'.transpose ↔ IsRowCommutation G G' := by
  constructor
  · rintro ⟨a, ha, hnon, hswap⟩
    refine ⟨a, ha, ?_, ?_⟩
    · simpa using hnon
    · have := congrArg GridDiagram.transpose hswap
      simpa using this
  · rintro ⟨a, ha, hnon, hswap⟩
    refine ⟨a, ha, ?_, ?_⟩
    · simpa using hnon
    · simpa using congrArg GridDiagram.transpose hswap

/-- One elementary grid commutation, either of rows or of columns. -/
def IsCommutation (G G' : GridDiagram n) : Prop :=
  IsRowCommutation G G' ∨ IsColumnCommutation G G'

/-- A commutation is either an elementary row commutation or an elementary column
commutation. -/
theorem isCommutation_iff (G G' : GridDiagram n) :
    IsCommutation G G' ↔ IsRowCommutation G G' ∨ IsColumnCommutation G G' :=
  Iff.rfl

/-- The elementary grid commutation relation is symmetric. -/
theorem isCommutation_comm {G G' : GridDiagram n} :
    IsCommutation G G' ↔ IsCommutation G' G := by
  unfold IsCommutation
  rw [isRowCommutation_comm,
    isColumnCommutation_comm]

/-- Diagonal reflection preserves the elementary commutation relation, exchanging row and
column moves. -/
@[simp]
theorem isCommutation_transpose (G G' : GridDiagram n) :
    IsCommutation G.transpose G'.transpose ↔ IsCommutation G G' := by
  unfold IsCommutation
  rw [isRowCommutation_transpose, isColumnCommutation_transpose, or_comm]

/-- **Row commutations from column commutations.** A function on grid diagrams that is
invariant under the diagonal reflection and under column commutations is invariant under every
commutation: the reflection turns a row commutation into a column commutation. -/
theorem IsCommutation.apply_eq_of_transpose {α : Sort*} (f : GridDiagram n → α)
    (htranspose : ∀ H : GridDiagram n, f H.transpose = f H)
    (hcolumn : ∀ {H H' : GridDiagram n}, IsColumnCommutation H H' → f H = f H')
    {G G' : GridDiagram n} (h : IsCommutation G G') : f G = f G' := by
  rcases h with h | h
  · rw [← htranspose G, ← htranspose G']
    exact hcolumn ((isColumnCommutation_transpose G G').mpr h)
  · exact hcolumn h

end GridDiagram

end TauCeti
