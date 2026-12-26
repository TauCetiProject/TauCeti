/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Schensted.Basic
public import TauCeti.Combinatorics.Young.Diagram

/-!
# The shape of a list of tableau rows

A list of rows satisfying `List.IsTableauRows` has weakly decreasing positive row lengths, so it
determines a Young diagram `List.tableauShape`. Its row lengths are the lengths of the rows
(`List.rowLens_tableauShape`, `List.rowLen_tableauShape`), its first column has as many cells as
there are rows (`List.colLen_zero_tableauShape`) and its number of cells is the number of entries
(`List.card_tableauShape`).
-/

public section

namespace List

/-- The Young diagram whose row lengths are the lengths of a semistandard list of tableau rows. -/
def tableauShape {α : Type*} [Preorder α]
    (rows : List (List α)) (hrows : rows.IsTableauRows) : YoungDiagram :=
  YoungDiagram.ofRowLens (rows.map length) hrows.sortedGE_map_length

/-- The row lengths of the shape inferred from tableau rows are the lengths of those rows. -/
@[simp]
theorem rowLens_tableauShape {α : Type*} [Preorder α]
    (rows : List (List α)) (hrows : rows.IsTableauRows) :
    (tableauShape rows hrows).rowLens = rows.map length := by
  apply YoungDiagram.rowLens_ofRowLens_eq_self
  intro k hk
  obtain ⟨row, hrow, rfl⟩ := mem_map.mp hk
  exact List.length_pos_iff.mpr fun hnil => hrows.nil_notMem (hnil ▸ hrow)

/-- Row `i` of the shape inferred from tableau rows is as long as the `i`-th of those rows, rows
beyond the last one being read as empty. -/
@[simp]
theorem rowLen_tableauShape {α : Type*} [Preorder α]
    (rows : List (List α)) (hrows : rows.IsTableauRows) (i : ℕ) :
    (tableauShape rows hrows).rowLen i = (rows.getD i []).length := by
  rw [← YoungDiagram.getD_rowLens, rowLens_tableauShape]
  exact getD_map rows [] length

/-- The first column of the shape inferred from tableau rows has as many cells as there are
rows. -/
@[simp]
theorem colLen_zero_tableauShape {α : Type*} [Preorder α]
    (rows : List (List α)) (hrows : rows.IsTableauRows) :
    (tableauShape rows hrows).colLen 0 = rows.length := by
  rw [← YoungDiagram.length_rowLens, rowLens_tableauShape, length_map]

/-- The number of cells in the shape inferred from tableau rows is the length of their
flattening. -/
@[simp]
theorem card_tableauShape {α : Type*} [Preorder α]
    (rows : List (List α)) (hrows : rows.IsTableauRows) :
    (tableauShape rows hrows).card = rows.flatten.length := by
  rw [← YoungDiagram.sum_rowLens_eq_card, rowLens_tableauShape, length_flatten]

end List
