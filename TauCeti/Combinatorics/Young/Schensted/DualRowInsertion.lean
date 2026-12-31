/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Schensted.Basic

/-!
# Dual row insertion

Dual row insertion is Schensted's row insertion with the strict comparison replaced by the weak
one: a letter `x` inserted into a row replaces the leftmost entry at least `x`, and the replaced
entry is inserted into the next row. Ordinary insertion allows equal letters in a row but not in a
column; dual insertion allows them in a column but not in a row. It is the insertion of the dual
Robinson--Schensted--Knuth correspondence between `0`-`1` matrices and pairs of tableaux of
transposed shapes, and, applied to the list of columns of a tableau, it is column insertion.

The lists of rows it acts on are the *dual tableaux* `List.IsDualTableauRows`: the rows strictly
increase and the columns weakly increase, so exchanging rows and columns gives a semistandard
tableau.

Both insertions are cases of `TauCeti.rowInsertBy`, insertion for a general comparison, whose
properties give the letters, the shape and the column condition of the result. Moreover, dual
insertion is ordinary insertion for a finer order of the letters, in which equal letters increase
from each row to the lower ones and the inserted letter is the least of its kind
(`TauCeti.dualRowInsert_map_eq_map_rowInsert`).

Reverse dual insertion removes the last entry of a given row and moves it up, each letter replacing
the last entry at most it in the row above. From a corner of a dual tableau it undoes dual
insertion, so dual insertion is a bijection from the pairs of a dual tableau and a letter onto the
dual tableaux with a chosen corner. These facts too are deduced from those for a general comparison.

## Main definitions

* `List.IsRowWeaklyAbove`: one row can sit directly on top of another in a dual tableau.
* `List.IsDualTableauRows`: the rows of a dual tableau.
* `TauCeti.dualRowBump`: dual insertion of a letter into one row.
* `TauCeti.dualRowInsert`: dual row insertion of a letter into a list of rows.
* `TauCeti.dualRowInsertIndex`: the row in which dual row insertion adds its new cell.
* `TauCeti.reverseDualRowBump`: reverse dual insertion of a letter into one row.
* `TauCeti.reverseDualRowInsert`: reverse dual row insertion from the end of a given row.
* `TauCeti.dualRowInsertEquiv`: dual row insertion as a bijection onto dual tableaux with a chosen
  corner.

## Main results

* `TauCeti.dualRowInsert_map`: dual row insertion commutes with a monotone relabelling,
  provided that the fibres satisfy the stated order conditions.
* `TauCeti.dualRowInsert_map_eq_map_rowInsert`: dual row insertion as ordinary row insertion.
* `List.IsDualTableauRows.dualRowInsert`: dual row insertion preserves dual tableaux.
* `TauCeti.length_getD_dualRowInsert`, `TauCeti.length_getD_succ_dualRowInsertIndex_lt`: it adds
  one cell, at a corner of the new shape.
* `TauCeti.reverseDualRowInsert_dualRowInsert`, `TauCeti.dualRowInsert_reverseDualRowInsert`: dual
  row insertion and reverse dual row insertion undo each other.

## References

* D. E. Knuth, *Permutations, matrices, and generalized Young tableaux*, Pacific J. Math. 34
  (1970), 709--727.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  Section 7.14.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. `List.IsRowWeaklyAbove` and
  `List.IsDualTableauRows` are its `EnumerativeCombinatorics.WBelow` and
  `EnumerativeCombinatorics.IsDualRows`, and `List.IsDualTableauRows.dualRowInsert` is its
  `EnumerativeCombinatorics.isDualRows_rowInsertBy`. `TauCeti.reverseDualRowInsert` and
  `TauCeti.reverseDualRowInsert_dualRowInsert` are its
  `EnumerativeCombinatorics.reverseDualRowInsert` and
  `EnumerativeCombinatorics.reverseDualRowInsert_rowInsertBy`, and its
  `EnumerativeCombinatorics.rowInsertBy_reverseDualRowInsert` contains both
  `List.IsDualTableauRows.reverseDualRowInsert` and `TauCeti.dualRowInsert_reverseDualRowInsert`.
  All are in `EnumerativeCombinatorics/YoungTableau/DualRSK/Insertion.lean`. There the entries are
  natural numbers, and the proofs are by the columns of the bumped entries; here the entries lie in
  any linear order, and the proofs are those for a general comparison.
-/

public section

namespace List

variable {α : Type*}

/-- The row `upper` can sit directly on top of the row `lower` in a dual tableau: `lower` is no
longer than `upper`, and each entry of `lower` is at least the entry of `upper` above it. This is
`List.IsRowAboveBy` for the relation `≤`. -/
abbrev IsRowWeaklyAbove [LE α] : List α → List α → Prop := IsRowAboveBy (· ≤ ·)

/-- The rows, listed from top to bottom, of a dual tableau: every row is nonempty and strictly
increasing, and every row sits on top of the next one in the sense of `List.IsRowWeaklyAbove`. So
the row lengths weakly decrease and the columns weakly increase. -/
@[mk_iff]
structure IsDualTableauRows [Preorder α] (rows : List (List α)) : Prop where
  /-- No row is empty. -/
  nil_notMem : [] ∉ rows
  /-- Every row is strictly increasing. -/
  sortedLT : ∀ row ∈ rows, row.SortedLT
  /-- Every row sits on top of the next one. -/
  isChain : rows.IsChain IsRowWeaklyAbove

/-- The tableaux for the comparison `≤` are the dual tableaux. -/
theorem isTableauRowsBy_le_iff [LinearOrder α] {rows : List (List α)} :
    rows.IsTableauRowsBy (· ≤ ·) ↔ rows.IsDualTableauRows := by
  simp only [isTableauRowsBy_iff, isDualTableauRows_iff, not_le, sortedLT_iff_pairwise]

variable [Preorder α]

/-- The empty dual tableau. -/
@[simp]
theorem isDualTableauRows_nil : IsDualTableauRows ([] : List (List α)) :=
  ⟨by simp, by simp, .nil⟩

/-- A dual tableau is a nonempty strictly increasing first row on top of a dual tableau. -/
theorem isDualTableauRows_cons {row : List α} {rows : List (List α)} :
    IsDualTableauRows (row :: rows) ↔ row ≠ [] ∧ row.SortedLT ∧
      row.IsRowWeaklyAbove (rows.headD []) ∧ IsDualTableauRows rows := by
  rw [isDualTableauRows_iff, isDualTableauRows_iff, mem_cons, not_or, eq_comm, forall_mem_cons,
    isChain_isRowAboveBy_cons]
  tauto

/-- Deleting the first row of a dual tableau leaves a dual tableau. -/
theorem IsDualTableauRows.tail {row : List α} {rows : List (List α)}
    (h : IsDualTableauRows (row :: rows)) : IsDualTableauRows rows :=
  (isDualTableauRows_cons.mp h).2.2.2

/-- The row lengths of a dual tableau form a weakly decreasing list. -/
theorem IsDualTableauRows.sortedGE_map_length {rows : List (List α)} (h : IsDualTableauRows rows) :
    (rows.map List.length).SortedGE :=
  h.isChain.sortedGE_map_length_of_isRowAboveBy

/-- Each row of a dual tableau strictly increases. Rows beyond the last one are read as empty. -/
theorem IsDualTableauRows.sortedLT_getD {rows : List (List α)} (h : IsDualTableauRows rows)
    (i : ℕ) : (rows.getD i []).SortedLT :=
  getD_of_forall_mem sortedLT_nil h.sortedLT i

/-- Each row of a dual tableau sits on top of the next one. Rows beyond the last one are read as
empty. -/
theorem IsDualTableauRows.isRowWeaklyAbove_getD {rows : List (List α)}
    (h : IsDualTableauRows rows) (i : ℕ) :
    (rows.getD i []).IsRowWeaklyAbove (rows.getD (i + 1) []) :=
  h.isChain.isRowAboveBy_getD i

/-- The row lengths of a dual tableau weakly decrease. Rows beyond the last one are read as
empty. -/
theorem IsDualTableauRows.length_getD_succ_le {rows : List (List α)} (h : IsDualTableauRows rows)
    (i : ℕ) : (rows.getD (i + 1) []).length ≤ (rows.getD i []).length :=
  (h.isRowWeaklyAbove_getD i).length_le

end List

namespace TauCeti

open List

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-! ### Dual bumping in one row -/

/-- Insert a letter into a row, bumping its first entry at least that letter. If every entry is
smaller, append the letter. The second component is the letter to insert into the next row, if
any. -/
def dualRowBump (x : α) (row : List α) : List α × Option α := bumpFirst (x ≤ ·) x row

/-- Dual bumping replaces the first entry at least the inserted letter. -/
theorem dualRowBump_def (x : α) (row : List α) :
    dualRowBump x row = bumpFirst (x ≤ ·) x row := (rfl)

@[simp]
theorem dualRowBump_nil (x : α) : dualRowBump x [] = ([x], none) := bumpFirst_nil _ x

/-- Dual bumping stops at the first entry at least the inserted letter. -/
theorem dualRowBump_cons (x y : α) (row : List α) :
    dualRowBump x (y :: row) = if x ≤ y then (x :: row, some y) else
      (y :: (dualRowBump x row).1, (dualRowBump x row).2) := bumpFirst_cons _ x y row

/-- An entry smaller than the inserted letter is passed without changing it. -/
@[simp]
theorem dualRowBump_cons_of_lt {x y : α} (row : List α) (h : y < x) :
    dualRowBump x (y :: row) = (y :: (dualRowBump x row).1, (dualRowBump x row).2) :=
  bumpFirst_cons_of_neg x row h.not_ge

/-- An entry at least the inserted letter is replaced and bumped. -/
@[simp]
theorem dualRowBump_cons_of_le {x y : α} (row : List α) (h : x ≤ y) :
    dualRowBump x (y :: row) = (x :: row, some y) :=
  bumpFirst_cons_of_pos x row h

/-- A prefix whose letters are smaller than the inserted letter is unchanged. -/
theorem dualRowBump_append (x : α) (before row : List α) (h : ∀ z ∈ before, z < x) :
    dualRowBump x (before ++ row) =
      (before ++ (dualRowBump x row).1, (dualRowBump x row).2) :=
  bumpFirst_append x before row fun z hz => (h z hz).not_ge

/-- Appending occurs precisely when all existing letters are smaller than the inserted letter. -/
@[simp]
theorem dualRowBump_snd_eq_none_iff (x : α) (row : List α) :
    (dualRowBump x row).2 = none ↔ ∀ z ∈ row, z < x := by
  simp [dualRowBump_def]

/-- If nothing is bumped, the output row is the original row with the inserted letter appended. -/
theorem dualRowBump_of_forall_lt (x : α) (row : List α) (h : ∀ z ∈ row, z < x) :
    dualRowBump x row = (row ++ [x], none) :=
  bumpFirst_of_forall_not x row fun z hz => (h z hz).not_ge

/-- The full characterization of a dual bump: a prefix smaller than `x` is followed by the first
entry `y ≥ x`, and only that entry is replaced. No ordering hypothesis on the row is needed. -/
theorem dualRowBump_eq_some_iff (x y : α) (row result : List α) :
    dualRowBump x row = (result, some y) ↔
      ∃ before after, row = before ++ y :: after ∧ result = before ++ x :: after ∧
        (∀ z ∈ before, z < x) ∧ x ≤ y := by
  simp only [dualRowBump_def, bumpFirst_eq_some_iff, not_le]

/-- The bumped letter was an entry of the original row. -/
theorem mem_of_dualRowBump_snd_eq_some {x y : α} {row : List α}
    (h : (dualRowBump x row).2 = some y) : y ∈ row := by
  rw [dualRowBump_def] at h
  exact mem_of_bumpFirst_snd_eq_some h

/-- A bumped letter is at least the inserted letter. -/
theorem le_of_dualRowBump_snd_eq_some {x y : α} {row : List α}
    (h : (dualRowBump x row).2 = some y) : x ≤ y := by
  rw [dualRowBump_def] at h
  exact of_bumpFirst_snd_eq_some h

/-- Dual bumping conserves the letters: the changed row together with the bumped letter has the
content of the original row together with the inserted letter. -/
theorem dualRowBump_perm (x : α) (row : List α) :
    ((dualRowBump x row).1 ++ (dualRowBump x row).2.toList).Perm (x :: row) :=
  bumpFirst_perm (x ≤ ·) x row

/-- A dual bump preserves row length; appending increases it by one. -/
theorem length_dualRowBump (x : α) (row : List α) :
    (dualRowBump x row).1.length + (dualRowBump x row).2.toList.length = row.length + 1 :=
  length_bumpFirst (x ≤ ·) x row

/-- Dual inserting into a strictly increasing row preserves strict increase, whether or not the
letter already occurs in the row. -/
theorem sortedLT_dualRowBump (x : α) {row : List α} (hrow : row.SortedLT) :
    (dualRowBump x row).1.SortedLT :=
  (pairwise_bumpFirst x hrow.pairwise (fun _ _ => lt_of_not_ge)
    fun _ _ _ _ h => h.trans_lt).sortedLT

/-! ### Reverse dual bumping in one row -/

/-- Reverse dual insert a letter into a row, replacing and returning its last entry at most that
letter. If every entry is larger, prepend the letter and return `none`. -/
def reverseDualRowBump (y : α) (row : List α) : List α × Option α := bumpLast (· ≤ y) y row

/-- Reverse dual bumping replaces the last entry at most the incoming letter. -/
theorem reverseDualRowBump_def (y : α) (row : List α) :
    reverseDualRowBump y row = bumpLast (· ≤ y) y row := (rfl)

@[simp]
theorem reverseDualRowBump_nil (y : α) : reverseDualRowBump y [] = ([y], none) := bumpLast_nil _ y

/-- A suffix whose letters are larger than the incoming letter is unchanged. -/
theorem reverseDualRowBump_append (y : α) (row after : List α) (h : ∀ z ∈ after, y < z) :
    reverseDualRowBump y (row ++ after) =
      ((reverseDualRowBump y row).1 ++ after, (reverseDualRowBump y row).2) :=
  bumpLast_append y row after fun z hz => (h z hz).not_ge

/-- A final entry larger than the incoming letter is passed without changing it. -/
@[simp]
theorem reverseDualRowBump_append_singleton_of_lt {x y : α} (row : List α) (h : y < x) :
    reverseDualRowBump y (row ++ [x]) =
      ((reverseDualRowBump y row).1 ++ [x], (reverseDualRowBump y row).2) :=
  bumpLast_append_singleton_of_neg y row h.not_ge

/-- A final entry at most the incoming letter is replaced and returned. -/
@[simp]
theorem reverseDualRowBump_append_singleton_of_le {x y : α} (row : List α) (h : x ≤ y) :
    reverseDualRowBump y (row ++ [x]) = (row ++ [y], some x) :=
  bumpLast_append_singleton_of_pos y row h

/-- Reverse dual bumping prepends precisely when all entries are larger than the incoming letter. -/
@[simp]
theorem reverseDualRowBump_snd_eq_none_iff (y : α) (row : List α) :
    (reverseDualRowBump y row).2 = none ↔ ∀ z ∈ row, y < z := by
  simp [reverseDualRowBump_def]

/-- With no entry to replace, reverse dual bumping prepends the incoming letter. -/
theorem reverseDualRowBump_of_forall_lt (y : α) (row : List α) (h : ∀ z ∈ row, y < z) :
    reverseDualRowBump y row = (y :: row, none) :=
  bumpLast_of_forall_not y row fun z hz => (h z hz).not_ge

/-- The full characterization of a reverse dual bump: an entry `x ≤ y` is followed by a suffix of
entries larger than `y`, and only that entry is replaced. No ordering hypothesis on the row is
needed. -/
theorem reverseDualRowBump_eq_some_iff (x y : α) (row result : List α) :
    reverseDualRowBump y row = (result, some x) ↔
      ∃ before after, row = before ++ x :: after ∧ result = before ++ y :: after ∧
        (∀ z ∈ after, y < z) ∧ x ≤ y := by
  simp only [reverseDualRowBump_def, bumpLast_eq_some_iff, not_le]

/-- Reverse dual bumping into a strictly increasing row preserves strict increase, whether or not
the letter already occurs in the row. -/
theorem sortedLT_reverseDualRowBump (y : α) {row : List α} (hrow : row.SortedLT) :
    (reverseDualRowBump y row).1.SortedLT :=
  (pairwise_bumpLast y hrow.pairwise (fun _ _ => lt_of_not_ge)
    fun _ _ _ _ h h' => h'.trans_le h).sortedLT

/-- Reverse dual bumping undoes a dual bump in a strictly increasing row. -/
theorem reverseDualRowBump_dualRowBump_of_sortedLT (x y : α) {row : List α} (hrow : row.SortedLT)
    (hbump : (dualRowBump x row).2 = some y) :
    reverseDualRowBump y (dualRowBump x row).1 = (row, some x) := by
  rw [dualRowBump_def] at hbump ⊢
  exact (hrow.pairwise.imp not_le_of_gt).bumpLast_bumpFirst hbump

/-- Dual bumping undoes a reverse dual bump in a strictly increasing row. -/
theorem dualRowBump_reverseDualRowBump_of_sortedLT (x y : α) {row : List α} (hrow : row.SortedLT)
    (hbump : (reverseDualRowBump y row).2 = some x) :
    dualRowBump x (reverseDualRowBump y row).1 = (row, some y) := by
  rw [reverseDualRowBump_def] at hbump ⊢
  exact (hrow.pairwise.imp not_le_of_gt).bumpFirst_bumpLast hbump

/-! ### Dual row insertion -/

/-- **Dual row insertion** of a letter `x` into a list of rows: insert `x` into the first row by
`TauCeti.dualRowBump`, insert the bumped letter into the next row, and so on, until a letter is
appended at the end of a row, possibly a new last row. -/
def dualRowInsert (x : α) (rows : List (List α)) : List (List α) := rowInsertBy (· ≤ ·) x rows

/-- Dual row insertion is the insertion that bumps the first entry of each row at least the inserted
letter. -/
theorem dualRowInsert_def (x : α) (rows : List (List α)) :
    dualRowInsert x rows = rowInsertBy (· ≤ ·) x rows := (rfl)

/-- The index of the row in which `TauCeti.dualRowInsert x T` adds its new cell. -/
def dualRowInsertIndex (x : α) (rows : List (List α)) : ℕ := rowInsertIndexBy (· ≤ ·) x rows

/-- The new cell of dual row insertion is that of the insertion bumping entries at least the
inserted letter. -/
theorem dualRowInsertIndex_def (x : α) (rows : List (List α)) :
    dualRowInsertIndex x rows = rowInsertIndexBy (· ≤ ·) x rows := (rfl)

/-- Dual inserting into the empty dual tableau gives a one-cell dual tableau. -/
@[simp]
theorem dualRowInsert_nil (x : α) : dualRowInsert x [] = [[x]] := rowInsertBy_nil _ x

/-- Dual inserting into the empty dual tableau adds its cell in the first row. -/
@[simp]
theorem dualRowInsertIndex_nil (x : α) : dualRowInsertIndex x [] = 0 := rowInsertIndexBy_nil _ x

/-- If nothing is bumped from the first row, dual insertion stops there. -/
theorem dualRowInsert_cons_of_eq_none {x : α} {row : List α} (rows : List (List α))
    (h : (dualRowBump x row).2 = none) :
    dualRowInsert x (row :: rows) = (dualRowBump x row).1 :: rows := by
  rw [dualRowBump_def] at h ⊢
  exact rowInsertBy_cons_of_eq_none rows h

/-- A letter bumped from the first row is dual inserted into the remaining rows. -/
theorem dualRowInsert_cons_of_eq_some {x y : α} {row : List α} (rows : List (List α))
    (h : (dualRowBump x row).2 = some y) :
    dualRowInsert x (row :: rows) = (dualRowBump x row).1 :: dualRowInsert y rows := by
  rw [dualRowBump_def] at h ⊢
  exact rowInsertBy_cons_of_eq_some rows h

/-- If nothing is bumped from the first row, the new cell is in the first row. -/
theorem dualRowInsertIndex_cons_of_eq_none {x : α} {row : List α} (rows : List (List α))
    (h : (dualRowBump x row).2 = none) : dualRowInsertIndex x (row :: rows) = 0 := by
  rw [dualRowBump_def] at h
  exact rowInsertIndexBy_cons_of_eq_none rows h

/-- If a letter is bumped from the first row, the new cell is where its dual insertion into the
remaining rows puts it. -/
theorem dualRowInsertIndex_cons_of_eq_some {x y : α} {row : List α} (rows : List (List α))
    (h : (dualRowBump x row).2 = some y) :
    dualRowInsertIndex x (row :: rows) = dualRowInsertIndex y rows + 1 := by
  rw [dualRowBump_def] at h
  exact rowInsertIndexBy_cons_of_eq_some rows h

/-- The first row after dual row insertion is the first row (empty if there is none) after the first
bump. -/
theorem headD_dualRowInsert (x : α) (rows : List (List α)) :
    (dualRowInsert x rows).headD [] = (dualRowBump x (rows.headD [])).1 := by
  rw [dualRowBump_def]
  exact headD_rowInsertBy _ x rows

/-- **Dual row insertion conserves the letters**: the result has the letters of the given rows
together with `x`. -/
theorem flatten_dualRowInsert_perm (x : α) (rows : List (List α)) :
    (dualRowInsert x rows).flatten.Perm (x :: rows.flatten) :=
  flatten_rowInsertBy_perm _ x rows

/-- The new cell is in an existing row or in the row just below the last one. -/
theorem dualRowInsertIndex_le_length (x : α) (rows : List (List α)) :
    dualRowInsertIndex x rows ≤ rows.length :=
  rowInsertIndexBy_le_length _ x rows

/-- **The shape after dual row insertion**: the row `TauCeti.dualRowInsertIndex x T` gains one cell
and every other row keeps its length. Rows beyond the last one are read as empty. -/
theorem length_getD_dualRowInsert (x : α) (rows : List (List α)) (i : ℕ) :
    ((dualRowInsert x rows).getD i []).length =
      (rows.getD i []).length + if i = dualRowInsertIndex x rows then 1 else 0 :=
  length_getD_rowInsertBy _ x rows i

/-- Dual row insertion adds a row exactly when the new cell starts a new row. -/
theorem length_dualRowInsert (x : α) (rows : List (List α)) :
    (dualRowInsert x rows).length = max rows.length (dualRowInsertIndex x rows + 1) :=
  length_rowInsertBy _ x rows

/-- The row below the new cell is strictly shorter than the row gaining the cell, so the new cell
is a corner of the new shape. Only weakly decreasing original row lengths are needed. -/
theorem length_getD_succ_dualRowInsertIndex_lt {rows : List (List α)}
    (h : (rows.map List.length).SortedGE) (x : α) :
    ((dualRowInsert x rows).getD (dualRowInsertIndex x rows + 1) []).length <
      ((dualRowInsert x rows).getD (dualRowInsertIndex x rows) []).length :=
  length_getD_succ_rowInsertIndexBy_lt _ h x

/-- **Dual row insertion commutes with a monotone relabelling** `f` of the entries, provided that
within each fibre of `f` the entries of lower rows are at least those of higher rows, and the
inserted letter is at most every entry in its fibre. The new cell is in the same row. For a strictly
monotone `f` there is no condition, by injectivity. -/
theorem dualRowInsert_map {f : α → β} (hf : Monotone f) {x : α} {rows : List (List α)}
    (hpw : rows.Pairwise fun upper lower => ∀ a ∈ lower, ∀ b ∈ upper, f a = f b → b ≤ a)
    (hx : ∀ row ∈ rows, ∀ a ∈ row, f a = f x → x ≤ a) :
    dualRowInsert (f x) (rows.map (map f)) = (dualRowInsert x rows).map (map f) ∧
      dualRowInsertIndex (f x) (rows.map (map f)) = dualRowInsertIndex x rows := by
  have hcmp {a b : α} (h : f a = f b → b ≤ a) : b ≤ a ↔ f b ≤ f a :=
    le_iff_le_iff_lt_iff_lt.mpr (hf.lt_iff_lt_of_eq_imp_le fun he => h he.symm).symm
  exact rowInsertBy_map (hpw.imp fun h a ha b hb => hcmp (h a ha b hb))
    fun row hrow a ha => hcmp (hx row hrow a ha)

/-- **Dual row insertion is ordinary row insertion before a monotone relabelling** `f` of the
entries, provided that within each fibre of `f` the entries of lower rows are greater than those of
higher rows, and the inserted letter is smaller than every entry in its fibre. The new cell is in
the same row. -/
theorem dualRowInsert_map_eq_map_rowInsert {f : α → β} (hf : Monotone f) {x : α}
    {rows : List (List α)}
    (hpw : rows.Pairwise fun upper lower => ∀ a ∈ lower, ∀ b ∈ upper, f a = f b → b < a)
    (hx : ∀ row ∈ rows, ∀ a ∈ row, f a = f x → x < a) :
    dualRowInsert (f x) (rows.map (map f)) = (rowInsert x rows).map (map f) ∧
      dualRowInsertIndex (f x) (rows.map (map f)) = rowInsertIndex x rows := by
  -- Entries with equal images satisfy both comparisons; otherwise `f` preserves and reflects `<`.
  have hcmp {a b : α} (h : f a = f b → b < a) : b < a ↔ f b ≤ f a :=
    ⟨fun hba => hf hba.le, fun hba => hba.lt_or_eq.elim hf.reflect_lt fun he => h he.symm⟩
  rw [dualRowInsert_def, rowInsert_def, dualRowInsertIndex_def, rowInsertIndex_def]
  exact rowInsertBy_map (hpw.imp fun h a ha b hb => hcmp (h a ha b hb))
    fun row hrow a ha => hcmp (hx row hrow a ha)

/-- Dual row insertion into strictly increasing rows gives strictly increasing rows. -/
theorem sortedLT_of_mem_dualRowInsert {x : α} {rows : List (List α)}
    (h : ∀ row ∈ rows, row.SortedLT) {r : List α} (hr : r ∈ dualRowInsert x rows) :
    r.SortedLT := by
  refine forall_mem_rowInsertBy (fun x => (pairwise_singleton _ x).sortedLT) (fun x row hrow => ?_)
    x h r (dualRowInsert_def x rows ▸ hr)
  rw [← dualRowBump_def]
  exact sortedLT_dualRowBump x hrow

/-- Dual row insertion into nonempty rows gives nonempty rows. -/
theorem nil_notMem_dualRowInsert (x : α) {rows : List (List α)} (h : [] ∉ rows) :
    [] ∉ dualRowInsert x rows :=
  nil_notMem_rowInsertBy x h

/-- Dual row insertion preserves the column condition: if every row sits on top of the next one, for
the comparison `≤`, the same holds after the insertion. No ordering hypothesis on the rows is
needed. -/
theorem _root_.List.IsChain.dualRowInsert {rows : List (List α)}
    (h : rows.IsChain IsRowWeaklyAbove) (x : α) :
    (dualRowInsert x rows).IsChain IsRowWeaklyAbove :=
  h.rowInsertBy (fun a b _ hac => (le_total a b).imp_right fun hba => hba.trans hac) x

/-- **Dual row insertion preserves dual tableaux.** -/
theorem _root_.List.IsDualTableauRows.dualRowInsert {rows : List (List α)}
    (h : rows.IsDualTableauRows) (x : α) : (dualRowInsert x rows).IsDualTableauRows :=
  ⟨nil_notMem_dualRowInsert x h.nil_notMem, fun _ => sortedLT_of_mem_dualRowInsert h.sortedLT,
    h.isChain.dualRowInsert x⟩

/-! ### Reverse dual row insertion -/

/-- **Reverse dual row insertion** from the end of row `k`: remove the last entry of row `k`
(deleting the row if it becomes empty), insert it into row `k - 1` by `TauCeti.reverseDualRowBump`,
insert the letter returned into row `k - 2`, and so on up to the first row. The second component is
the letter returned by the first row, or `none` if some step fails, which does not happen at a
corner of a dual tableau. -/
def reverseDualRowInsert (k : ℕ) (rows : List (List α)) : List (List α) × Option α :=
  reverseRowInsertBy (· ≤ ·) k rows

/-- Reverse dual row insertion is the reverse of the insertion that bumps the first entry of each
row at least the inserted letter. -/
theorem reverseDualRowInsert_def (k : ℕ) (rows : List (List α)) :
    reverseDualRowInsert k rows = reverseRowInsertBy (· ≤ ·) k rows := (rfl)

/-- Reverse dual insertion into the empty dual tableau fails. -/
@[simp]
theorem reverseDualRowInsert_nil (k : ℕ) :
    reverseDualRowInsert k ([] : List (List α)) = ([], none) :=
  reverseRowInsertBy_nil _ k

/-- Reverse dual insertion from the end of the first row removes its last entry and returns it. -/
theorem reverseDualRowInsert_zero_cons (row : List α) (rows : List (List α)) :
    reverseDualRowInsert 0 (row :: rows) =
      (if row.dropLast = [] then rows else row.dropLast :: rows, row.getLast?) :=
  reverseRowInsertBy_zero_cons _ row rows

/-- A letter returned by reverse dual insertion into the rows below the first is reverse dual bumped
into the first row. -/
theorem reverseDualRowInsert_succ_cons_of_eq_some {k : ℕ} {y : α} (row : List α)
    {rows : List (List α)} (h : (reverseDualRowInsert k rows).2 = some y) :
    reverseDualRowInsert (k + 1) (row :: rows) =
      ((reverseDualRowBump y row).1 :: (reverseDualRowInsert k rows).1,
        (reverseDualRowBump y row).2) := by
  rw [reverseDualRowBump_def]
  exact reverseRowInsertBy_succ_cons_of_eq_some row h

/-- If reverse dual insertion into the rows below the first fails, it fails. -/
theorem reverseDualRowInsert_succ_cons_of_eq_none {k : ℕ} (row : List α) {rows : List (List α)}
    (h : (reverseDualRowInsert k rows).2 = none) :
    reverseDualRowInsert (k + 1) (row :: rows) = (row :: (reverseDualRowInsert k rows).1, none) :=
  reverseRowInsertBy_succ_cons_of_eq_none row h

/-- **Reverse dual insertion undoes dual insertion**: from the new cell it recovers the rows and
returns the inserted letter. Only the rows being nonempty and strictly increasing is used. -/
theorem reverseDualRowInsert_dualRowInsert (x : α) {rows : List (List α)} (hne : [] ∉ rows)
    (hs : ∀ row ∈ rows, row.SortedLT) :
    reverseDualRowInsert (dualRowInsertIndex x rows) (dualRowInsert x rows) = (rows, some x) :=
  reverseRowInsertBy_rowInsertBy x hne fun row hrow => (hs row hrow).pairwise.imp not_le_of_gt

/-- **Reverse dual insertion preserves dual tableaux at corners**: from the end of a row `k` of a
dual tableau whose next row is strictly shorter it gives a dual tableau. -/
theorem _root_.List.IsDualTableauRows.reverseDualRowInsert {k : ℕ} {rows : List (List α)}
    (h : rows.IsDualTableauRows) (hk : (rows.getD (k + 1) []).length < (rows.getD k []).length) :
    (reverseDualRowInsert k rows).1.IsDualTableauRows := by
  rw [← isTableauRowsBy_le_iff] at h ⊢
  exact h.reverseRowInsertBy (fun _ b _ hac => hac.ge_or_le b) hk

/-- **Dual insertion undoes reverse dual insertion at a corner.** If row `k + 1` of a dual tableau
is strictly shorter than row `k`, then reverse dual insertion from the end of row `k` returns a
letter `x` and rows into which the dual insertion of `x` recovers the dual tableau, with its new
cell in row `k`. -/
theorem dualRowInsert_reverseDualRowInsert {k : ℕ} {rows : List (List α)}
    (h : rows.IsDualTableauRows) (hk : (rows.getD (k + 1) []).length < (rows.getD k []).length) :
    ∃ x, (reverseDualRowInsert k rows).2 = some x ∧
      dualRowInsert x (reverseDualRowInsert k rows).1 = rows ∧
        dualRowInsertIndex x (reverseDualRowInsert k rows).1 = k :=
  rowInsertBy_reverseRowInsertBy (isTableauRowsBy_le_iff.mpr h) hk

/-- **The shape after reverse dual insertion** from a corner of a dual tableau: row `k` loses one
cell and every other row keeps its length. Rows beyond the last one are read as empty. -/
theorem length_getD_reverseDualRowInsert {k : ℕ} {rows : List (List α)}
    (h : rows.IsDualTableauRows) (hk : (rows.getD (k + 1) []).length < (rows.getD k []).length)
    (i : ℕ) :
    ((reverseDualRowInsert k rows).1.getD i []).length =
      (rows.getD i []).length - if i = k then 1 else 0 :=
  length_getD_reverseRowInsertBy (isTableauRowsBy_le_iff.mpr h) hk i

/-- **Dual row insertion is a bijection** between pairs of a dual tableau and a letter, and pairs of
a dual tableau and a row `k` ending in a corner, that is, whose next row is strictly shorter. It
sends the rows and the letter to the result of the insertion with the row of the new cell; the
inverse is reverse dual row insertion. -/
def dualRowInsertEquiv :
    {rows : List (List α) // rows.IsDualTableauRows} × α ≃
      {p : List (List α) × ℕ //
        p.1.IsDualTableauRows ∧ (p.1.getD (p.2 + 1) []).length < (p.1.getD p.2 []).length} :=
  ((Equiv.subtypeEquivRight fun _ => isTableauRowsBy_le_iff.symm).prodCongr (.refl α)).trans
    ((rowInsertByEquiv fun _ b _ hac => hac.ge_or_le b).trans
      (Equiv.subtypeEquivRight fun _ => and_congr_left' isTableauRowsBy_le_iff))

/-- `dualRowInsertEquiv` sends rows and a letter to the result of the dual insertion with the row of
the new cell. -/
@[simp]
theorem dualRowInsertEquiv_apply_coe (rows : {rows : List (List α) // rows.IsDualTableauRows})
    (x : α) : (dualRowInsertEquiv (rows, x) : List (List α) × ℕ) =
      (dualRowInsert x rows.val, dualRowInsertIndex x rows.val) := by
  simp [dualRowInsertEquiv, dualRowInsert_def, dualRowInsertIndex_def]

/-- The dual tableau of `dualRowInsertEquiv.symm p` is the result of reverse dual row insertion. -/
@[simp]
theorem dualRowInsertEquiv_symm_apply_fst_coe
    (p : {p : List (List α) × ℕ //
      p.1.IsDualTableauRows ∧ (p.1.getD (p.2 + 1) []).length < (p.1.getD p.2 []).length}) :
    ((dualRowInsertEquiv.symm p).1 : List (List α)) =
      (reverseDualRowInsert p.val.2 p.val.1).1 := by
  simp [dualRowInsertEquiv, reverseDualRowInsert_def]

/-- The letter of `dualRowInsertEquiv.symm p` is the letter returned by reverse dual row
insertion. -/
theorem some_dualRowInsertEquiv_symm_apply_snd
    (p : {p : List (List α) × ℕ //
      p.1.IsDualTableauRows ∧ (p.1.getD (p.2 + 1) []).length < (p.1.getD p.2 []).length}) :
    some (dualRowInsertEquiv.symm p).2 = (reverseDualRowInsert p.val.2 p.val.1).2 := by
  simp [dualRowInsertEquiv, reverseDualRowInsert_def, some_rowInsertByEquiv_symm_apply_snd]

end TauCeti
