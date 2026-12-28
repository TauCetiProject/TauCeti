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

## Main definitions

* `List.IsRowWeaklyAbove`: one row can sit directly on top of another in a dual tableau.
* `List.IsDualTableauRows`: the rows of a dual tableau.
* `TauCeti.dualRowBump`: dual insertion of a letter into one row.
* `TauCeti.dualRowInsert`: dual row insertion of a letter into a list of rows.
* `TauCeti.dualRowInsertIndex`: the row in which dual row insertion adds its new cell.

## Main results

* `TauCeti.dualRowInsert_map`: dual row insertion commutes with a monotone relabelling,
  provided that the fibres satisfy the stated order conditions.
* `TauCeti.dualRowInsert_map_eq_map_rowInsert`: dual row insertion as ordinary row insertion.
* `List.IsDualTableauRows.dualRowInsert`: dual row insertion preserves dual tableaux.
* `TauCeti.length_getD_dualRowInsert`, `TauCeti.length_getD_succ_dualRowInsertIndex_lt`: it adds
  one cell, at a corner of the new shape.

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
  `EnumerativeCombinatorics.isDualRows_rowInsertBy`, all in
  `EnumerativeCombinatorics/YoungTableau/DualRSK/Insertion.lean`; the proof here is different.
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

end TauCeti
