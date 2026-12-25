/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Schensted.Basic
import Mathlib.Order.Prod.Lex.Basic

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

Dual insertion is ordinary insertion for a finer order of the letters, in which equal letters
increase from each row to the lower ones and the inserted letter is the least of its kind
(`TauCeti.dualRowInsert_map_eq_map_rowInsert`). Numbering the entries of a list of rows by their
rows gives such an order, so the letters, the shape and the column condition of the result follow
from the properties of `TauCeti.rowInsert`. That the rows strictly increase is proved directly.

## Main definitions

* `List.IsRowWeaklyAbove`: one row can sit directly on top of another in a dual tableau.
* `List.IsDualTableauRows`: the rows of a dual tableau.
* `TauCeti.dualRowBump`: dual insertion of a letter into one row.
* `TauCeti.dualRowInsert`: dual row insertion of a letter into a list of rows.
* `TauCeti.dualRowInsertIndex`: the row in which dual row insertion adds its new cell.

## Main results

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
longer than `upper`, and each entry of `lower` is at least the entry of `upper` above it. -/
structure IsRowWeaklyAbove [LE α] (upper lower : List α) : Prop where
  /-- The lower row is no longer than the upper row. -/
  length_le : lower.length ≤ upper.length
  /-- Each entry of the lower row is at least the entry above it. -/
  getElem_le : ∀ (j : ℕ) (hu : j < upper.length) (hl : j < lower.length), upper[j] ≤ lower[j]

/-- Any row can sit on top of the empty row. -/
@[simp]
theorem isRowWeaklyAbove_nil [LE α] (upper : List α) : upper.IsRowWeaklyAbove [] :=
  ⟨by simp, fun _ _ hl => absurd hl (Nat.not_lt_zero _)⟩

/-- Only the empty row can be placed under the empty row. -/
@[simp]
theorem isRowWeaklyAbove_nil_left [LE α] {lower : List α} :
    [].IsRowWeaklyAbove lower ↔ lower = [] :=
  ⟨fun h => by simpa using h.length_le, fun h => h ▸ isRowWeaklyAbove_nil []⟩

/-- Comparison of two nonempty rows: the first entries are compared, and so are the remaining
rows. -/
@[simp]
theorem isRowWeaklyAbove_cons_cons [LE α] {a b : α} {upper lower : List α} :
    (a :: upper).IsRowWeaklyAbove (b :: lower) ↔ a ≤ b ∧ upper.IsRowWeaklyAbove lower := by
  refine ⟨fun h => ⟨h.getElem_le 0 (by simp) (by simp), by simpa using h.length_le,
    fun j hu hl => h.getElem_le (j + 1) (by simpa using hu) (by simpa using hl)⟩, fun ⟨hab, h⟩ =>
    ⟨by simpa using h.length_le, fun j hu hl => ?_⟩⟩
  cases j with
  | zero => exact hab
  | succ j => exact h.getElem_le j (by simpa using hu) (by simpa using hl)

/-- Every row can sit on top of itself in a dual tableau. -/
@[refl, simp]
theorem IsRowWeaklyAbove.refl [Preorder α] (row : List α) : row.IsRowWeaklyAbove row :=
  ⟨le_rfl, fun _ _ _ => le_rfl⟩

/-- If one row sits weakly above a second, and the second weakly above a third, the first sits
weakly above the third. -/
theorem IsRowWeaklyAbove.trans [Preorder α] {upper middle lower : List α}
    (h₁ : upper.IsRowWeaklyAbove middle) (h₂ : middle.IsRowWeaklyAbove lower) :
    upper.IsRowWeaklyAbove lower :=
  ⟨h₂.length_le.trans h₁.length_le, fun j hu hl =>
    (h₁.getElem_le j hu (hl.trans_le h₂.length_le)).trans (h₂.getElem_le j _ hl)⟩

instance [Preorder α] : IsPreorder (List α) IsRowWeaklyAbove where
  refl := .refl
  trans _ _ _ := .trans

/-- The rows, listed from top to bottom, of a dual tableau: every row is nonempty and strictly
increasing, and every row sits on top of the next one in the sense of `List.IsRowWeaklyAbove`. So
the row lengths weakly decrease and the columns weakly increase. -/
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
  have hhead : (∀ lower ∈ rows.head?, row.IsRowWeaklyAbove lower) ↔
      row.IsRowWeaklyAbove (rows.headD []) := by cases rows <;> simp
  constructor
  · rintro ⟨hne, hs, hc⟩
    rw [isChain_cons, hhead] at hc
    rw [mem_cons, not_or] at hne
    rw [forall_mem_cons] at hs
    exact ⟨Ne.symm hne.1, hs.1, hc.1, hne.2, hs.2, hc.2⟩
  · rintro ⟨hne, hs, habove, hrows⟩
    exact ⟨by simpa using ⟨hne, hrows.nil_notMem⟩, forall_mem_cons.mpr ⟨hs, hrows.sortedLT⟩,
      isChain_cons.mpr ⟨hhead.mpr habove, hrows.isChain⟩⟩

/-- Deleting the first row of a dual tableau leaves a dual tableau. -/
theorem IsDualTableauRows.tail {row : List α} {rows : List (List α)}
    (h : IsDualTableauRows (row :: rows)) : IsDualTableauRows rows :=
  (isDualTableauRows_cons.mp h).2.2.2

/-- The row lengths of a dual tableau form a weakly decreasing list. -/
theorem IsDualTableauRows.sortedGE_map_length {rows : List (List α)} (h : IsDualTableauRows rows) :
    (rows.map List.length).SortedGE :=
  (isChain_map_of_isChain List.length (fun _ _ habove => habove.length_le) h.isChain).sortedGE

/-- Each row of a dual tableau strictly increases. Rows beyond the last one are read as empty. -/
theorem IsDualTableauRows.sortedLT_getD {rows : List (List α)} (h : IsDualTableauRows rows)
    (i : ℕ) : (rows.getD i []).SortedLT :=
  getD_of_forall_mem sortedLT_nil h.sortedLT i

/-- Each row of a dual tableau sits on top of the next one. Rows beyond the last one are read as
empty. -/
theorem IsDualTableauRows.isRowWeaklyAbove_getD {rows : List (List α)}
    (h : IsDualTableauRows rows) (i : ℕ) :
    (rows.getD i []).IsRowWeaklyAbove (rows.getD (i + 1) []) := by
  rcases Nat.lt_or_ge (i + 1) rows.length with hi | hi
  · rw [getD_eq_getElem _ _ hi, getD_eq_getElem _ _ (Nat.lt_of_succ_lt hi)]
    exact isChain_iff_getElem.mp h.isChain i hi
  · rw [getD_eq_default _ _ hi]
    exact isRowWeaklyAbove_nil _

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
  simp [dualRowBump_def, bumpFirst_snd]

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
  rw [dualRowBump_def, bumpFirst_snd] at h
  exact mem_of_find?_eq_some h

/-- A bumped letter is at least the inserted letter. -/
theorem le_of_dualRowBump_snd_eq_some {x y : α} {row : List α}
    (h : (dualRowBump x row).2 = some y) : x ≤ y := by
  rw [dualRowBump_def, bumpFirst_snd] at h
  simpa using find?_some h

/-- **Dual bumping is ordinary bumping before a relabelling** by a map `f` such that, for every
entry `z` of the row, the inserted letter satisfies `x < z` exactly when `f x ≤ f z`. -/
theorem dualRowBump_map_eq_map_rowBump {f : α → β} {x : α} {row : List α}
    (h : ∀ z ∈ row, x < z ↔ f x ≤ f z) :
    dualRowBump (f x) (row.map f) = ((rowBump x row).1.map f, (rowBump x row).2.map f) := by
  rw [dualRowBump_def, rowBump_def, bumpFirst_map h]

/-- Dual bumping conserves the letters: the changed row together with the bumped letter has the
content of the original row together with the inserted letter. -/
theorem dualRowBump_perm (x : α) (row : List α) :
    ((dualRowBump x row).1 ++ (dualRowBump x row).2.toList).Perm (x :: row) :=
  bumpFirst_perm (x ≤ ·) x row

/-- A dual bump preserves row length; appending increases it by one. -/
theorem length_dualRowBump (x : α) (row : List α) :
    (dualRowBump x row).1.length + (dualRowBump x row).2.toList.length = row.length + 1 := by
  simpa using (dualRowBump_perm x row).length_eq

/-- Dual inserting into a strictly increasing row preserves strict increase, whether or not the
letter already occurs in the row. -/
theorem sortedLT_dualRowBump (x : α) {row : List α} (hrow : row.SortedLT) :
    (dualRowBump x row).1.SortedLT :=
  (pairwise_bumpFirst x hrow.pairwise (fun _ => lt_of_not_ge)
    fun _ _ h => h.trans_lt).sortedLT

/-! ### Dual row insertion -/

/-- **Dual row insertion** of a letter `x` into a list of rows: insert `x` into the first row by
`TauCeti.dualRowBump`, insert the bumped letter into the next row, and so on, until a letter is
appended at the end of a row, possibly a new last row. -/
def dualRowInsert (x : α) : List (List α) → List (List α)
  | [] => [[x]]
  | row :: rows => (dualRowBump x row).1 :: (dualRowBump x row).2.elim rows (dualRowInsert · rows)

/-- The index of the row in which `TauCeti.dualRowInsert x T` adds its new cell. -/
def dualRowInsertIndex (x : α) : List (List α) → ℕ
  | [] => 0
  | row :: rows => (dualRowBump x row).2.elim 0 (dualRowInsertIndex · rows + 1)

/-- Dual inserting into the empty dual tableau gives a one-cell dual tableau. -/
@[simp]
theorem dualRowInsert_nil (x : α) : dualRowInsert x [] = [[x]] := (rfl)

/-- Dual inserting into the empty dual tableau adds its cell in the first row. -/
@[simp]
theorem dualRowInsertIndex_nil (x : α) : dualRowInsertIndex x [] = 0 := (rfl)

/-- If nothing is bumped from the first row, dual insertion stops there. -/
theorem dualRowInsert_cons_of_eq_none {x : α} {row : List α} (rows : List (List α))
    (h : (dualRowBump x row).2 = none) :
    dualRowInsert x (row :: rows) = (dualRowBump x row).1 :: rows := by
  simp [dualRowInsert, h]

/-- A letter bumped from the first row is dual inserted into the remaining rows. -/
theorem dualRowInsert_cons_of_eq_some {x y : α} {row : List α} (rows : List (List α))
    (h : (dualRowBump x row).2 = some y) :
    dualRowInsert x (row :: rows) = (dualRowBump x row).1 :: dualRowInsert y rows := by
  simp [dualRowInsert, h]

/-- If nothing is bumped from the first row, the new cell is in the first row. -/
theorem dualRowInsertIndex_cons_of_eq_none {x : α} {row : List α} (rows : List (List α))
    (h : (dualRowBump x row).2 = none) : dualRowInsertIndex x (row :: rows) = 0 := by
  simp [dualRowInsertIndex, h]

/-- If a letter is bumped from the first row, the new cell is where its dual insertion into the
remaining rows puts it. -/
theorem dualRowInsertIndex_cons_of_eq_some {x y : α} {row : List α} (rows : List (List α))
    (h : (dualRowBump x row).2 = some y) :
    dualRowInsertIndex x (row :: rows) = dualRowInsertIndex y rows + 1 := by
  simp [dualRowInsertIndex, h]

/-- The first row after dual row insertion is the first row (empty if there is none) after the first
bump. -/
theorem headD_dualRowInsert (x : α) (rows : List (List α)) :
    (dualRowInsert x rows).headD [] = (dualRowBump x (rows.headD [])).1 := by
  cases rows <;> simp [dualRowInsert]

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
  induction rows generalizing x with
  | nil => simp
  | cons row rows ih =>
    rw [pairwise_cons] at hpw
    have hbump := dualRowBump_map_eq_map_rowBump (f := f) (x := x) (row := row) fun z hz =>
      ⟨fun h => hf h.le, fun h => h.lt_or_eq.elim hf.reflect_lt
        fun h => hx row mem_cons_self z hz h.symm⟩
    cases hb : (rowBump x row).2 with
    | none =>
      have hb' : (dualRowBump (f x) (row.map f)).2 = none := by simp [hbump, hb]
      simp [dualRowInsert_cons_of_eq_none _ hb', dualRowInsertIndex_cons_of_eq_none _ hb',
        rowInsert_cons_of_eq_none _ hb, rowInsertIndex_cons_of_eq_none _ hb, hbump]
    | some y =>
      have hb' : (dualRowBump (f x) (row.map f)).2 = some (f y) := by simp [hbump, hb]
      obtain ⟨hins, hidx⟩ := ih hpw.2 fun r hr a ha =>
        hpw.1 r hr a ha y (mem_of_rowBump_snd_eq_some hb)
      simp [dualRowInsert_cons_of_eq_some _ hb', dualRowInsertIndex_cons_of_eq_some _ hb',
        rowInsert_cons_of_eq_some _ hb, rowInsertIndex_cons_of_eq_some _ hb, hbump, hins, hidx]

/-- The letter of a numbered letter. -/
private def letter (p : α ×ₗ ℕ) : α := (ofLex p).1

/-- Number the entries of a list of rows by their rows, starting from `i`. -/
private def numberRows (i : ℕ) (rows : List (List α)) : List (List (α ×ₗ ℕ)) :=
  (rows.zipIdx i).map fun p => p.1.map fun a => toLex (a, p.2)

omit [LinearOrder α] in
private theorem numberRows_cons (i : ℕ) (row : List α) (rows : List (List α)) :
    numberRows i (row :: rows) = row.map (fun a => toLex (a, i)) :: numberRows (i + 1) rows := by
  simp [numberRows, zipIdx_cons]

omit [LinearOrder α] in
private theorem map_letter_numberRows (i : ℕ) (rows : List (List α)) :
    (numberRows i rows).map (map letter) = rows := by
  simp [numberRows, letter, Function.comp_def]

omit [LinearOrder α] in
private theorem le_snd_of_mem_numberRows {i : ℕ} {rows : List (List α)}
    {row : List (α ×ₗ ℕ)} (hrow : row ∈ numberRows i rows) {p : α ×ₗ ℕ} (hp : p ∈ row) :
    i ≤ (ofLex p).2 := by
  obtain ⟨q, hq, rfl⟩ := mem_map.mp hrow
  obtain ⟨a, -, rfl⟩ := mem_map.mp hp
  simpa using le_snd_of_mem_zipIdx hq

private theorem pairwise_numberRows (i : ℕ) (rows : List (List α)) :
    (numberRows i rows).Pairwise fun upper lower =>
      ∀ a ∈ lower, ∀ b ∈ upper, letter a = letter b → b < a := by
  have h : (rows.zipIdx i).Pairwise fun p q => p.2 < q.2 := by
    rw [← pairwise_map (f := Prod.snd) (R := (· < ·)), zipIdx_map_snd]
    exact pairwise_lt_range'
  refine pairwise_map.mpr (h.imp fun hpq a ha b hb hab => ?_)
  obtain ⟨c, -, rfl⟩ := mem_map.mp ha
  obtain ⟨d, -, rfl⟩ := mem_map.mp hb
  exact Prod.Lex.lt_iff.mpr (.inr ⟨hab.symm, hpq⟩)

/-- Numbering the entries of a dual tableau by their rows gives a tableau. -/
private theorem isTableauRows_numberRows (i : ℕ) {rows : List (List α)}
    (h : rows.IsDualTableauRows) : (numberRows i rows).IsTableauRows := by
  induction rows generalizing i with
  | nil => simp [numberRows]
  | cons row rows ih =>
    obtain ⟨hne, hs, habove, hrows⟩ := isDualTableauRows_cons.mp h
    rw [numberRows_cons]
    refine isTableauRows_cons.mpr ⟨by simpa using hne, ?_, ?_, ih (i + 1) hrows⟩
    · rw [sortedLE_iff_pairwise, pairwise_map]
      exact (sortedLT_iff_pairwise.mp hs).imp fun hab => Prod.Lex.le_iff.mpr (.inl hab)
    · cases rows with
      | nil => simp [numberRows]
      | cons lower rows =>
        rw [numberRows_cons]
        refine ⟨by simpa using habove.length_le, fun j hu hl => ?_⟩
        simp only [headD_cons, length_map] at hu hl
        have hle := habove.getElem_le j hu hl
        simp only [headD_cons, getElem_map, Prod.Lex.lt_iff, ofLex_toLex]
        exact hle.lt_or_eq.imp_right fun h => ⟨h, i.lt_succ_self⟩

/-- Every dual row insertion is the image of an ordinary row insertion, into a list of rows that is
a tableau when the given one is a dual tableau. -/
private theorem exists_rowInsert_eq (x : α) (rows : List (List α)) :
    ∃ (y : α ×ₗ ℕ) (T : List (List (α ×ₗ ℕ))), letter y = x ∧ T.map (map letter) = rows ∧
      dualRowInsert x rows = (rowInsert y T).map (map letter) ∧
      dualRowInsertIndex x rows = rowInsertIndex y T ∧
      (rows.IsDualTableauRows → T.IsTableauRows) := by
  have h := dualRowInsert_map_eq_map_rowInsert (f := letter) (x := toLex (x, 0))
    Prod.Lex.monotone_fst_ofLex (pairwise_numberRows 1 rows) fun row hrow a ha hax =>
      Prod.Lex.lt_iff.mpr (.inr ⟨hax.symm, le_snd_of_mem_numberRows hrow ha⟩)
  rw [map_letter_numberRows] at h
  exact ⟨_, _, rfl, map_letter_numberRows 1 rows, h.1, h.2, isTableauRows_numberRows 1⟩

/-- **Dual row insertion conserves the letters**: the result has the letters of the given rows
together with `x`. -/
theorem flatten_dualRowInsert_perm (x : α) (rows : List (List α)) :
    (dualRowInsert x rows).flatten.Perm (x :: rows.flatten) := by
  obtain ⟨y, T, rfl, rfl, hins, -, -⟩ := exists_rowInsert_eq x rows
  simpa [hins, map_flatten] using (flatten_rowInsert_perm y T).map letter

/-- The new cell is in an existing row or in the row just below the last one. -/
theorem dualRowInsertIndex_le_length (x : α) (rows : List (List α)) :
    dualRowInsertIndex x rows ≤ rows.length := by
  obtain ⟨y, T, rfl, rfl, -, hidx, -⟩ := exists_rowInsert_eq x rows
  simpa [hidx] using rowInsertIndex_le_length y T

/-- **The shape after dual row insertion**: the row `TauCeti.dualRowInsertIndex x T` gains one cell
and every other row keeps its length. Rows beyond the last one are read as empty. -/
theorem length_getD_dualRowInsert (x : α) (rows : List (List α)) (i : ℕ) :
    ((dualRowInsert x rows).getD i []).length =
      (rows.getD i []).length + if i = dualRowInsertIndex x rows then 1 else 0 := by
  obtain ⟨y, T, rfl, rfl, hins, hidx, -⟩ := exists_rowInsert_eq x rows
  rw [hins, hidx, ← map_nil (f := letter), getD_map, getD_map, length_map, length_map,
    length_getD_rowInsert]

/-- Dual row insertion adds a row exactly when the new cell starts a new row. -/
theorem length_dualRowInsert (x : α) (rows : List (List α)) :
    (dualRowInsert x rows).length = max rows.length (dualRowInsertIndex x rows + 1) := by
  obtain ⟨y, T, rfl, rfl, hins, hidx, -⟩ := exists_rowInsert_eq x rows
  simpa [hins, hidx] using length_rowInsert y T

/-- The row below the new cell is strictly shorter than the row gaining the cell, so the new cell
is a corner of the new shape. Only weakly decreasing original row lengths are needed. -/
theorem length_getD_succ_dualRowInsertIndex_lt {rows : List (List α)}
    (h : (rows.map List.length).SortedGE) (x : α) :
    ((dualRowInsert x rows).getD (dualRowInsertIndex x rows + 1) []).length <
      ((dualRowInsert x rows).getD (dualRowInsertIndex x rows) []).length := by
  obtain ⟨y, T, rfl, rfl, hins, hidx, -⟩ := exists_rowInsert_eq x rows
  rw [hins, hidx, ← map_nil (f := letter), getD_map, getD_map, length_map, length_map]
  exact length_getD_succ_rowInsertIndex_lt (by simpa [Function.comp_def] using h) y

/-- Dual row insertion into strictly increasing rows gives strictly increasing rows. -/
theorem sortedLT_of_mem_dualRowInsert {x : α} {rows : List (List α)}
    (h : ∀ row ∈ rows, row.SortedLT) {r : List α} (hr : r ∈ dualRowInsert x rows) :
    r.SortedLT := by
  induction rows generalizing x with
  | nil => simp_all [sortedLT_iff_pairwise]
  | cons row rows ih =>
    obtain ⟨hrow, hrows⟩ := forall_mem_cons.mp h
    cases hb : (dualRowBump x row).2 with
    | none =>
      rw [dualRowInsert_cons_of_eq_none _ hb] at hr
      exact (mem_cons.mp hr).elim (· ▸ sortedLT_dualRowBump x hrow) (hrows r)
    | some y =>
      rw [dualRowInsert_cons_of_eq_some _ hb] at hr
      exact (mem_cons.mp hr).elim (· ▸ sortedLT_dualRowBump x hrow) (ih hrows)

/-- **Dual row insertion preserves dual tableaux.** -/
theorem _root_.List.IsDualTableauRows.dualRowInsert {rows : List (List α)}
    (h : rows.IsDualTableauRows) (x : α) : (dualRowInsert x rows).IsDualTableauRows := by
  refine ⟨?_, fun r hr => sortedLT_of_mem_dualRowInsert h.sortedLT hr, ?_⟩ <;>
    obtain ⟨y, T, rfl, rfl, hins, -, hT⟩ := exists_rowInsert_eq x rows <;>
    rw [hins]
  · simpa using ((hT h).rowInsert y).nil_notMem
  · refine isChain_map_of_isChain _ (fun upper lower hab => ?_) ((hT h).rowInsert y).isChain
    exact ⟨by simpa using hab.length_le, fun j hu hl => by
      simpa [letter] using Prod.Lex.monotone_fst_ofLex (hab.getElem_lt j (by simpa using hu)
        (by simpa using hl)).le⟩

end TauCeti
