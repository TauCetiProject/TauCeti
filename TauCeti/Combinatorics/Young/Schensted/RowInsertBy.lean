/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.RowInsertion
public import Mathlib.Data.List.Chain
import Mathlib.Data.List.GetD

/-!
# Row insertion for a general comparison

Schensted row insertion and dual row insertion follow the same rule with two comparisons of
letters. A letter `x` inserted into a row replaces the first entry `y` with `r x y`, and the
replaced entry is inserted into the next row, until a letter is appended at the end of a row. For
`r = (· < ·)` this is `TauCeti.rowInsert`, and for `r = (· ≤ ·)` it is `TauCeti.dualRowInsert`.
This file contains what holds for every decidable relation `r`: the letters are conserved, the shape
gains one cell, at a corner, and the insertion commutes with relabellings that preserve the
comparisons made. If moreover `r` is transitive and `r a c` implies `r a b` or `r b c` for every
`b`, as holds for `<` and `≤` in a linear order, then the insertion preserves the column condition
of tableaux.

In the same way, one row can sit on top of another in a tableau when the entries of each column are
strictly increasing, and in a dual tableau when they are weakly increasing. Both are cases of
`List.IsRowAboveBy r`, which compares the entries of each column by `r`. The facts about lists of
rows in which every row sits on top of the next one, such as the row lengths weakly decreasing, are
proved here for every `r`.

## Main definitions

* `List.IsRowAboveBy`: the lower row is no longer than the upper one, and in each of its columns
  the upper entry is `r`-related to the lower one.
* `List.IsTableauRowsBy`: the rows of a tableau for the comparison `r`.
* `TauCeti.rowInsertBy`: insertion of a letter into a list of rows, bumping by the relation `r`.
* `TauCeti.rowInsertIndexBy`: the row in which this insertion adds its new cell.

## Main results

* `List.IsChain.isRowAboveBy_getD`, `List.IsChain.sortedGE_map_length_of_isRowAboveBy`: consecutive
  rows and row lengths of a list of rows in which every row sits on top of the next one.
* `List.isRowAboveBy_iff_getElem?`: whether one row can sit on top of another, in terms of the
  entries.
* `List.isChain_isRowAboveBy_iff_getD`: every row sits on top of the next one exactly when this
  holds at every index, rows beyond the last one being read as empty.
* `TauCeti.rowInsertBy_map`: insertion commutes with a relabelling of the entries.
* `TauCeti.flatten_rowInsertBy_perm`: insertion conserves the letters.
* `TauCeti.length_getD_rowInsertBy`, `TauCeti.length_getD_succ_rowInsertIndexBy_lt`: insertion adds
  one cell, at a corner of the new shape.
* `TauCeti.pairwise_rowInsertBy`: insertion preserves a relation from the entries of lower rows to
  those of higher rows.
* `List.IsChain.rowInsertBy`: insertion into rows each of which sits on top of the next one gives
  rows with the same property.
* `List.IsTableauRowsBy.rowInsertBy`: insertion preserves tableaux for the comparison `r`.

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Section 1.1.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. One insertion for both rules, with the
  comparison as a parameter, is its `EnumerativeCombinatorics.rowInsertBy` in
  `EnumerativeCombinatorics/Definitions.lean`.
-/

public section

namespace List

variable {α : Type*} {r : α → α → Prop}

/-- The row `upper` can sit directly on top of the row `lower` when columns are compared by `r`:
`lower` is no longer than `upper`, and each entry of `upper` above an entry of `lower` is
`r`-related to it. -/
structure IsRowAboveBy (r : α → α → Prop) (upper lower : List α) : Prop where
  /-- The lower row is no longer than the upper row. -/
  length_le : lower.length ≤ upper.length
  /-- Each entry of the upper row is `r`-related to the entry below it. -/
  getElem_rel : ∀ (j : ℕ) (hu : j < upper.length) (hl : j < lower.length), r upper[j] lower[j]

/-- One row can sit on top of another exactly when, above every entry of the lower row, the upper
row has an entry that is `r`-related to it. -/
theorem isRowAboveBy_iff_getElem? {upper lower : List α} :
    upper.IsRowAboveBy r lower ↔
      ∀ (j : ℕ) (b : α), lower[j]? = some b → ∃ a, upper[j]? = some a ∧ r a b := by
  simp only [getElem?_eq_some_iff]
  refine ⟨fun h j b ⟨hl, hb⟩ => ⟨_, ⟨hl.trans_le h.length_le, rfl⟩, hb ▸ h.getElem_rel j _ hl⟩,
    fun h => ⟨?_, fun j hu hl => ?_⟩⟩
  · by_contra! hlt
    obtain ⟨-, ⟨hu, -⟩, -⟩ := h upper.length _ ⟨hlt, rfl⟩
    exact absurd hu (lt_irrefl _)
  · obtain ⟨_, ⟨_, rfl⟩, hab⟩ := h j _ ⟨hl, rfl⟩
    exact hab

/-- Any row can sit on top of the empty row. -/
@[simp]
theorem isRowAboveBy_nil (upper : List α) : upper.IsRowAboveBy r [] :=
  ⟨by simp, fun _ _ hl => absurd hl (Nat.not_lt_zero _)⟩

/-- Only the empty row can be placed under the empty row. -/
@[simp]
theorem isRowAboveBy_nil_left {lower : List α} : [].IsRowAboveBy r lower ↔ lower = [] :=
  ⟨fun h => by simpa using h.length_le, fun h => by simp [h]⟩

/-- Comparison of two nonempty rows: the first entries are compared, and so are the remaining
rows. -/
@[simp]
theorem isRowAboveBy_cons_cons {a b : α} {upper lower : List α} :
    (a :: upper).IsRowAboveBy r (b :: lower) ↔ r a b ∧ upper.IsRowAboveBy r lower := by
  refine ⟨fun h => ⟨h.getElem_rel 0 (by simp) (by simp), by simpa using h.length_le,
    fun j hu hl => h.getElem_rel (j + 1) (by simpa using hu) (by simpa using hl)⟩, fun ⟨hab, h⟩ =>
    ⟨by simpa using h.length_le, fun j hu hl => ?_⟩⟩
  cases j with
  | zero => exact hab
  | succ j => exact h.getElem_rel j (by simpa using hu) (by simpa using hl)

/-- Lengthening the upper row keeps it on top of the lower row. -/
theorem IsRowAboveBy.append_right {upper lower : List α} (h : upper.IsRowAboveBy r lower)
    (extra : List α) : (upper ++ extra).IsRowAboveBy r lower := by
  refine ⟨by simpa using h.length_le.trans (Nat.le_add_right _ _), fun j hu hl => ?_⟩
  rw [getElem_append_left (hl.trans_le h.length_le)]
  exact h.getElem_rel j _ hl

/-- Lengthening the lower row by an entry to which the entry above it is `r`-related keeps the upper
row on top of it. -/
theorem IsRowAboveBy.append_singleton {upper lower : List α} (h : upper.IsRowAboveBy r lower)
    {a : α} (hlen : lower.length < upper.length) (ha : r upper[lower.length] a) :
    upper.IsRowAboveBy r (lower ++ [a]) := by
  refine ⟨by simpa using Nat.succ_le_of_lt hlen, fun j hu hl => ?_⟩
  simp only [length_append, length_singleton] at hl
  rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
  · rw [getElem_append_left hl]
    exact h.getElem_rel j hu hl
  · simpa using ha

/-- Removing the last entry of the upper row keeps it on top of a strictly shorter lower row. -/
theorem IsRowAboveBy.dropLast {upper lower : List α} (h : upper.IsRowAboveBy r lower)
    (hlen : lower.length < upper.length) : upper.dropLast.IsRowAboveBy r lower := by
  refine ⟨by rw [length_dropLast]; omega, fun j hu hl => ?_⟩
  rw [getElem_dropLast]
  exact h.getElem_rel j _ hl

/-- For a reflexive relation, every row can sit on top of itself. -/
@[refl, simp]
theorem IsRowAboveBy.refl [Std.Refl r] (row : List α) : row.IsRowAboveBy r row :=
  ⟨le_rfl, fun _ _ _ => Std.Refl.refl _⟩

/-- For a transitive relation, if one row sits above a second, and the second above a third, the
first sits above the third. -/
theorem IsRowAboveBy.trans [IsTrans α r] {upper middle lower : List α}
    (h₁ : upper.IsRowAboveBy r middle) (h₂ : middle.IsRowAboveBy r lower) :
    upper.IsRowAboveBy r lower :=
  ⟨h₂.length_le.trans h₁.length_le, fun j hu hl => IsTrans.trans _ _ _
    (h₁.getElem_rel j hu (hl.trans_le h₂.length_le)) (h₂.getElem_rel j _ hl)⟩

instance [Std.Refl r] : Std.Refl (IsRowAboveBy r) := ⟨.refl⟩

instance [IsTrans α r] : IsTrans (List α) (IsRowAboveBy r) := ⟨fun _ _ _ => .trans⟩

instance [IsPreorder α r] : IsPreorder (List α) (IsRowAboveBy r) where

/-- A list of rows in which every row sits on top of the next one is a first row on top of such a
list. -/
theorem isChain_isRowAboveBy_cons {row : List α} {rows : List (List α)} :
    (row :: rows).IsChain (IsRowAboveBy r) ↔
      row.IsRowAboveBy r (rows.headD []) ∧ rows.IsChain (IsRowAboveBy r) := by
  cases rows <;> simp

/-- The rows, listed from top to bottom, of a tableau for the comparison `r`: no row is empty, no
entry of a row is `r`-related to an earlier entry of that row, and every row sits on top of the next
one in the sense of `List.IsRowAboveBy r`. In a linear order these are the semistandard tableaux for
`r = (· < ·)` and the dual tableaux for `r = (· ≤ ·)`. -/
@[mk_iff]
structure IsTableauRowsBy (r : α → α → Prop) (rows : List (List α)) : Prop where
  /-- No row is empty. -/
  nil_notMem : [] ∉ rows
  /-- No entry of a row is `r`-related to an earlier entry. -/
  pairwise : ∀ row ∈ rows, row.Pairwise fun a b => ¬ r b a
  /-- Every row sits on top of the next one. -/
  isChain : rows.IsChain (IsRowAboveBy r)

/-- The empty tableau. -/
@[simp]
theorem isTableauRowsBy_nil : IsTableauRowsBy r ([] : List (List α)) :=
  ⟨by simp, by simp, .nil⟩

/-- A tableau for the comparison `r` is a nonempty first row, in which no entry is `r`-related to an
earlier one, on top of such a tableau. -/
theorem isTableauRowsBy_cons {row : List α} {rows : List (List α)} :
    IsTableauRowsBy r (row :: rows) ↔ row ≠ [] ∧ (row.Pairwise fun a b => ¬ r b a) ∧
      row.IsRowAboveBy r (rows.headD []) ∧ IsTableauRowsBy r rows := by
  rw [isTableauRowsBy_iff, isTableauRowsBy_iff, mem_cons, not_or, eq_comm, forall_mem_cons,
    isChain_isRowAboveBy_cons]
  tauto

/-- If every row sits on top of the next one, the row lengths form a weakly decreasing list. -/
theorem IsChain.sortedGE_map_length_of_isRowAboveBy {rows : List (List α)}
    (h : rows.IsChain (IsRowAboveBy r)) : (rows.map List.length).SortedGE :=
  (isChain_map_of_isChain List.length (fun _ _ habove => habove.length_le) h).sortedGE

/-- If every row sits on top of the next one, this remains true when the rows beyond the last one
are read as empty. -/
theorem IsChain.isRowAboveBy_getD {rows : List (List α)} (h : rows.IsChain (IsRowAboveBy r))
    (i : ℕ) : (rows.getD i []).IsRowAboveBy r (rows.getD (i + 1) []) := by
  rcases Nat.lt_or_ge (i + 1) rows.length with hi | hi
  · rw [getD_eq_getElem _ _ hi, getD_eq_getElem _ _ (Nat.lt_of_succ_lt hi)]
    exact isChain_iff_getElem.mp h i hi
  · rw [getD_eq_default _ _ hi]
    exact isRowAboveBy_nil _

/-- Every row sits on top of the next one exactly when this holds at every index, rows beyond the
last one being read as empty. -/
theorem isChain_isRowAboveBy_iff_getD {rows : List (List α)} :
    rows.IsChain (IsRowAboveBy r) ↔
      ∀ i, (rows.getD i []).IsRowAboveBy r (rows.getD (i + 1) []) :=
  ⟨IsChain.isRowAboveBy_getD, fun h => isChain_iff_getElem.mpr fun i hi => by
    simpa only [getD_eq_getElem _ _ hi, getD_eq_getElem _ _ (Nat.lt_of_succ_lt hi)] using h i⟩

end List

namespace TauCeti

open List

variable {α β : Type*} (r : α → α → Prop) [DecidableRel r]

/-- **Row insertion for the comparison `r`**: insert `x` into the first row, where it replaces the
first entry `y` with `r x y`, insert the replaced entry into the next row, and so on, until a letter
is appended at the end of a row, possibly a new last row. -/
def rowInsertBy (x : α) : List (List α) → List (List α)
  | [] => [[x]]
  | row :: rows =>
    (bumpFirst (r x) x row).1 :: (bumpFirst (r x) x row).2.elim rows (rowInsertBy · rows)

/-- The index of the row in which `TauCeti.rowInsertBy r x T` adds its new cell. -/
def rowInsertIndexBy (x : α) : List (List α) → ℕ
  | [] => 0
  | row :: rows => (bumpFirst (r x) x row).2.elim 0 (rowInsertIndexBy · rows + 1)

/-- Inserting into the empty list of rows gives a single row with one cell. -/
@[simp]
theorem rowInsertBy_nil (x : α) : rowInsertBy r x [] = [[x]] := (rfl)

/-- Inserting into the empty list of rows adds its cell in the first row. -/
@[simp]
theorem rowInsertIndexBy_nil (x : α) : rowInsertIndexBy r x [] = 0 := (rfl)

variable {r}

/-- If nothing is bumped from the first row, insertion stops there. -/
theorem rowInsertBy_cons_of_eq_none {x : α} {row : List α} (rows : List (List α))
    (h : (bumpFirst (r x) x row).2 = none) :
    rowInsertBy r x (row :: rows) = (bumpFirst (r x) x row).1 :: rows := by
  simp [rowInsertBy, h]

/-- A letter bumped from the first row is inserted into the remaining rows. -/
theorem rowInsertBy_cons_of_eq_some {x y : α} {row : List α} (rows : List (List α))
    (h : (bumpFirst (r x) x row).2 = some y) :
    rowInsertBy r x (row :: rows) = (bumpFirst (r x) x row).1 :: rowInsertBy r y rows := by
  simp [rowInsertBy, h]

/-- If nothing is bumped from the first row, the new cell is in the first row. -/
theorem rowInsertIndexBy_cons_of_eq_none {x : α} {row : List α} (rows : List (List α))
    (h : (bumpFirst (r x) x row).2 = none) : rowInsertIndexBy r x (row :: rows) = 0 := by
  simp [rowInsertIndexBy, h]

/-- If a letter is bumped from the first row, the new cell is where its insertion into the
remaining rows puts it. -/
theorem rowInsertIndexBy_cons_of_eq_some {x y : α} {row : List α} (rows : List (List α))
    (h : (bumpFirst (r x) x row).2 = some y) :
    rowInsertIndexBy r x (row :: rows) = rowInsertIndexBy r y rows + 1 := by
  simp [rowInsertIndexBy, h]

/-- **Row insertion commutes with a relabelling** `f` of the entries that preserves the comparisons
made: those of the inserted letter with every entry, and those of every entry with the entries of
lower rows. The new cell is in the same row. -/
theorem rowInsertBy_map {s : β → β → Prop} [DecidableRel s] {f : α → β} {x : α}
    {rows : List (List α)}
    (hpw : rows.Pairwise fun upper lower => ∀ a ∈ lower, ∀ b ∈ upper, r b a ↔ s (f b) (f a))
    (hx : ∀ row ∈ rows, ∀ a ∈ row, r x a ↔ s (f x) (f a)) :
    rowInsertBy s (f x) (rows.map (map f)) = (rowInsertBy r x rows).map (map f) ∧
      rowInsertIndexBy s (f x) (rows.map (map f)) = rowInsertIndexBy r x rows := by
  induction rows generalizing x with
  | nil => simp
  | cons row rows ih =>
    rw [pairwise_cons] at hpw
    have hbump := bumpFirst_map (x := x) (hx row mem_cons_self)
    cases hb : (bumpFirst (r x) x row).2 with
    | none =>
      have hb' : (bumpFirst (s (f x)) (f x) (row.map f)).2 = none := by simp [hbump, hb]
      simp [rowInsertBy_cons_of_eq_none _ hb', rowInsertIndexBy_cons_of_eq_none _ hb',
        rowInsertBy_cons_of_eq_none _ hb, rowInsertIndexBy_cons_of_eq_none _ hb, hbump]
    | some y =>
      have hb' : (bumpFirst (s (f x)) (f x) (row.map f)).2 = some (f y) := by simp [hbump, hb]
      obtain ⟨hins, hidx⟩ := ih hpw.2 fun lower hlower a ha =>
        hpw.1 lower hlower a ha y (mem_of_bumpFirst_snd_eq_some hb)
      simp [rowInsertBy_cons_of_eq_some _ hb', rowInsertIndexBy_cons_of_eq_some _ hb',
        rowInsertBy_cons_of_eq_some _ hb, rowInsertIndexBy_cons_of_eq_some _ hb, hbump, hins, hidx]

variable (r)

/-- The first row after the insertion is the first row (empty if there is none) after the first
bump. -/
theorem headD_rowInsertBy (x : α) (rows : List (List α)) :
    (rowInsertBy r x rows).headD [] = (bumpFirst (r x) x (rows.headD [])).1 := by
  cases rows <;> simp [rowInsertBy]

/-- **Row insertion conserves the letters**: the result has the letters of the given rows together
with `x`. -/
theorem flatten_rowInsertBy_perm (x : α) (rows : List (List α)) :
    (rowInsertBy r x rows).flatten.Perm (x :: rows.flatten) := by
  induction rows generalizing x with
  | nil => simp
  | cons row rows ih =>
    have hp := bumpFirst_perm (r x) x row
    cases h : (bumpFirst (r x) x row).2 with
    | none =>
      rw [rowInsertBy_cons_of_eq_none rows h, flatten_cons, flatten_cons, ← cons_append]
      exact Perm.append_right _ (by simpa [h] using hp)
    | some y =>
      rw [rowInsertBy_cons_of_eq_some rows h, flatten_cons, flatten_cons, ← cons_append]
      refine ((ih y).append_left _).trans ?_
      rw [h] at hp
      simpa using hp.append_right rows.flatten

/-- The new cell is in an existing row or in the row just below the last one. -/
theorem rowInsertIndexBy_le_length (x : α) (rows : List (List α)) :
    rowInsertIndexBy r x rows ≤ rows.length := by
  induction rows generalizing x with
  | nil => simp
  | cons row rows ih =>
    cases h : (bumpFirst (r x) x row).2 with
    | none => simp [rowInsertIndexBy_cons_of_eq_none rows h]
    | some y => simpa [rowInsertIndexBy_cons_of_eq_some rows h] using ih y

/-- **The shape after row insertion**: the row `TauCeti.rowInsertIndexBy r x T` gains one cell and
every other row keeps its length. Rows beyond the last one are read as empty. -/
theorem length_getD_rowInsertBy (x : α) (rows : List (List α)) (i : ℕ) :
    ((rowInsertBy r x rows).getD i []).length =
      (rows.getD i []).length + if i = rowInsertIndexBy r x rows then 1 else 0 := by
  induction rows generalizing x i with
  | nil => cases i <;> simp
  | cons row rows ih =>
    have hl := length_bumpFirst (r x) x row
    cases h : (bumpFirst (r x) x row).2 with
    | none =>
      rw [h] at hl
      rw [rowInsertBy_cons_of_eq_none rows h, rowInsertIndexBy_cons_of_eq_none rows h]
      cases i <;> simp_all
    | some y =>
      rw [h] at hl
      rw [rowInsertBy_cons_of_eq_some rows h, rowInsertIndexBy_cons_of_eq_some rows h]
      cases i with
      | zero => simp_all
      | succ i => simpa using ih y i

/-- Row insertion adds a row exactly when the new cell starts a new row. -/
theorem length_rowInsertBy (x : α) (rows : List (List α)) :
    (rowInsertBy r x rows).length = max rows.length (rowInsertIndexBy r x rows + 1) := by
  induction rows generalizing x with
  | nil => simp
  | cons row rows ih =>
    cases h : (bumpFirst (r x) x row).2 with
    | none => simp [rowInsertBy_cons_of_eq_none rows h, rowInsertIndexBy_cons_of_eq_none rows h]
    | some y =>
      simp only [rowInsertBy_cons_of_eq_some rows h, rowInsertIndexBy_cons_of_eq_some rows h,
        length_cons, ih y]
      omega

/-- The row below the new cell is strictly shorter than the row gaining the cell, so the new cell
is a corner of the new shape. Only weakly decreasing original row lengths are needed. -/
theorem length_getD_succ_rowInsertIndexBy_lt {rows : List (List α)}
    (h : (rows.map List.length).SortedGE) (x : α) :
    ((rowInsertBy r x rows).getD (rowInsertIndexBy r x rows + 1) []).length <
      ((rowInsertBy r x rows).getD (rowInsertIndexBy r x rows) []).length := by
  rw [length_getD_rowInsertBy, length_getD_rowInsertBy, ite_eq_right (by omega), ite_eq_left rfl]
  simp only [Nat.add_zero]
  apply Nat.lt_succ_of_le
  by_cases hi : rowInsertIndexBy r x rows + 1 < rows.length
  · have hj : rowInsertIndexBy r x rows < rows.length := by omega
    rw [List.getD_eq_getElem rows [] hi, List.getD_eq_getElem rows [] hj]
    have hlen := h.getElem_ge_getElem_of_le (hi := by simpa using hi)
      (hj := by simpa using hj) (Nat.le_succ _)
    rw [List.getElem_map, List.getElem_map] at hlen
    exact hlen
  · rw [List.getD_eq_default rows [] (Nat.le_of_not_gt hi)]
    simp

variable {r}

/-- A property of rows that holds for one-cell rows, and is preserved by inserting a letter into one
row, is preserved by row insertion into a list of rows. -/
theorem forall_mem_rowInsertBy {P : List α → Prop} (hsingle : ∀ x, P [x])
    (hbump : ∀ x row, P row → P (bumpFirst (r x) x row).1) (x : α) {rows : List (List α)}
    (h : ∀ row ∈ rows, P row) : ∀ row ∈ rowInsertBy r x rows, P row := by
  induction rows generalizing x with
  | nil => simpa using hsingle x
  | cons row rows ih =>
    obtain ⟨hrow, hrows⟩ := forall_mem_cons.mp h
    cases hb : (bumpFirst (r x) x row).2 with
    | none =>
      rw [rowInsertBy_cons_of_eq_none _ hb]
      exact forall_mem_cons.mpr ⟨hbump x row hrow, hrows⟩
    | some y =>
      rw [rowInsertBy_cons_of_eq_some _ hb]
      exact forall_mem_cons.mpr ⟨hbump x row hrow, ih y hrows⟩

/-- Row insertion into nonempty rows gives nonempty rows. -/
theorem nil_notMem_rowInsertBy (x : α) {rows : List (List α)} (h : [] ∉ rows) :
    [] ∉ rowInsertBy r x rows := fun hnil =>
  forall_mem_rowInsertBy (P := (· ≠ [])) (fun x => cons_ne_nil x [])
    (fun x row _ => bumpFirst_fst_ne_nil (r x) x row) x
    (fun _ hrow hrow' => h (hrow' ▸ hrow)) [] hnil rfl

/-- **Row insertion preserves a relation `R` from the entries of lower rows to those of higher
rows.** Besides this relation, it is assumed that every entry of a row is `R`-related to the later
entries of that row and to the inserted letter `x`, and that `R y x` implies `R y z` whenever `y` is
an entry that `x` can bump, that is `r x y`, and `z` is one that `x` passes, that is `¬ r x z`. -/
theorem pairwise_rowInsertBy {R : α → α → Prop} (hR : ∀ x y z, R y x → r x y → ¬ r x z → R y z)
    {x : α} {rows : List (List α)} (hrows : ∀ row ∈ rows, row.Pairwise R)
    (hpw : rows.Pairwise fun upper lower => ∀ a ∈ lower, ∀ b ∈ upper, R a b)
    (hx : ∀ row ∈ rows, ∀ a ∈ row, R a x) :
    (rowInsertBy r x rows).Pairwise fun upper lower => ∀ a ∈ lower, ∀ b ∈ upper, R a b := by
  induction rows generalizing x with
  | nil => simp
  | cons row rows ih =>
    obtain ⟨hrow, hrows'⟩ := forall_mem_cons.mp hrows
    obtain ⟨hxrow, hxrows⟩ := forall_mem_cons.mp hx
    obtain ⟨hlower, hpw'⟩ := pairwise_cons.mp hpw
    cases hb : (bumpFirst (r x) x row).2 with
    | none =>
      rw [rowInsertBy_cons_of_eq_none _ hb,
        bumpFirst_of_forall_not x row ((bumpFirst_snd_eq_none_iff _ x row).mp hb)]
      refine pairwise_cons.mpr ⟨fun lower hl a ha => ?_, hpw'⟩
      exact forall_mem_append.mpr ⟨hlower lower hl a ha, by simpa using hxrows lower hl a ha⟩
    | some y =>
      have hy := mem_of_bumpFirst_snd_eq_some hb
      obtain ⟨before, after, rfl, hout, hbefore, hxy⟩ :=
        (bumpFirst_eq_some_iff x y row (bumpFirst (r x) x row).1).mp (Prod.ext rfl hb)
      rw [rowInsertBy_cons_of_eq_some _ hb, hout]
      refine pairwise_cons.mpr
        ⟨fun lower hl a ha => ?_, ih hrows' hpw' fun lower hl a ha => hlower lower hl a ha y hy⟩
      -- An entry of the lower rows is the bumped letter `y` or was in a lower row before.
      rcases mem_cons.mp ((flatten_rowInsertBy_perm r y rows).subset (mem_flatten_of_mem hl ha))
        with rfl | ha
      · have hyx := hxrow a hy
        exact forall_mem_append.mpr ⟨fun z hz => hR x a z hyx hxy (hbefore z hz),
          forall_mem_cons.mpr ⟨hyx, (pairwise_cons.mp (pairwise_append.mp hrow).2.1).1⟩⟩
      · obtain ⟨lower, hl, ha⟩ := mem_flatten.mp ha
        have hold := forall_mem_append.mp (hlower lower hl a ha)
        exact forall_mem_append.mpr
          ⟨hold.1, forall_mem_cons.mpr ⟨hxrows lower hl a ha, (forall_mem_cons.mp hold.2).2⟩⟩

/-- Inserting a letter into the upper of two rows keeps it on top of the lower one. -/
theorem _root_.List.IsRowAboveBy.bumpFirst_left [IsTrans α r] {upper lower : List α}
    (h : upper.IsRowAboveBy r lower) (x : α) :
    (bumpFirst (r x) x upper).1.IsRowAboveBy r lower := by
  induction upper generalizing lower with
  | nil => simp_all
  | cons u upper ih =>
    cases lower with
    | nil => simp
    | cons l lower =>
      obtain ⟨hul, h⟩ := isRowAboveBy_cons_cons.mp h
      by_cases hu : r x u
      · simpa [hu, h] using (_root_.trans hu hul : r x l)
      · simpa [hu, hul] using ih h

/-- The column step of row insertion: if `upper` sits on top of `lower` and inserting `x` into
`upper` bumps `y`, then the new upper row sits on top of the result of inserting `y` into `lower`.
The bumped letter lands weakly to the left of the column it left. -/
theorem _root_.List.IsRowAboveBy.bumpFirst [IsTrans α r] (hr : ∀ a b c, r a c → r a b ∨ r b c)
    {x y : α} {upper lower : List α} (h : upper.IsRowAboveBy r lower)
    (hbump : (bumpFirst (r x) x upper).2 = some y) :
    (bumpFirst (r x) x upper).1.IsRowAboveBy r (bumpFirst (r y) y lower).1 := by
  induction upper generalizing lower with
  | nil => simp at hbump
  | cons u upper ih =>
    by_cases hu : r x u
    · obtain rfl : u = y := by simpa [hu] using hbump
      cases lower with
      | nil => simp [hu]
      | cons l lower =>
        obtain ⟨hul, h⟩ := isRowAboveBy_cons_cons.mp h
        simp [hu, hul, h]
    · have hbump' : (TauCeti.bumpFirst (r x) x upper).2 = some y := by simpa [hu] using hbump
      -- The entry `u` passed by `x` is `r`-related to the bumped letter `y`, since `x` is.
      have huy : r u y := (hr x u y (of_bumpFirst_snd_eq_some hbump')).resolve_left hu
      cases lower with
      | nil => simp [hu, huy]
      | cons l lower =>
        obtain ⟨hul, h⟩ := isRowAboveBy_cons_cons.mp h
        by_cases hl : r y l
        · simpa [hu, hl, huy] using h.bumpFirst_left x
        · simpa [hu, hl, hul] using ih h hbump'

/-- **Row insertion preserves the column condition**: if every row sits on top of the next one, the
same holds after the insertion. The relation `r` is assumed transitive, and such that `r a c`
implies `r a b` or `r b c`. No ordering hypothesis on the rows is needed. -/
theorem _root_.List.IsChain.rowInsertBy [IsTrans α r] (hr : ∀ a b c, r a c → r a b ∨ r b c)
    {rows : List (List α)} (h : rows.IsChain (IsRowAboveBy r)) (x : α) :
    (rowInsertBy r x rows).IsChain (IsRowAboveBy r) := by
  induction rows generalizing x with
  | nil => simp
  | cons row rows ih =>
    obtain ⟨habove, hrows⟩ := isChain_isRowAboveBy_cons.mp h
    cases hb : (bumpFirst (r x) x row).2 with
    | none =>
      rw [rowInsertBy_cons_of_eq_none _ hb]
      exact isChain_isRowAboveBy_cons.mpr ⟨habove.bumpFirst_left x, hrows⟩
    | some y =>
      rw [rowInsertBy_cons_of_eq_some _ hb, isChain_isRowAboveBy_cons, headD_rowInsertBy]
      exact ⟨habove.bumpFirst hr hb, ih hrows y⟩

/-- **Row insertion preserves tableaux** for the comparison `r`, if `r` is transitive and `r a c`
implies `r a b` or `r b c`. -/
theorem _root_.List.IsTableauRowsBy.rowInsertBy [IsTrans α r]
    (hr : ∀ a b c, r a c → r a b ∨ r b c) {rows : List (List α)} (h : rows.IsTableauRowsBy r)
    (x : α) : (rowInsertBy r x rows).IsTableauRowsBy r :=
  ⟨nil_notMem_rowInsertBy x h.nil_notMem,
    forall_mem_rowInsertBy (fun x => pairwise_singleton _ x) (fun x _ hrow =>
      pairwise_bumpFirst x hrow (fun _ _ => id) fun _ _ _ _ hxy hzy hzx =>
        hzy (_root_.trans hzx hxy)) x h.pairwise,
    h.isChain.rowInsertBy hr x⟩

end TauCeti
