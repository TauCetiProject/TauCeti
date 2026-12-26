/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.RowInsertion
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.MinMax
public import TauCeti.Data.List.GetD
public import TauCeti.Order.Monotone.Basic

/-!
# Schensted row insertion into a tableau

A semistandard tableau is recorded here by its list of rows, from top to bottom: every row is
nonempty and weakly increasing, and each row sits on top of the next one, being at least as long
and strictly smaller in every column (`List.IsTableauRows`).

Row insertion `TauCeti.rowInsert x T` inserts the letter `x` into the first row by
`TauCeti.rowBump`; the letter bumped out of that row is inserted into the second row, and so on,
until a letter is appended at the end of a row (possibly a new row at the bottom). This is
Schensted's insertion `T ← x`, the step iterated by the Robinson--Schensted--Knuth
correspondence. Its basic properties are:

* the result is again a tableau (`List.IsTableauRows.rowInsert`);
* it has the letters of `T` together with `x` (`TauCeti.flatten_rowInsert_perm`);
* its shape is that of `T` with one cell added, at the end of the row
  `TauCeti.rowInsertIndex x T` (`TauCeti.length_getD_rowInsert`), and that cell is a corner
  (`TauCeti.length_getD_succ_rowInsertIndex_lt`).
* it commutes with a monotone relabelling `f` of the entries, provided that within each fibre of
  `f` the entries of lower rows are at most those of higher rows and `x` is at least every entry
  of its fibre (`TauCeti.rowInsert_map`); row insertion preserves this condition
  (`TauCeti.pairwise_rowInsert`).
* inserting the first row of a tableau, letter by letter, into the tableau of the remaining rows
  recovers the whole tableau (`List.IsTableauRows.foldl_rowInsert_eq_cons`).

Keeping only the entries of a tableau in a lower set of letters, and dropping the rows this makes
empty, leaves a tableau (`List.IsTableauRows.filter`).

Reverse insertion `TauCeti.reverseRowInsert k T` removes the last entry of row `k` and moves it
up by `TauCeti.reverseRowBump`, row by row, ejecting a letter from the first row. It undoes
insertion (`TauCeti.reverseRowInsert_rowInsert`), and conversely, from a corner of a tableau it
produces a tableau and a letter whose insertion recovers the original tableau with the new cell
at that corner (`TauCeti.rowInsert_reverseRowInsert`, `List.IsTableauRows.reverseRowInsert`).
So insertion is a bijection between pairs of a tableau and a letter, and tableaux with a chosen
corner (`TauCeti.rowInsertEquiv`). Iterating it over the letters of a word, and recording the
new cells, is the Robinson--Schensted--Knuth correspondence.

## Main definitions

* `List.IsRowAbove`: one row can sit directly on top of another in a semistandard tableau.
* `List.IsTableauRows`: the rows of a semistandard tableau.
* `TauCeti.appendToRow`: append a letter at the end of a given row of a list of rows.
* `TauCeti.dropLastOfRow`: remove the last letter of a given row of a list of rows.
* `TauCeti.rowInsert`: Schensted row insertion of a letter into a tableau.
* `TauCeti.rowInsertIndex`: the row in which row insertion adds its new cell.
* `TauCeti.reverseRowInsert`: reverse row insertion from the end of a given row.
* `TauCeti.rowInsertEquiv`: row insertion as a bijection onto tableaux with a chosen corner.

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Sections 1.1 and 4.1.
* B. E. Sagan, *The Symmetric Group*, 2nd ed., Springer GTM 203 (2001), Section 3.1.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. The induction behind
  `List.IsTableauRows.foldl_rowInsert_eq_cons`, on the inserted row with the letters already
  inserted as a prefix, is that of `EnumerativeCombinatorics.foldl_rowInsert_two_rows` in
  `EnumerativeCombinatorics/YoungTableau/Knuth/TwoRowExchange.lean`, which treats strictly
  increasing rows and at most two rows. `List.IsTableauRows.filter` generalizes
  `EnumerativeCombinatorics.isDistinctTableau_restrictRows` in
  `EnumerativeCombinatorics/YoungTableau/RowColumnInsertion.lean`, which restricts a tableau with
  distinct natural entries to the entries less than a bound.
-/

public section

namespace List

variable {α : Type*}

/-- The row `upper` can sit directly on top of the row `lower` in a semistandard tableau:
`lower` is no longer than `upper`, and each entry of `lower` is strictly greater than the entry
of `upper` above it. -/
structure IsRowAbove [LT α] (upper lower : List α) : Prop where
  /-- The lower row is no longer than the upper row. -/
  length_le : lower.length ≤ upper.length
  /-- Each entry of the lower row is strictly greater than the entry above it. -/
  getElem_lt : ∀ (j : ℕ) (hu : j < upper.length) (hl : j < lower.length), upper[j] < lower[j]

/-- Any row can sit on top of the empty row. -/
@[simp]
theorem isRowAbove_nil [LT α] (upper : List α) : upper.IsRowAbove [] :=
  ⟨by simp, fun _ _ hl => absurd hl (Nat.not_lt_zero _)⟩

/-- Only the empty row can be placed under the empty row. -/
@[simp]
theorem isRowAbove_nil_left [LT α] {lower : List α} : [].IsRowAbove lower ↔ lower = [] :=
  ⟨fun h => by simpa using h.length_le, fun h => h ▸ isRowAbove_nil []⟩

/-- Comparison of two nonempty rows: the first entries are compared, and so are the remaining
rows. -/
@[simp]
theorem isRowAbove_cons_cons [LT α] {a b : α} {upper lower : List α} :
    (a :: upper).IsRowAbove (b :: lower) ↔ a < b ∧ upper.IsRowAbove lower := by
  refine ⟨fun h => ⟨h.getElem_lt 0 (by simp) (by simp), by simpa using h.length_le,
    fun j hu hl => h.getElem_lt (j + 1) (by simpa using hu) (by simpa using hl)⟩, fun ⟨hab, h⟩ =>
    ⟨by simpa using h.length_le, fun j hu hl => ?_⟩⟩
  cases j with
  | zero => exact hab
  | succ j => exact h.getElem_lt j (by simpa using hu) (by simpa using hl)

/-- Lengthening the upper row keeps it on top of the lower row. -/
theorem IsRowAbove.append_right [LT α] {upper lower : List α} (h : upper.IsRowAbove lower)
    (extra : List α) : (upper ++ extra).IsRowAbove lower := by
  refine ⟨by simpa using h.length_le.trans (Nat.le_add_right _ _), fun j hu hl => ?_⟩
  rw [getElem_append_left (hl.trans_le h.length_le)]
  exact h.getElem_lt j _ hl

/-- Lengthening the lower row by an entry greater than the entry above it keeps the upper row on
top of it. -/
theorem IsRowAbove.append_singleton [LT α] {upper lower : List α} (h : upper.IsRowAbove lower)
    {a : α} (hlen : lower.length < upper.length) (ha : upper[lower.length] < a) :
    upper.IsRowAbove (lower ++ [a]) := by
  refine ⟨by simpa using Nat.succ_le_of_lt hlen, fun j hu hl => ?_⟩
  simp only [length_append, length_singleton] at hl
  rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
  · rw [getElem_append_left hl]
    exact h.getElem_lt j hu hl
  · simpa using ha

/-- If one row sits above a second, and the second above a third, the first sits above the
third. -/
theorem IsRowAbove.trans [LT α] [IsTrans α (· < ·)] {upper middle lower : List α}
    (h₁ : upper.IsRowAbove middle) (h₂ : middle.IsRowAbove lower) : upper.IsRowAbove lower :=
  ⟨h₂.length_le.trans h₁.length_le, fun j hu hl => IsTrans.trans _ _ _
    (h₁.getElem_lt j hu (hl.trans_le h₂.length_le)) (h₂.getElem_lt j _ hl)⟩

instance [LT α] [IsTrans α (· < ·)] : IsTrans (List α) IsRowAbove :=
  ⟨fun _ _ _ => IsRowAbove.trans⟩

/-- Keeping only the entries in a lower set, such as the entries less than a bound, keeps one row
on top of another. The lower row has to be weakly increasing, so that it loses only entries at its
end. -/
theorem IsRowAbove.filter [Preorder α] {p : α → Bool} (hp : IsLowerSet {a | p a})
    {upper lower : List α} (h : upper.IsRowAbove lower) (hs : lower.SortedLE) :
    (upper.filter p).IsRowAbove (lower.filter p) := by
  induction lower generalizing upper with
  | nil => simp
  | cons b lower ih =>
    obtain ⟨hb, hs⟩ := pairwise_cons.mp hs.pairwise
    cases upper with
    | nil => simp at h
    | cons a upper =>
      obtain ⟨hab, h⟩ := isRowAbove_cons_cons.mp h
      by_cases hpb : p b
      · have hpa : p a := hp hab.le hpb
        simpa [hpa, hpb, hab] using ih h hs.sortedLE
      · have : lower.filter p = [] := filter_eq_nil_iff.mpr fun c hc hpc => hpb (hp (hb c hc) hpc)
        simp [hpb, this]

/-- The rows, listed from top to bottom, of a semistandard tableau: every row is nonempty and
weakly increasing, and every row sits on top of the next one in the sense of `List.IsRowAbove`.
So the row lengths weakly decrease and the columns strictly increase. -/
structure IsTableauRows [Preorder α] (rows : List (List α)) : Prop where
  /-- No row is empty. -/
  nil_notMem : [] ∉ rows
  /-- Every row is weakly increasing. -/
  sortedLE : ∀ row ∈ rows, row.SortedLE
  /-- Every row sits on top of the next one. -/
  isChain : rows.IsChain IsRowAbove

variable [Preorder α]

/-- The empty tableau. -/
@[simp]
theorem isTableauRows_nil : IsTableauRows ([] : List (List α)) :=
  ⟨by simp, by simp, .nil⟩

/-- A tableau is a nonempty weakly increasing first row on top of a tableau. -/
theorem isTableauRows_cons {row : List α} {rows : List (List α)} :
    IsTableauRows (row :: rows) ↔ row ≠ [] ∧ row.SortedLE ∧ row.IsRowAbove (rows.headD []) ∧
      IsTableauRows rows := by
  constructor
  · rintro ⟨hne, hs, hc⟩
    rw [isChain_cons] at hc
    refine ⟨fun h => hne (h ▸ mem_cons_self), hs _ mem_cons_self, ?_,
      ⟨fun h => hne (mem_cons_of_mem _ h), fun r hr => hs r (mem_cons_of_mem _ hr), hc.2⟩⟩
    cases rows with
    | nil => exact isRowAbove_nil row
    | cons lower rows => exact hc.1 lower rfl
  · rintro ⟨hne, hs, habove, hrows⟩
    refine ⟨?_, ?_, isChain_cons.mpr ⟨?_, hrows.isChain⟩⟩
    · intro h
      rcases mem_cons.mp h with h | h
      · exact hne h.symm
      · exact hrows.nil_notMem h
    · simpa using ⟨hs, hrows.sortedLE⟩
    · cases rows with
      | nil => simp
      | cons lower rows => simpa using habove

/-- Deleting the first row of a tableau leaves a tableau. -/
theorem IsTableauRows.tail {row : List α} {rows : List (List α)}
    (h : IsTableauRows (row :: rows)) : IsTableauRows rows :=
  (isTableauRows_cons.mp h).2.2.2

/-- **Restricting a tableau to a lower set of letters**, such as the letters less than a bound:
keeping only the entries in the lower set, and dropping the rows this makes empty, leaves a
tableau. -/
theorem IsTableauRows.filter {p : α → Bool} (hp : IsLowerSet {a | p a}) {rows : List (List α)}
    (h : IsTableauRows rows) :
    IsTableauRows ((rows.map (List.filter p)).filter (!·.isEmpty)) where
  nil_notMem := by simp
  sortedLE := by
    simp only [mem_filter, mem_map]
    rintro _ ⟨⟨row, hrow, rfl⟩, -⟩
    exact ((h.sortedLE row hrow).pairwise.filter p).sortedLE
  isChain := by
    -- Being on top is transitive, so rows can be dropped from the chain.
    refine ((pairwise_map.mpr ?_).filter _).isChain
    exact h.isChain.pairwise.imp_of_mem fun _ hl habove => habove.filter hp (h.sortedLE _ hl)

/-- The row lengths of a tableau form a weakly decreasing list. -/
theorem IsTableauRows.sortedGE_map_length {rows : List (List α)} (h : IsTableauRows rows) :
    (rows.map List.length).SortedGE :=
  (isChain_map_of_isChain List.length (fun _ _ habove => habove.length_le) h.isChain).sortedGE

/-- Each row of a tableau weakly increases. Rows beyond the last one are read as empty. -/
theorem IsTableauRows.sortedLE_getD {rows : List (List α)} (h : IsTableauRows rows) (i : ℕ) :
    (rows.getD i []).SortedLE :=
  getD_of_forall_mem sortedLE_nil h.sortedLE i

/-- The first row of a tableau, read as empty if there is none, weakly increases. -/
theorem IsTableauRows.sortedLE_headD {rows : List (List α)} (h : IsTableauRows rows) :
    (rows.headD []).SortedLE := by
  rw [headD_eq_getD]
  exact h.sortedLE_getD 0

/-- The row lengths of a tableau weakly decrease. Rows beyond the last one are read as empty. -/
theorem IsTableauRows.length_getD_succ_le {rows : List (List α)} (h : IsTableauRows rows)
    (i : ℕ) : (rows.getD (i + 1) []).length ≤ (rows.getD i []).length := by
  induction rows generalizing i with
  | nil => simp
  | cons row rows ih =>
    obtain ⟨-, -, habove, hrows⟩ := isTableauRows_cons.mp h
    cases i with
    | zero =>
      cases rows with
      | nil => simp
      | cons lower rows => simpa using habove.length_le
    | succ i => simpa using ih hrows i

/-- Every row of a tableau below an empty row is empty. Rows beyond the last one are read as
empty. -/
theorem IsTableauRows.length_getD_eq_zero_of_le {rows : List (List α)} (h : IsTableauRows rows)
    {k i : ℕ} (hk : (rows.getD k []).length = 0) (hki : k ≤ i) : (rows.getD i []).length = 0 :=
  Nat.eq_zero_of_le_zero <| hk ▸
    antitone_nat_of_succ_le (f := fun i ↦ (rows.getD i []).length) h.length_getD_succ_le hki

/-- Each row of a tableau sits on top of the next one. Rows beyond the last one are read as
empty. -/
theorem IsTableauRows.isRowAbove_getD {rows : List (List α)} (h : IsTableauRows rows) (i : ℕ) :
    (rows.getD i []).IsRowAbove (rows.getD (i + 1) []) := by
  induction rows generalizing i with
  | nil => simp
  | cons row rows ih =>
    obtain ⟨-, -, habove, hrows⟩ := isTableauRows_cons.mp h
    cases i with
    | zero =>
      cases rows with
      | nil => simp
      | cons lower rows => simpa using habove
    | succ i => simpa using ih hrows i

/-- At a corner of the first row of a tableau, a first row with a single entry is the whole
tableau: the row below it is empty. -/
theorem IsTableauRows.eq_nil_of_dropLast_eq_nil {row : List α} {rows : List (List α)}
    (h : (row :: rows).IsTableauRows) (hk : (rows.getD 0 []).length < row.length)
    (hd : row.dropLast = []) : rows = [] := by
  obtain ⟨-, -, -, hrows⟩ := isTableauRows_cons.mp h
  cases rows with
  | nil => rfl
  | cons lower rows =>
    have h1 := congrArg length hd
    rw [length_dropLast, length_nil] at h1
    have := length_pos_iff.mpr (isTableauRows_cons.mp hrows).1
    simp at hk
    omega

/-- In a nonempty tableau whose largest entry is `a`, the highest row ending in `a` ends in a
corner: the row below it is strictly shorter. -/
theorem IsTableauRows.length_getD_succ_lt_of_getLast?_eq_some {rows : List (List α)}
    (h : rows.IsTableauRows) {a : α} (hmax : ∀ x ∈ rows.flatten, x ≤ a) {k : ℕ}
    (hk : (rows.getD k []).getLast? = some a) :
    (rows.getD (k + 1) []).length < (rows.getD k []).length := by
  obtain ⟨ys, hys⟩ := getLast?_eq_some_iff.mp hk
  by_contra hcon
  have hlen : ys.length < (rows.getD (k + 1) []).length := by
    rw [hys, length_append, length_singleton] at hcon
    omega
  have hlt := (h.isRowAbove_getD k).getElem_lt ys.length (by rw [hys]; simp) hlen
  have hx := hmax _ (mem_flatten_of_mem_getD (getElem_mem hlen))
  simp only [hys, getElem_append_right le_rfl, Nat.sub_self, getElem_singleton] at hlt
  exact absurd (hlt.trans_le hx) (lt_irrefl a)

end List

namespace List

variable {α : Type*} [PartialOrder α]

/-- In a tableau, the largest entry ends some row. -/
theorem IsTableauRows.exists_getLast?_getD_eq_some {rows : List (List α)} (h : rows.IsTableauRows)
    {a : α} (ha : a ∈ rows.flatten) (hmax : ∀ x ∈ rows.flatten, x ≤ a) :
    ∃ i, (rows.getD i []).getLast? = some a := by
  obtain ⟨row, hrow, har⟩ := mem_flatten.mp ha
  obtain ⟨i, hi, rfl⟩ := getElem_of_mem hrow
  refine ⟨i, ?_⟩
  rw [getD_eq_getElem?_getD, getElem?_eq_getElem hi, Option.getD_some]
  obtain hnil | ⟨ys, z, hyz⟩ := rows[i].eq_nil_or_concat'
  · simp [hnil] at har
  -- The last entry `z` of the row is at least every entry of the row, `a` among them.
  have hle : ∀ x ∈ ys, x ≤ z := by
    have hs := h.sortedLE _ (getElem_mem hi)
    rw [hyz, sortedLE_iff_pairwise, pairwise_append] at hs
    exact fun x hx => hs.2.2 x hx z mem_cons_self
  have hza : z = a := le_antisymm (hmax z (mem_flatten.mpr ⟨_, getElem_mem hi, by simp [hyz]⟩)) (by
    rw [hyz, mem_append, mem_singleton] at har
    rcases har with har | rfl
    · exact hle a har
    · exact le_rfl)
  simp [hyz, hza]

end List

namespace TauCeti

open List

section RowOperations

variable {α : Type*}

/-! ### Appending a letter to a row -/

/-- Append the letter `a` at the end of row `k` of a list of rows. If `k` is at least the number
of rows, `a` starts a new last row. -/
def appendToRow (a : α) : ℕ → List (List α) → List (List α)
  | _, [] => [[a]]
  | 0, row :: rows => (row ++ [a]) :: rows
  | k + 1, row :: rows => row :: appendToRow a k rows

/-- Appending to a row of the empty list of rows starts a new row. -/
theorem appendToRow_nil (a : α) (k : ℕ) : appendToRow a k [] = [[a]] := by cases k <;> rfl

/-- Appending to row `0` appends the letter to the first row. -/
@[simp]
theorem appendToRow_zero_cons (a : α) (row : List α) (rows : List (List α)) :
    appendToRow a 0 (row :: rows) = (row ++ [a]) :: rows := (rfl)

/-- Appending to row `k + 1` appends to row `k` of the remaining rows. -/
@[simp]
theorem appendToRow_succ_cons (a : α) (k : ℕ) (row : List α) (rows : List (List α)) :
    appendToRow a (k + 1) (row :: rows) = row :: appendToRow a k rows := (rfl)

/-- Appending to a row at or past the end of the list of rows starts a new last row. -/
@[simp]
theorem appendToRow_of_length_le (a : α) {s : ℕ} {rows : List (List α)} (hs : rows.length ≤ s) :
    appendToRow a s rows = rows ++ [[a]] := by
  induction rows generalizing s with
  | nil => exact appendToRow_nil a s
  | cons row rows ih =>
    cases s with
    | zero => simp at hs
    | succ s => simp [appendToRow_succ_cons, ih (by simpa using hs)]

/-- **The rows of `TauCeti.appendToRow a k`**: row `k` gains the letter `a` at its end, and every
other row is unchanged. Rows beyond the last one are read as empty. -/
theorem getD_appendToRow (a : α) {k : ℕ} {rows : List (List α)} (hk : k ≤ rows.length) (i : ℕ) :
    (appendToRow a k rows).getD i [] = if i = k then rows.getD k [] ++ [a] else rows.getD i [] := by
  induction rows generalizing k i with
  | nil =>
    obtain rfl : k = 0 := by simpa using hk
    cases i <;> simp [appendToRow]
  | cons row rows ih =>
    cases k with
    | zero => cases i <;> simp [appendToRow]
    | succ k =>
      cases i with
      | zero => simp [appendToRow]
      | succ i => simpa [appendToRow] using ih (by simpa using hk) i

/-- Appending to row `k` adds a new row exactly when `k` is the number of rows. -/
theorem length_appendToRow (a : α) {k : ℕ} {rows : List (List α)} (hk : k ≤ rows.length) :
    (appendToRow a k rows).length = max rows.length (k + 1) := by
  induction rows generalizing k with
  | nil =>
    obtain rfl : k = 0 := by simpa using hk
    simp [appendToRow]
  | cons row rows ih =>
    cases k with
    | zero => simp [appendToRow]
    | succ k =>
      simp only [appendToRow, length_cons, ih (by simpa using hk : k ≤ rows.length)]
      omega

/-- Appending to a row adds the letter to the entries. -/
theorem flatten_appendToRow_perm (a : α) (k : ℕ) (rows : List (List α)) :
    (appendToRow a k rows).flatten.Perm (rows.flatten ++ [a]) := by
  induction rows generalizing k with
  | nil => simp
  | cons row rows ih =>
    cases k with
    | zero =>
      simpa [appendToRow] using (perm_append_comm (l₁ := [a]) (l₂ := rows.flatten)).append_left row
    | succ k => simpa [appendToRow] using (ih k).append_left row

/-- Appending to a row commutes with relabelling the entries. -/
theorem appendToRow_map {β : Type*} (g : α → β) (a : α) (k : ℕ) (rows : List (List α)) :
    appendToRow (g a) k (rows.map (map g)) = (appendToRow a k rows).map (map g) := by
  induction rows generalizing k with
  | nil => simp
  | cons row rows ih => cases k <;> simp [ih]

/-- Appending `a` to row `s` puts `a` in row `s`, when `a` is not already present. -/
@[simp]
theorem findIdx?_mem_appendToRow_self [DecidableEq α] {a : α} {s : ℕ} {rows : List (List α)}
    (ha : ∀ row ∈ rows, a ∉ row) (hs : s ≤ rows.length) :
    (appendToRow a s rows).findIdx? (fun row => a ∈ row) = some s := by
  induction rows generalizing s with
  | nil =>
    obtain rfl : s = 0 := by simpa using hs
    simp
  | cons row rows ih =>
    cases s with
    | zero => simp [findIdx?_cons]
    | succ s =>
      simp [findIdx?_cons, ha row mem_cons_self,
        ih (fun r hr => ha r (mem_cons_of_mem _ hr)) (by simpa using hs)]

/-- Appending `a` to a row does not move any other letter. -/
@[simp]
theorem findIdx?_mem_appendToRow_of_ne [DecidableEq α] {a b : α} (hab : b ≠ a) (s : ℕ)
    (rows : List (List α)) :
    (appendToRow a s rows).findIdx? (fun row => b ∈ row) =
      rows.findIdx? (fun row => b ∈ row) := by
  induction rows generalizing s with
  | nil => simp [findIdx?_cons, hab]
  | cons row rows ih =>
    cases s with
    | zero => simp [findIdx?_cons, hab]
    | succ s => simp [findIdx?_cons, ih]

/-- **Appending to a row preserves tableaux** when the new cell is a corner of the new shape and
its entry fits: it is at least every entry of its row, and greater than the entry above it. -/
theorem _root_.List.IsTableauRows.appendToRow [Preorder α] {rows : List (List α)}
    (h : rows.IsTableauRows) {a : α} {k : ℕ}
    (hle : ∀ x ∈ rows.getD k [], x ≤ a)
    (habove : ∀ i, k = i + 1 → ∃ hlen : (rows.getD k []).length < (rows.getD i []).length,
      (rows.getD i [])[(rows.getD k []).length] < a) :
    (appendToRow a k rows).IsTableauRows := by
  -- A cell strictly below the last row has no row above it to rest on.
  have hk : k ≤ rows.length := by
    by_contra hlt
    obtain ⟨hlen, -⟩ := habove (k - 1) (by omega)
    rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)] at hlen
    simp at hlen
  induction rows generalizing k with
  | nil =>
    obtain rfl : k = 0 := by simpa using hk
    simpa [TauCeti.appendToRow, isTableauRows_cons] using
      sortedLE_iff_pairwise.mpr (pairwise_singleton _ a)
  | cons row rows ih =>
    obtain ⟨hne, hs, hab, hrows⟩ := isTableauRows_cons.mp h
    cases k with
    | zero =>
      refine isTableauRows_cons.mpr ⟨by simp, ?_, hab.append_right _, hrows⟩
      exact sortedLE_iff_pairwise.mpr (pairwise_append.mpr ⟨sortedLE_iff_pairwise.mp hs,
        pairwise_singleton _ _, fun x hx y hy => by
          simpa [mem_singleton.mp hy] using hle x (by simpa using hx)⟩)
    | succ k =>
      refine isTableauRows_cons.mpr ⟨hne, hs, ?_, ih hrows (by simpa using hle)
        (fun i hi => by simpa using habove (i + 1) (by omega)) (by simpa using hk)⟩
      cases k with
      | zero =>
        obtain ⟨hlen, hlt⟩ := habove 0 rfl
        cases rows with
        | nil => simpa [TauCeti.appendToRow] using (isRowAbove_nil row).append_singleton hlen hlt
        | cons lower rows => simpa [TauCeti.appendToRow] using hab.append_singleton hlen hlt
      | succ k =>
        cases rows with
        | nil => simp at hk
        | cons lower rows => simpa [TauCeti.appendToRow] using hab

/-! ### Removing the last letter of a row -/

/-- Remove the last letter of row `k` of a list of rows, deleting the row if it becomes empty.
At a corner of a tableau this undoes `TauCeti.appendToRow`. -/
def dropLastOfRow : ℕ → List (List α) → List (List α)
  | _, [] => []
  | 0, row :: rows => if row.dropLast = [] then rows else row.dropLast :: rows
  | k + 1, row :: rows => row :: dropLastOfRow k rows

/-- Removing a letter from the empty list of rows does nothing. -/
@[simp]
theorem dropLastOfRow_nil (k : ℕ) : dropLastOfRow k ([] : List (List α)) = [] := by
  cases k <;> rfl

/-- Removing the last letter of row `0` drops the last letter of the first row, deleting that row
if it becomes empty. -/
@[simp]
theorem dropLastOfRow_zero_cons (row : List α) (rows : List (List α)) :
    dropLastOfRow 0 (row :: rows) = if row.dropLast = [] then rows else row.dropLast :: rows :=
  (rfl)

/-- Removing the last letter of row `k + 1` removes the last letter of row `k` of the remaining
rows. -/
@[simp]
theorem dropLastOfRow_succ_cons (k : ℕ) (row : List α) (rows : List (List α)) :
    dropLastOfRow (k + 1) (row :: rows) = row :: dropLastOfRow k rows := (rfl)

/-- Removing the letter just appended to a row of a list of nonempty rows recovers the rows. -/
@[simp]
theorem dropLastOfRow_appendToRow (a : α) {k : ℕ} {rows : List (List α)}
    (hne : [] ∉ rows) (hk : k ≤ rows.length) : dropLastOfRow k (appendToRow a k rows) = rows := by
  induction rows generalizing k with
  | nil =>
    obtain rfl : k = 0 := by simpa using hk
    simp [appendToRow]
  | cons row rows ih =>
    have hrow : row ≠ [] := fun h => hne (h ▸ mem_cons_self)
    cases k with
    | zero => simp [appendToRow, hrow]
    | succ k =>
      simpa [appendToRow, dropLastOfRow] using
        ih (fun h => hne (mem_cons_of_mem _ h)) (by simpa using hk)

/-- **The rows of `TauCeti.dropLastOfRow k`** at a nonempty row: row `k` loses its last letter, and
every other row is unchanged, provided that deleting row `k` (when it has a single cell) shifts
only empty rows. Rows beyond the last one are read as empty. -/
theorem getD_dropLastOfRow {k : ℕ} {rows : List (List α)} (hk : 0 < (rows.getD k []).length)
    (hz : (rows.getD k []).length = 1 → ∀ i, k < i → (rows.getD i []).length = 0) (i : ℕ) :
    (dropLastOfRow k rows).getD i [] =
      if i = k then (rows.getD k []).dropLast else rows.getD i [] := by
  induction rows generalizing k i with
  | nil => simp at hk
  | cons row rows ih =>
    cases k with
    | zero =>
      by_cases hd : row.dropLast = []
      · have h1 : row.length = 1 := by
          have := congrArg length hd
          rw [length_dropLast, length_nil] at this
          simp only [getD_cons_zero] at hk
          omega
        have hzero (j : ℕ) : rows[j]?.getD [] = [] := by
          simpa using hz (by simpa using h1) (j + 1) (by omega)
        cases i <;> simp [dropLastOfRow, hd, hzero]
      · cases i <;> simp [dropLastOfRow, hd]
    | succ k =>
      cases i with
      | zero => simp [dropLastOfRow]
      | succ i =>
        simpa [dropLastOfRow] using ih (by simpa using hk)
          (fun h j hj => by simpa using hz (by simpa using h) (j + 1) (by omega)) i

/-- At a corner of a tableau, putting back the last letter of row `k` after removing it recovers
the tableau. -/
@[simp]
theorem appendToRow_dropLastOfRow [Preorder α] {k : ℕ} {rows : List (List α)}
    (h : rows.IsTableauRows) (hk : (rows[k + 1]?.getD []).length < (rows[k]?.getD []).length)
    {a : α} (ha : (rows[k]?.getD []).getLast? = some a) :
    appendToRow a k (dropLastOfRow k rows) = rows := by
  induction rows generalizing k with
  | nil => simp at ha
  | cons row rows ih =>
    cases k with
    | zero =>
      obtain ⟨ys, rfl⟩ := getLast?_eq_some_iff.mp (by simpa using ha)
      by_cases hd : ys = []
      · subst hd
        obtain rfl := h.eq_nil_of_dropLast_eq_nil (by simpa using hk) (by simp)
        simp [dropLastOfRow]
      · simp [dropLastOfRow, hd]
    | succ k =>
      simpa [appendToRow, dropLastOfRow] using ih h.tail (by simpa using hk) (by simpa using ha)

/-- **Removing a corner preserves tableaux**: deleting the last letter of a row that is longer than
the next one gives a tableau. -/
theorem _root_.List.IsTableauRows.dropLastOfRow [Preorder α] {k : ℕ}
    {rows : List (List α)} (h : rows.IsTableauRows)
    (hk : (rows.getD (k + 1) []).length < (rows.getD k []).length) :
    (dropLastOfRow k rows).IsTableauRows := by
  induction rows generalizing k with
  | nil => simp at hk
  | cons row rows ih =>
    obtain ⟨hne, hs, hab, hrows⟩ := isTableauRows_cons.mp h
    cases k with
    | zero =>
      by_cases hd : row.dropLast = []
      · simpa [TauCeti.dropLastOfRow, hd] using hrows
      · simp only [TauCeti.dropLastOfRow, hd, ite_false]
        have hk' : (rows.headD []).length ≤ row.dropLast.length := by
          cases rows with
          | nil => simp
          | cons lower rows => simp at hk ⊢; omega
        refine isTableauRows_cons.mpr ⟨hd, sortedLE_iff_pairwise.mpr
          ((sortedLE_iff_pairwise.mp hs).sublist (dropLast_sublist _)), ⟨hk', fun j hu hl => ?_⟩,
          hrows⟩
        rw [getElem_dropLast]
        exact hab.getElem_lt j (by simp at hu; omega) hl
    | succ k =>
      refine isTableauRows_cons.mpr ⟨hne, hs, ?_, ih hrows (by simpa using hk)⟩
      cases k with
      | zero =>
        cases rows with
        | nil => simp [TauCeti.dropLastOfRow]
        | cons lower rows =>
          by_cases hd : lower.dropLast = []
          · obtain rfl := hrows.eq_nil_of_dropLast_eq_nil (by simpa using hk) hd
            simp [TauCeti.dropLastOfRow, hd]
          · simp only [TauCeti.dropLastOfRow, hd, ite_false, headD_cons]
            refine ⟨by rw [length_dropLast]; exact (Nat.sub_le _ _).trans hab.length_le,
              fun j hu hl => ?_⟩
            rw [getElem_dropLast]
            exact hab.getElem_lt j hu _
      | succ k =>
        cases rows with
        | nil => simp [TauCeti.dropLastOfRow]
        | cons lower rows => simpa [TauCeti.dropLastOfRow] using hab

end RowOperations

variable {α : Type*} [LinearOrder α]

/-! ### Row insertion -/

/-- **Schensted row insertion** `T ← x` of a letter `x` into a tableau given by its rows `T`:
insert `x` into the first row by `TauCeti.rowBump`, insert the bumped letter into the next row,
and so on, until a letter is appended at the end of a row, possibly a new last row. -/
def rowInsert (x : α) : List (List α) → List (List α)
  | [] => [[x]]
  | row :: rows => (rowBump x row).1 :: (rowBump x row).2.elim rows (rowInsert · rows)

/-- The index of the row in which `TauCeti.rowInsert x T` adds its new cell. -/
def rowInsertIndex (x : α) : List (List α) → ℕ
  | [] => 0
  | row :: rows => (rowBump x row).2.elim 0 (rowInsertIndex · rows + 1)

/-- Inserting into the empty tableau gives a one-cell tableau. -/
@[simp]
theorem rowInsert_nil (x : α) : rowInsert x [] = [[x]] := (rfl)

/-- Inserting into the empty tableau adds its cell in the first row. -/
@[simp]
theorem rowInsertIndex_nil (x : α) : rowInsertIndex x [] = 0 := (rfl)

/-- If nothing is bumped from the first row, insertion stops there. -/
theorem rowInsert_cons_of_eq_none {x : α} {row : List α} (rows : List (List α))
    (h : (rowBump x row).2 = none) : rowInsert x (row :: rows) = (rowBump x row).1 :: rows := by
  simp [rowInsert, h]

/-- A letter bumped from the first row is inserted into the remaining rows. -/
theorem rowInsert_cons_of_eq_some {x y : α} {row : List α} (rows : List (List α))
    (h : (rowBump x row).2 = some y) :
    rowInsert x (row :: rows) = (rowBump x row).1 :: rowInsert y rows := by
  simp [rowInsert, h]

/-- Inserting a letter into a tableau inserts it into the first row, and then inserts the bumped
letter, if there is one, into the remaining rows. -/
theorem rowInsert_cons (x : α) (row : List α) (rows : List (List α)) :
    rowInsert x (row :: rows) =
      (rowBump x row).1 :: (rowBump x row).2.toList.foldl (fun T y => rowInsert y T) rows := by
  cases h : (rowBump x row).2 <;> simp [rowInsert, h]

/-- If nothing is bumped from the first row, the new cell is in the first row. -/
theorem rowInsertIndex_cons_of_eq_none {x : α} {row : List α} (rows : List (List α))
    (h : (rowBump x row).2 = none) : rowInsertIndex x (row :: rows) = 0 := by
  simp [rowInsertIndex, h]

/-- If a letter is bumped from the first row, the new cell is where its insertion into the
remaining rows puts it. -/
theorem rowInsertIndex_cons_of_eq_some {x y : α} {row : List α} (rows : List (List α))
    (h : (rowBump x row).2 = some y) :
    rowInsertIndex x (row :: rows) = rowInsertIndex y rows + 1 := by
  simp [rowInsertIndex, h]

/-- The first row of `T ← x` is the first row of `T` (empty if `T` is) after the first bump. -/
theorem headD_rowInsert (x : α) (rows : List (List α)) :
    (rowInsert x rows).headD [] = (rowBump x (rows.headD [])).1 := by
  cases rows with
  | nil => simp
  | cons row rows => cases h : (rowBump x row).2 <;> simp [rowInsert, h]

/-- **Row insertion conserves the letters**: `T ← x` has the letters of `T` together with `x`. -/
theorem flatten_rowInsert_perm (x : α) (rows : List (List α)) :
    (rowInsert x rows).flatten.Perm (x :: rows.flatten) := by
  induction rows generalizing x with
  | nil => simp
  | cons row rows ih =>
    have hp := rowBump_perm x row
    cases h : (rowBump x row).2 with
    | none =>
      rw [rowInsert_cons_of_eq_none rows h, flatten_cons, flatten_cons, ← cons_append]
      exact Perm.append_right _ (by simpa [h] using hp)
    | some y =>
      rw [rowInsert_cons_of_eq_some rows h, flatten_cons, flatten_cons, ← cons_append]
      refine ((ih y).append_left _).trans ?_
      rw [h] at hp
      simpa using hp.append_right rows.flatten

section Map

variable {β : Type*} {f : α → β}

/-- **Row insertion commutes with a monotone relabelling** `f` of the entries, provided that
within each fibre of `f` the entries of lower rows are at most those of higher rows, and the
inserted letter is at least every entry in its fibre. Then `f(T ← x) = f(T) ← f(x)`, and the new
cell is in the same row. -/
theorem rowInsert_map [LinearOrder β] (hf : Monotone f) {x : α} {rows : List (List α)}
    (hpw : rows.Pairwise fun upper lower => ∀ a ∈ lower, ∀ b ∈ upper, f a = f b → a ≤ b)
    (hx : ∀ row ∈ rows, ∀ a ∈ row, f a = f x → a ≤ x) :
    rowInsert (f x) (rows.map (map f)) = (rowInsert x rows).map (map f) ∧
      rowInsertIndex (f x) (rows.map (map f)) = rowInsertIndex x rows := by
  induction rows generalizing x with
  | nil => simp
  | cons row rows ih =>
    rw [pairwise_cons] at hpw
    have hbump := rowBump_map (f := f) (x := x) (row := row) fun z hz =>
      (hf.lt_iff_lt_of_eq_imp_le (hx row mem_cons_self z hz)).symm
    cases hb : (rowBump x row).2 with
    | none =>
      rw [hb, Option.map_none] at hbump
      have hb' : (rowBump (f x) (row.map f)).2 = none := by rw [hbump]
      rw [map_cons, rowInsert_cons_of_eq_none _ hb', rowInsertIndex_cons_of_eq_none _ hb',
        rowInsert_cons_of_eq_none _ hb, rowInsertIndex_cons_of_eq_none _ hb, hbump]
      simp
    | some y =>
      rw [hb, Option.map_some] at hbump
      have hb' : (rowBump (f x) (row.map f)).2 = some (f y) := by rw [hbump]
      obtain ⟨hins, hidx⟩ := ih hpw.2 fun r hr a ha =>
        hpw.1 r hr a ha y (mem_of_rowBump_snd_eq_some hb)
      rw [map_cons, rowInsert_cons_of_eq_some _ hb', rowInsertIndex_cons_of_eq_some _ hb',
        rowInsert_cons_of_eq_some _ hb, rowInsertIndex_cons_of_eq_some _ hb, hbump, hins, hidx]
      simp

/-- Insertion into weakly increasing rows preserves the hypothesis of `TauCeti.rowInsert_map` on
the rows: if within each fibre of the monotone map `f` the entries of lower rows of `T` are at most
those of higher rows, and `x` is at least every entry in its fibre, then within each fibre of `f`
the entries of lower rows of `T ← x` are at most those of higher rows. -/
theorem pairwise_rowInsert [PartialOrder β] (hf : Monotone f) {x : α} {rows : List (List α)}
    (hsort : ∀ row ∈ rows, row.SortedLE)
    (hpw : rows.Pairwise fun upper lower => ∀ a ∈ lower, ∀ b ∈ upper, f a = f b → a ≤ b)
    (hx : ∀ row ∈ rows, ∀ a ∈ row, f a = f x → a ≤ x) :
    (rowInsert x rows).Pairwise fun upper lower =>
      ∀ a ∈ lower, ∀ b ∈ upper, f a = f b → a ≤ b := by
  induction rows generalizing x with
  | nil => simp
  | cons row rows ih =>
    rw [pairwise_cons] at hpw
    cases hbump : (rowBump x row).2 with
    | none =>
      rw [rowInsert_cons_of_eq_none _ hbump,
        rowBump_of_forall_le x row ((rowBump_snd_eq_none_iff x row).mp hbump), pairwise_cons]
      refine ⟨fun r hr a ha b hb hab => ?_, hpw.2⟩
      rcases mem_append.mp hb with hb | hb
      · exact hpw.1 r hr a ha b hb hab
      · obtain rfl := mem_singleton.mp hb
        exact hx r (mem_cons_of_mem _ hr) a ha hab
    | some y =>
      have hy := mem_of_rowBump_snd_eq_some hbump
      have hxy : f x < f y :=
        (hf.lt_iff_lt_of_eq_imp_le (hx row mem_cons_self y hy)).mpr
          (lt_of_rowBump_snd_eq_some hbump)
      obtain ⟨before, after, hrow, hout, hle, -⟩ :=
        (rowBump_eq_some_iff x y row (rowBump x row).1).mp (Prod.ext rfl hbump)
      rw [rowInsert_cons_of_eq_some _ hbump, hout, pairwise_cons]
      refine ⟨fun r hr a ha b hb hab => ?_, ih (fun r hr => hsort r (mem_cons_of_mem _ hr)) hpw.2
        fun r hr a ha => hpw.1 r hr a ha y hy⟩
      -- An entry of `rowInsert y rows` is the bumped letter `y` or an entry of a lower row.
      rcases mem_cons.mp ((flatten_rowInsert_perm y rows).subset (mem_flatten_of_mem hr ha))
        with rfl | ha'
      · have hsorted := hsort row mem_cons_self
        rw [hrow, sortedLE_append, sortedLE_cons] at hsorted
        rcases mem_append.mp hb with hb | hb
        · exact absurd hab (((hf (hle b hb)).trans_lt hxy).ne')
        rcases mem_cons.mp hb with rfl | hb
        · exact absurd hab hxy.ne'
        · exact hsorted.2.1.1 b hb
      · obtain ⟨r', hr', ha'⟩ := mem_flatten.mp ha'
        rcases mem_append.mp hb with hb | hb
        · exact hpw.1 r' hr' a ha' b (hrow ▸ mem_append_left _ hb) hab
        rcases mem_cons.mp hb with rfl | hb
        · exact hx r' (mem_cons_of_mem _ hr') a ha' hab
        · exact hpw.1 r' hr' a ha' b (hrow ▸ mem_append_right _ (mem_cons_of_mem _ hb)) hab

end Map

/-- The new cell is in an existing row or in the row just below the last one. -/
theorem rowInsertIndex_le_length (x : α) (rows : List (List α)) :
    rowInsertIndex x rows ≤ rows.length := by
  induction rows generalizing x with
  | nil => simp
  | cons row rows ih =>
    cases h : (rowBump x row).2 with
    | none => simp [rowInsertIndex_cons_of_eq_none rows h]
    | some y => simpa [rowInsertIndex_cons_of_eq_some rows h] using ih y

/-- **The shape of `T ← x`**: the row `TauCeti.rowInsertIndex x T` gains one cell and every
other row keeps its length. Rows beyond the last one are read as empty. -/
theorem length_getD_rowInsert (x : α) (rows : List (List α)) (i : ℕ) :
    ((rowInsert x rows).getD i []).length =
      (rows.getD i []).length + if i = rowInsertIndex x rows then 1 else 0 := by
  induction rows generalizing x i with
  | nil => cases i <;> simp
  | cons row rows ih =>
    have hl := length_rowBump x row
    cases h : (rowBump x row).2 with
    | none =>
      rw [h] at hl
      rw [rowInsert_cons_of_eq_none rows h, rowInsertIndex_cons_of_eq_none rows h]
      cases i <;> simp_all
    | some y =>
      rw [h] at hl
      rw [rowInsert_cons_of_eq_some rows h, rowInsertIndex_cons_of_eq_some rows h]
      cases i with
      | zero => simp_all
      | succ i => simpa using ih y i

/-- `T ← x` has one more row than `T` exactly when the new cell starts a new row. -/
theorem length_rowInsert (x : α) (rows : List (List α)) :
    (rowInsert x rows).length = max rows.length (rowInsertIndex x rows + 1) := by
  induction rows generalizing x with
  | nil => simp
  | cons row rows ih =>
    cases h : (rowBump x row).2 with
    | none => simp [rowInsert_cons_of_eq_none rows h, rowInsertIndex_cons_of_eq_none rows h]
    | some y =>
      simp only [rowInsert_cons_of_eq_some rows h, rowInsertIndex_cons_of_eq_some rows h,
        length_cons, ih y]
      omega

/-- The row to which `TauCeti.rowInsert_appendToRow` moves a letter appended to row `s` of `T`
is a row of `T ← x` or the row just below its last one: it is `s + 1` if the new cell of `T ← x`
is in row `s`, and `s` otherwise. -/
theorem le_length_rowInsert (x : α) {s : ℕ} {rows : List (List α)} (hs : s ≤ rows.length) :
    (if rowInsertIndex x rows = s then s + 1 else s) ≤ (rowInsert x rows).length := by
  have hle := rowInsertIndex_le_length x rows
  rw [length_rowInsert]
  split_ifs <;> omega

/-- Inserting a letter at least as large as every entry of the first row appends it to the first
row. -/
theorem rowInsert_of_forall_le {k : α} {rows : List (List α)}
    (h : ∀ z ∈ rows.headD [], z ≤ k) : rowInsert k rows = appendToRow k 0 rows := by
  cases rows with
  | nil => simp
  | cons row rows =>
    rw [rowInsert_cons_of_eq_none rows (by simpa using h), rowBump_of_forall_le k row h]
    simp

/-- Inserting a letter at least as large as every entry of the first row adds its cell to the
first row. -/
theorem rowInsertIndex_of_forall_le {k : α} {rows : List (List α)}
    (h : ∀ z ∈ rows.headD [], z ≤ k) : rowInsertIndex k rows = 0 := by
  cases rows with
  | nil => simp
  | cons row rows => exact rowInsertIndex_cons_of_eq_none rows (by simpa using h)

/-- Insertion past a larger letter, computing both the new tableau and its new cell. -/
private theorem rowInsert_appendToRow_and_rowInsertIndex_appendToRow {x k : α} {s : ℕ}
    {rows : List (List α)} (hx : x < k) (h : ∀ z ∈ rows.flatten, z < k) (hs : s ≤ rows.length) :
    rowInsert x (appendToRow k s rows) =
        appendToRow k (if rowInsertIndex x rows = s then s + 1 else s) (rowInsert x rows) ∧
      rowInsertIndex x (appendToRow k s rows) =
        if rowInsertIndex x rows = s then s + 1 else rowInsertIndex x rows := by
  induction rows generalizing x s with
  | nil =>
    obtain rfl : s = 0 := by simpa using hs
    have hb : (rowBump x [k]).2 = some k := by simp [hx]
    rw [appendToRow_nil, rowInsert_cons_of_eq_some [] hb, rowInsertIndex_cons_of_eq_some [] hb]
    simp [rowBump_cons_of_lt _ hx]
  | cons row rows ih =>
    have hrows : ∀ z ∈ rows.flatten, z < k := fun z hz => h z (by simp_all)
    cases s with
    | zero =>
      cases hb : (rowBump x row).2 with
      | none =>
        have hle : ∀ z ∈ row, z ≤ x := (rowBump_snd_eq_none_iff x row).mp hb
        have hbk : (rowBump x (row ++ [k])).2 = some k := by
          rw [rowBump_append x row [k] hle]
          simp [hx]
        have hk : ∀ z ∈ rows.headD [], z ≤ k := fun z hz =>
          (hrows z (by cases rows <;> simp_all)).le
        simp [rowInsert_cons_of_eq_some rows hbk, rowInsertIndex_cons_of_eq_some rows hbk,
          rowInsert_cons_of_eq_none rows hb, rowInsertIndex_cons_of_eq_none rows hb,
          rowInsert_of_forall_le hk, rowInsertIndex_of_forall_le hk, rowBump_append x row [k] hle,
          rowBump_of_forall_le x row hle, hx]
      | some y =>
        have hb' : (rowBump x (row ++ [k])).2 = some y := by
          rw [rowBump_append_of_snd_eq_some hb]
        simp [rowInsert_cons_of_eq_some rows hb', rowInsertIndex_cons_of_eq_some rows hb',
          rowInsert_cons_of_eq_some rows hb, rowInsertIndex_cons_of_eq_some rows hb,
          rowBump_append_of_snd_eq_some hb]
    | succ s =>
      cases hb : (rowBump x row).2 with
      | none =>
        simp [rowInsert_cons_of_eq_none _ hb, rowInsertIndex_cons_of_eq_none _ hb]
      | some y =>
        have hy : y < k := h y (mem_flatten_of_mem mem_cons_self (mem_of_rowBump_snd_eq_some hb))
        obtain ⟨ih₁, ih₂⟩ := ih hy hrows (by simpa using hs)
        simp only [appendToRow_succ_cons, rowInsert_cons_of_eq_some _ hb,
          rowInsertIndex_cons_of_eq_some _ hb, ih₁, ih₂]
        constructor <;> split_ifs <;> simp_all

/-- **Insertion past a larger letter.** Let `k` be strictly larger than `x` and than every entry
of `rows`, and append `k` to row `s`. Inserting `x` then gives the insertion of `x` into `rows`
with `k` appended to row `s`, unless the insertion of `x` into `rows` ends in row `s`: in that
case `x`'s bumping path displaces `k`, which moves to the end of row `s + 1`. A row `s` past the
last row is read as the row just below it. -/
theorem rowInsert_appendToRow {x k : α} {s : ℕ} {rows : List (List α)} (hx : x < k)
    (h : ∀ z ∈ rows.flatten, z < k) :
    rowInsert x (appendToRow k s rows) =
      appendToRow k (if rowInsertIndex x rows = s then s + 1 else s) (rowInsert x rows) := by
  by_cases hs : s ≤ rows.length
  · exact (rowInsert_appendToRow_and_rowInsertIndex_appendToRow hx h hs).1
  -- Past the last row, appending to row `s` starts a new row, exactly as for `s = rows.length`.
  have hle := rowInsertIndex_le_length x rows
  have hlen := length_rowInsert x rows
  have h1 := (rowInsert_appendToRow_and_rowInsertIndex_appendToRow hx h (le_refl rows.length)).1
  have hL : appendToRow k s rows = appendToRow k rows.length rows := by
    rw [appendToRow_of_length_le k (by omega : rows.length ≤ s), appendToRow_of_length_le k le_rfl]
  have hne : rowInsertIndex x rows ≠ s := by omega
  have e₁ : appendToRow k s (rowInsert x rows) = rowInsert x rows ++ [[k]] :=
    appendToRow_of_length_le k (by omega)
  have e₂ : appendToRow k (if rowInsertIndex x rows = rows.length then rows.length + 1
      else rows.length) (rowInsert x rows) = rowInsert x rows ++ [[k]] :=
    appendToRow_of_length_le k (by split_ifs <;> omega)
  rw [hL, h1, e₂]
  simp only [hne, ↓reduceIte]
  exact e₁.symm

/-- **The new cell of an insertion past a larger letter.** In the situation of
`TauCeti.rowInsert_appendToRow`, the new cell is in the same row as for the insertion of `x` into
`rows`, unless that row is `s`, in which case it is the cell of `k` at the end of row `s + 1`. -/
theorem rowInsertIndex_appendToRow {x k : α} {s : ℕ} {rows : List (List α)} (hx : x < k)
    (h : ∀ z ∈ rows.flatten, z < k) (hs : s ≤ rows.length) :
    rowInsertIndex x (appendToRow k s rows) =
      if rowInsertIndex x rows = s then s + 1 else rowInsertIndex x rows :=
  (rowInsert_appendToRow_and_rowInsertIndex_appendToRow hx h hs).2

/-! ### Insertion preserves tableaux -/

/-- Lowering the entry in column `j` of `upper` keeps `upper` on top of `lower`. -/
private theorem isRowAbove_set_of_le {x : α} {upper lower : List α} {j : ℕ}
    (h : upper.IsRowAbove lower) (hj : j < upper.length) (hx : x ≤ upper[j]) :
    (upper.set j x).IsRowAbove lower := by
  refine ⟨by simpa using h.length_le, fun c hu hl => ?_⟩
  rw [getElem_set]
  split_ifs with hjc
  · subst hjc
    exact hx.trans_lt (h.getElem_lt _ hj hl)
  · exact h.getElem_lt c (by simpa using hu) hl

/-- If `upper` sits on top of `lower`, `y = upper[j]`, and the first `k ≤ lower.length` entries of
`lower` are at most `y`, then `k ≤ j`. -/
private theorem le_of_forall_getElem_le {y : α} {upper lower : List α} {j k : ℕ}
    (h : upper.IsRowAbove lower) (hj : j < upper.length) (hUj : upper[j] = y)
    (hk : k ≤ lower.length) (hle : ∀ (i : ℕ) (hi : i < k), lower[i]'(by omega) ≤ y) : k ≤ j := by
  by_contra hcon
  have := h.getElem_lt j hj (by omega)
  exact absurd (hle j (by omega)) (not_le.mpr (hUj ▸ this))

/-- If `j` is a column of `upper`, `x < y`, and the entries of `upper` before column `j` are at
most `x`, then the entry of `upper.set j x` in any column `k ≤ j` is less than `y`. -/
private theorem getElem_set_lt_of_le {x y : α} {upper : List α} {j k : ℕ}
    (hj : j < upper.length) (hpre : ∀ (i : ℕ) (hi : i < j), upper[i] ≤ x) (hxy : x < y)
    (hk : k ≤ j) (hk' : k < (upper.set j x).length) : (upper.set j x)[k] < y := by
  rw [getElem_set]
  split_ifs with hjk
  · exact hxy
  · exact (hpre k (by omega)).trans_lt hxy

/-- The column step of row insertion when the bumped letter `y` is appended to the lower row: if
`upper` sits on top of `lower`, every entry of `lower` is at most `y`, and `x < y` replaces
`upper[j] = y` in column `j` of `upper`, the entries of `upper` before column `j` being at most `x`,
then the new upper row sits on top of `lower` with `y` appended. -/
private theorem isRowAbove_set_append_of_forall_le {x y : α} {upper lower : List α} {j : ℕ}
    (h : upper.IsRowAbove lower) (hj : j < upper.length) (hUj : upper[j] = y)
    (hpre : ∀ (i : ℕ) (hi : i < j), upper[i] ≤ x) (hxy : x < y) (hle : ∀ z ∈ lower, z ≤ y) :
    (upper.set j x).IsRowAbove (lower ++ [y]) := by
  have hlen : lower.length ≤ j :=
    le_of_forall_getElem_le h hj hUj le_rfl fun i hi => hle _ (getElem_mem _)
  exact (isRowAbove_set_of_le h hj (hUj ▸ hxy.le)).append_singleton
    (by simpa using hlen.trans_lt hj) (getElem_set_lt_of_le hj hpre hxy hlen _)

/-- The column step of row insertion when the bumped letter `y` bumps in turn: if `upper` sits on
top of `lower`, `x < y` replaces `upper[j] = y` in column `j` of `upper` (the entries of `upper`
before column `j` being at most `x`), and `y` replaces the entry in column `j'` of `lower` (the
entries of `lower` before column `j'` being at most `y`), then the new upper row sits on top of the
new lower row. -/
private theorem isRowAbove_set_set {x y : α} {upper lower : List α} {j j' : ℕ}
    (h : upper.IsRowAbove lower) (hj : j < upper.length) (hUj : upper[j] = y)
    (hpre : ∀ (i : ℕ) (hi : i < j), upper[i] ≤ x) (hxy : x < y)
    (hj' : j' < lower.length) (hpre' : ∀ (i : ℕ) (hi : i < j'), lower[i] ≤ y) :
    (upper.set j x).IsRowAbove (lower.set j' y) := by
  have hjj : j' ≤ j := le_of_forall_getElem_le h hj hUj hj'.le hpre'
  have hset := isRowAbove_set_of_le h hj (hUj ▸ hxy.le)
  refine ⟨by simpa using hset.length_le, fun c hu hl => ?_⟩
  simp only [List.length_set] at hl
  by_cases hc : j' = c
  · subst hc
    rw [getElem_set_self]
    exact getElem_set_lt_of_le hj hpre hxy hjj hu
  · rw [getElem_set_ne hc]
    exact hset.getElem_lt c hu (by simpa using hl)

/-- The column step of row insertion: if `upper` sits on top of `lower` and inserting `x` into
`upper` bumps `y`, then the new upper row sits on top of the result of inserting `y` into
`lower`. The bumped letter lands weakly to the left of the column it left. -/
private theorem isRowAbove_rowBump {x y : α} {upper lower : List α}
    (h : upper.IsRowAbove lower) (hbump : (rowBump x upper).2 = some y) :
    (rowBump x upper).1.IsRowAbove (rowBump y lower).1 := by
  obtain ⟨j, hj, hU', hUj, hpre, hxy⟩ :=
    exists_set_of_rowBump_snd_eq_some hbump
  rw [hU']
  cases hlow : (rowBump y lower).2 with
  | none =>
    have hle := (rowBump_snd_eq_none_iff y lower).mp hlow
    rw [rowBump_of_forall_le y lower hle]
    exact isRowAbove_set_append_of_forall_le h hj hUj hpre hxy hle
  | some w =>
    obtain ⟨j', hj', hL', -, hpre', -⟩ := exists_set_of_rowBump_snd_eq_some hlow
    rw [hL']
    exact isRowAbove_set_set h hj hUj hpre hxy hj' hpre'

/-- **Row insertion preserves tableaux.** -/
theorem _root_.List.IsTableauRows.rowInsert {rows : List (List α)} (h : rows.IsTableauRows)
    (x : α) : (rowInsert x rows).IsTableauRows := by
  induction rows generalizing x with
  | nil => simp [isTableauRows_cons, sortedLE_nil]
  | cons row rows ih =>
    obtain ⟨hne, hs, habove, hrows⟩ := isTableauRows_cons.mp h
    have hs' := sortedLE_rowBump x hs
    have hne' : (rowBump x row).1 ≠ [] := by
      have := length_rowBump x row
      intro h0
      rw [h0] at this
      cases hb : (rowBump x row).2 <;> simp_all
    cases hb : (rowBump x row).2 with
    | none =>
      rw [rowInsert_cons_of_eq_none rows hb]
      refine isTableauRows_cons.mpr ⟨hne', hs', ?_, hrows⟩
      rw [rowBump_of_forall_le x row ((rowBump_snd_eq_none_iff x row).mp hb)]
      exact habove.append_right _
    | some y =>
      rw [rowInsert_cons_of_eq_some rows hb]
      refine isTableauRows_cons.mpr ⟨hne', hs', ?_, ih hrows y⟩
      rw [headD_rowInsert]
      exact isRowAbove_rowBump habove hb

/-- The row below the new cell of `T ← x` is strictly shorter than the row gaining the cell.
Only weakly decreasing original row lengths are needed. -/
theorem length_getD_succ_rowInsertIndex_lt {rows : List (List α)}
    (h : (rows.map List.length).SortedGE) (x : α) :
    ((rowInsert x rows).getD (rowInsertIndex x rows + 1) []).length <
      ((rowInsert x rows).getD (rowInsertIndex x rows) []).length := by
  rw [length_getD_rowInsert, length_getD_rowInsert, ite_eq_right (by omega), ite_eq_left rfl]
  simp only [Nat.add_zero]
  apply Nat.lt_succ_of_le
  by_cases hi : rowInsertIndex x rows + 1 < rows.length
  · have hj : rowInsertIndex x rows < rows.length := by omega
    rw [List.getD_eq_getElem rows [] hi, List.getD_eq_getElem rows [] hj]
    have hlen := h.getElem_ge_getElem_of_le (hi := by simpa using hi)
      (hj := by simpa using hj) (Nat.le_succ _)
    rw [List.getElem_map, List.getElem_map] at hlen
    exact hlen
  · rw [List.getD_eq_default rows [] (Nat.le_of_not_gt hi)]
    simp

/-- **A new cell below the first row sits under a longer row**: if `T ← x` adds its cell in row
`i + 1`, then row `i + 1` of `T` is strictly shorter than row `i`. -/
theorem length_getD_succ_lt_of_rowInsertIndex_eq_succ {rows : List (List α)}
    (h : rows.IsTableauRows) {x : α} {i : ℕ} (hi : rowInsertIndex x rows = i + 1) :
    (rows.getD (i + 1) []).length < (rows.getD i []).length := by
  have := (h.rowInsert x).length_getD_succ_le i
  rw [length_getD_rowInsert, length_getD_rowInsert, hi] at this
  split_ifs at this <;> omega

/-! ### Inserting a row on top of a tableau -/

/-- If `row` sits on top of `lower`, and the entries of `before` are at most those of `row`, then
inserting the letters of `row` one after another into the list of rows with first row
`before ++ lower` replaces `lower` by `row` in the first row and bumps the entries of `lower`, from
left to right, into the remaining rows. -/
private theorem foldl_rowInsert_append_cons {row lower : List α} (before : List α)
    (rows : List (List α)) (hs : row.SortedLE) (habove : row.IsRowAbove lower)
    (hle : ∀ a ∈ before, ∀ x ∈ row, a ≤ x) :
    row.foldl (fun T x => rowInsert x T) ((before ++ lower) :: rows) =
      (before ++ row) :: lower.foldl (fun T x => rowInsert x T) rows := by
  induction row generalizing before lower rows with
  | nil =>
    obtain rfl := isRowAbove_nil_left.mp habove
    simp
  | cons x row ih =>
    have hbefore : ∀ a ∈ before, a ≤ x := fun a ha => hle a ha x mem_cons_self
    obtain ⟨hx, hs⟩ := sortedLE_cons.mp hs
    have hle' : ∀ a ∈ before ++ [x], ∀ y ∈ row, a ≤ y :=
      forall_mem_append.mpr ⟨fun a ha y hy => hle a ha y (mem_cons_of_mem _ hy), by simpa using hx⟩
    cases lower with
    | nil =>
      have hb : rowInsert x (before :: rows) = appendToRow x 0 (before :: rows) :=
        rowInsert_of_forall_le (by simpa using hbefore)
      simpa [hb] using ih (before ++ [x]) rows hs (isRowAbove_nil row) hle'
    | cons y lower =>
      obtain ⟨hxy, habove⟩ := isRowAbove_cons_cons.mp habove
      have hb := (rowBump_eq_some_iff x y (before ++ y :: lower) _).mpr
        ⟨before, lower, rfl, rfl, hbefore, hxy⟩
      simpa [rowInsert_cons_of_eq_some rows (congrArg Prod.snd hb), hb]
        using ih (before ++ [x]) (rowInsert y rows) hs habove hle'

/-- **Inserting the first row of a tableau into the remaining rows recovers the tableau**: its
letters, inserted from left to right, push every remaining row down by one. -/
theorem _root_.List.IsTableauRows.foldl_rowInsert_eq_cons {row : List α} {rows : List (List α)}
    (h : (row :: rows).IsTableauRows) :
    row.foldl (fun T x => rowInsert x T) rows = row :: rows := by
  induction rows generalizing row with
  | nil =>
    obtain ⟨hne, hs, -⟩ := isTableauRows_cons.mp h
    obtain ⟨x, row, rfl⟩ := exists_cons_of_ne_nil hne
    obtain ⟨hx, hs⟩ := sortedLE_cons.mp hs
    simpa using foldl_rowInsert_append_cons [x] [] hs (isRowAbove_nil row) (by simpa using hx)
  | cons lower rows ih =>
    obtain ⟨-, hs, habove, hrows⟩ := isTableauRows_cons.mp h
    simpa [ih hrows] using foldl_rowInsert_append_cons [] rows hs habove (by simp)

/-! ### Reverse insertion -/

/-- **Reverse row insertion** from the end of row `k`: remove the last entry of row `k`
(deleting the row if it becomes empty), insert it into row `k - 1` by
`TauCeti.reverseRowBump`, insert the letter returned into row `k - 2`, and so on up to the first
row. The second component is the letter returned by the first row, or `none` if some step
fails, which does not happen at a corner of a tableau. -/
def reverseRowInsert : ℕ → List (List α) → List (List α) × Option α
  | _, [] => ([], none)
  | 0, row :: rows => (if row.dropLast = [] then rows else row.dropLast :: rows, row.getLast?)
  | k + 1, row :: rows =>
    (reverseRowInsert k rows).2.elim (row :: (reverseRowInsert k rows).1, none) fun y =>
      ((reverseRowBump y row).1 :: (reverseRowInsert k rows).1, (reverseRowBump y row).2)

/-- Reverse insertion into the empty tableau fails. -/
@[simp]
theorem reverseRowInsert_nil (k : ℕ) : reverseRowInsert k ([] : List (List α)) = ([], none) := by
  cases k <;> rfl

/-- Reverse insertion from the end of the first row removes its last entry and returns it. -/
theorem reverseRowInsert_zero_cons (row : List α) (rows : List (List α)) :
    reverseRowInsert 0 (row :: rows) =
      (if row.dropLast = [] then rows else row.dropLast :: rows, row.getLast?) := (rfl)

/-- A letter returned by reverse insertion into the rows below the first is reverse bumped into
the first row. -/
theorem reverseRowInsert_succ_cons_of_eq_some {k : ℕ} {y : α} (row : List α)
    {rows : List (List α)} (h : (reverseRowInsert k rows).2 = some y) :
    reverseRowInsert (k + 1) (row :: rows) =
      ((reverseRowBump y row).1 :: (reverseRowInsert k rows).1, (reverseRowBump y row).2) := by
  simp [reverseRowInsert, h]

/-- If reverse insertion into the rows below the first fails, it fails. -/
theorem reverseRowInsert_succ_cons_of_eq_none {k : ℕ} (row : List α) {rows : List (List α)}
    (h : (reverseRowInsert k rows).2 = none) :
    reverseRowInsert (k + 1) (row :: rows) = (row :: (reverseRowInsert k rows).1, none) := by
  simp [reverseRowInsert, h]

/-- **Reverse insertion undoes insertion**: reverse inserting from the new cell of `T ← x`
recovers `T` and returns `x`. Only the rows of `T` being nonempty and weakly increasing is used. -/
theorem reverseRowInsert_rowInsert (x : α) {rows : List (List α)} (hne : [] ∉ rows)
    (hs : ∀ row ∈ rows, row.SortedLE) :
    reverseRowInsert (rowInsertIndex x rows) (rowInsert x rows) = (rows, some x) := by
  induction rows generalizing x with
  | nil => simp [reverseRowInsert_zero_cons]
  | cons row rows ih =>
    have hrow : row ≠ [] := fun h => hne (h ▸ mem_cons_self)
    cases hb : (rowBump x row).2 with
    | none =>
      rw [rowInsert_cons_of_eq_none rows hb, rowInsertIndex_cons_of_eq_none rows hb,
        rowBump_of_forall_le x row ((rowBump_snd_eq_none_iff x row).mp hb),
        reverseRowInsert_zero_cons]
      simp [hrow]
    | some y =>
      have ih' := ih y (fun h => hne (mem_cons_of_mem _ h))
        (fun r hr => hs r (mem_cons_of_mem _ hr))
      rw [rowInsert_cons_of_eq_some rows hb, rowInsertIndex_cons_of_eq_some rows hb,
        reverseRowInsert_succ_cons_of_eq_some _ (by rw [ih']), ih',
        reverseRowBump_rowBump_of_sortedLE x y (hs row mem_cons_self) hb]

/-- The column relation between an old row `L` and the row `L'` replacing it after reverse
insertion, when the letter `L[c]` was ejected from column `c`: `L'` is no longer, its entries
are no smaller, and from column `c` on they exceed the ejected letter. -/
private structure ReverseStep (L L' : List α) (c : ℕ) (hc : c < L.length) : Prop where
  length_le : L'.length ≤ L.length
  getElem_le : ∀ (j : ℕ) (h₁ : j < L.length) (h₂ : j < L'.length), L[j] ≤ L'[j]
  getElem_lt : ∀ (j : ℕ) (h₂ : j < L'.length), c ≤ j → L[c] < L'[j]

/-- The column step of reverse insertion: if `U` sits on top of `L` and the letter `L[c]`
ejected from `L` reverse bumps `x` out of `U`, then the new upper row sits on top of the new
lower row, and the relation `ReverseStep` passes from `(L, L')` to the upper rows. -/
private theorem reverseStep_reverseRowBump {U L L' : List α} {c : ℕ} {hc : c < L.length}
    (hUL : U.IsRowAbove L) (hstep : ReverseStep L L' c hc) :
    ∃ d, ∃ hd : d < U.length, (reverseRowBump L[c] U).2 = some U[d] ∧
      (reverseRowBump L[c] U).1.IsRowAbove L' ∧ ReverseStep U (reverseRowBump L[c] U).1 d hd := by
  -- column `c` of `U` holds an entry smaller than the incoming letter, so the bump succeeds
  have hcU : c < U.length := hc.trans_le hUL.length_le
  have hsome : (reverseRowBump L[c] U).2 ≠ none := by
    rw [ne_eq, reverseRowBump_snd_eq_none_iff]
    exact fun hall => absurd (hall _ (getElem_mem hcU)) (not_le.mpr (hUL.getElem_lt c hcU hc))
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hsome
  obtain ⟨d, hd, hU', hUd, hpost, hxy⟩ :=
    exists_set_of_reverseRowBump_snd_eq_some hx
  -- the replaced position is weakly right of column `c`
  have hcd : c ≤ d := by
    by_contra hcon
    exact absurd (hpost c hcU (by omega)) (not_le.mpr (hUL.getElem_lt c hcU hc))
  refine ⟨d, hd, by rw [hx, hUd], ?_, ?_⟩
  · rw [hU']
    refine ⟨by simpa using hstep.length_le.trans hUL.length_le, fun j hu hl => ?_⟩
    simp only [List.length_set] at hu
    rw [getElem_set]
    split_ifs with hdj
    · subst hdj
      exact hstep.getElem_lt d hl hcd
    · have hjL := hl.trans_le hstep.length_le
      exact (hUL.getElem_lt j hu hjL).trans_le (hstep.getElem_le j hjL hl)
  · rw [hU']
    refine ⟨by simp, fun j h₁ h₂ => ?_, fun j h₂ hdj => ?_⟩
    · rw [getElem_set]
      split_ifs with hdj
      · subst hdj
        exact hUd ▸ hxy.le
      · exact le_rfl
    · simp only [List.length_set] at h₂
      rw [getElem_set]
      split_ifs with hdj'
      · exact hUd ▸ hxy
      · exact hUd ▸ hxy.trans_le (hpost j h₂ (by omega))

/-- The invariant of reverse insertion from a corner: the letter returned was ejected from
some column `c` of the first row, the result is a tableau, and its first row satisfies
`ReverseStep`. Reinserting the returned letter recovers the tableau and the chosen corner. -/
private theorem exists_reverseRowInsert_of_isTableauRows {k : ℕ} {rows : List (List α)}
    (h : rows.IsTableauRows)
    (hk : (rows.getD (k + 1) []).length < (rows.getD k []).length) :
    ∃ c, ∃ hc : c < (rows.headD []).length,
      (reverseRowInsert k rows).2 = some (rows.headD [])[c] ∧
        (reverseRowInsert k rows).1.IsTableauRows ∧
        ReverseStep (rows.headD []) ((reverseRowInsert k rows).1.headD []) c hc ∧
        rowInsert (rows.headD [])[c] (reverseRowInsert k rows).1 = rows ∧
        rowInsertIndex (rows.headD [])[c] (reverseRowInsert k rows).1 = k := by
  induction rows generalizing k with
  | nil => simp at hk
  | cons row rows ih =>
    obtain ⟨hne, hs, habove, hrows⟩ := isTableauRows_cons.mp h
    simp only [headD_cons]
    cases k with
    | zero =>
      -- remove the last entry of the first row
      have hlen : 0 < row.length := length_pos_iff.mpr hne
      have hlast : row.dropLast ++ [row[row.length - 1]] = row := by
        simpa only [getLast_eq_getElem] using dropLast_concat_getLast hne
      have hle : ∀ z ∈ row.dropLast, z ≤ row[row.length - 1] := by
        have hs' := hs
        rw [← hlast, sortedLE_append] at hs'
        exact fun z hz => hs'.2.2 z hz _ mem_cons_self
      refine ⟨row.length - 1, by omega, by simp [reverseRowInsert_zero_cons, getLast?_eq_getElem?],
        by rw [reverseRowInsert_zero_cons, ← dropLastOfRow_zero_cons]; exact h.dropLastOfRow hk, ?_⟩
      by_cases hd : row.dropLast = []
      · -- a one-cell first row at a corner is the whole tableau
        obtain rfl := h.eq_nil_of_dropLast_eq_nil (by simpa using hk) hd
        refine ⟨?_, ?_, ?_⟩
        · simp only [reverseRowInsert_zero_cons, ite_eq_left hd, headD_nil]
          exact ⟨by simp, fun _ _ h₂ => absurd h₂ (by simp), fun _ h₂ _ => absurd h₂ (by simp)⟩
        · simpa [reverseRowInsert_zero_cons, hd] using congrArg (fun r => [r]) hlast
        · simp [reverseRowInsert_zero_cons, hd]
      · simp only [reverseRowInsert_zero_cons, ite_eq_right hd]
        refine ⟨⟨by simp, fun j h₁ h₂ => ?_, fun j h₂ hj => ?_⟩, ?_, ?_⟩
        · simp [getElem_dropLast]
        · simp at h₂; omega
        · rw [rowInsert_cons_of_eq_none rows ((rowBump_snd_eq_none_iff _ _).mpr hle),
            rowBump_of_forall_le _ _ hle, hlast]
        · exact rowInsertIndex_cons_of_eq_none rows ((rowBump_snd_eq_none_iff _ _).mpr hle)
    | succ k =>
      obtain ⟨c, hc, hret, htab, hstep, hins, hidx⟩ := ih hrows (by simpa using hk)
      obtain ⟨d, hd, hx, hU, hstep'⟩ := reverseStep_reverseRowBump habove hstep
      -- Recover the first row by the local inverse, and the remaining rows by induction.
      have hb := rowBump_reverseRowBump_of_sortedLE _ _ hs hx
      rw [reverseRowInsert_succ_cons_of_eq_some row hret]
      refine ⟨d, hd, hx, isTableauRows_cons.mpr ⟨?_, ?_, hU, htab⟩, hstep', ?_, ?_⟩
      · intro h0
        have := length_reverseRowBump (rows.headD [])[c] row
        rw [h0, hx] at this
        simp only [length_nil, Option.toList_some, length_singleton, Nat.zero_add] at this
        exact hne (length_eq_zero_iff.mp (by omega))
      · exact sortedLE_reverseRowBump _ hs
      · rw [rowInsert_cons_of_eq_some _ (by rw [hb]), hb, hins]
      · rw [rowInsertIndex_cons_of_eq_some _ (by rw [hb]), hidx]

/-- **Reverse insertion preserves tableaux at corners**: reverse inserting from the end of a
row `k` of a tableau whose next row is strictly shorter yields a tableau. -/
theorem _root_.List.IsTableauRows.reverseRowInsert {k : ℕ} {rows : List (List α)}
    (h : rows.IsTableauRows)
    (hk : (rows.getD (k + 1) []).length < (rows.getD k []).length) :
    (reverseRowInsert k rows).1.IsTableauRows := by
  obtain ⟨-, -, -, htab, -⟩ := exists_reverseRowInsert_of_isTableauRows h hk
  exact htab

/-- **Insertion undoes reverse insertion at a corner.** If row `k + 1` of a tableau `T` is
strictly shorter than row `k`, then reverse insertion from the end of row `k` returns a letter
`x` and a tableau `T'` such that `T' ← x` is `T`, with its new cell in row `k`. -/
theorem rowInsert_reverseRowInsert {k : ℕ} {rows : List (List α)} (h : rows.IsTableauRows)
    (hk : (rows.getD (k + 1) []).length < (rows.getD k []).length) :
    ∃ x, (reverseRowInsert k rows).2 = some x ∧
      rowInsert x (reverseRowInsert k rows).1 = rows ∧
        rowInsertIndex x (reverseRowInsert k rows).1 = k := by
  obtain ⟨c, hc, hret, -, -, hins, hidx⟩ := exists_reverseRowInsert_of_isTableauRows h hk
  exact ⟨_, hret, hins, hidx⟩

/-- A nonempty tableau has a largest entry `a`, and a highest row `k` ending in `a`. -/
theorem _root_.List.IsTableauRows.exists_forall_le_getLast?_getD_eq_some {Q : List (List α)}
    (hQ : Q.IsTableauRows) (hQnil : Q ≠ []) :
    ∃ a k, (∀ x ∈ Q.flatten, x ≤ a) ∧ (Q.getD k []).getLast? = some a ∧
      ∀ i < k, (Q.getD i []).getLast? ≠ some a := by
  have hflat : Q.flatten ≠ [] := by
    obtain ⟨row, rows, rfl⟩ := exists_cons_of_ne_nil hQnil
    simp [(isTableauRows_cons.mp hQ).1]
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (mt (List.argmax_eq_none (f := id)).mp hflat)
  have hmax (x) (hx : x ∈ Q.flatten) : x ≤ a := List.le_of_mem_argmax (f := id) hx ha
  classical
  have hex := hQ.exists_getLast?_getD_eq_some (List.argmax_mem ha) hmax
  exact ⟨a, Nat.find hex, hmax, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩

/-- Reverse insertion from a corner of `P`, and removal of the last letter of the same row of a
list of rows `Q` of the same shape, give two lists of rows of the same shape. -/
theorem length_getD_reverseRowInsert_fst {α β : Type*} [LinearOrder β]
    {P : List (List β)} {Q : List (List α)} (hP : P.IsTableauRows)
    (hshape : ∀ i, (P.getD i []).length = (Q.getD i []).length) {k : ℕ}
    (hk : (Q.getD (k + 1) []).length < (Q.getD k []).length) (i : ℕ) :
    ((reverseRowInsert k P).1.getD i []).length = ((dropLastOfRow k Q).getD i []).length := by
  obtain ⟨b, -, hins, hidx⟩ := rowInsert_reverseRowInsert hP (by rwa [hshape, hshape])
  have h1 := length_getD_rowInsert b (reverseRowInsert k P).1 i
  rw [hins, hidx, hshape] at h1
  -- A single-cell row `k` forces all later rows to be empty, because `P` has the same shape.
  have hz : (Q.getD k []).length = 1 → ∀ j, k < j → (Q.getD j []).length = 0 := fun h j hj ↦ by
    rw [← hshape]
    exact hP.length_getD_eq_zero_of_le (k := k + 1) (by rw [hshape]; omega) hj
  rw [getD_dropLastOfRow (Nat.zero_lt_of_lt hk) hz i]
  split_ifs at h1 ⊢ with hik
  · subst hik
    rw [length_dropLast]
    omega
  · omega

/-! ### Insertion as a bijection -/

/-- **Row insertion is a bijection** between pairs of a tableau and a letter, and pairs of a
tableau and a row `k` ending in a corner, that is, whose next row is strictly shorter. It sends
`(T, x)` to `T ← x` with the row of its new cell; the inverse is reverse row insertion. -/
def rowInsertEquiv :
    {rows : List (List α) // rows.IsTableauRows} × α ≃
      {p : List (List α) × ℕ //
        p.1.IsTableauRows ∧ (p.1.getD (p.2 + 1) []).length < (p.1.getD p.2 []).length} where
  toFun p := ⟨(rowInsert p.2 p.1.val, rowInsertIndex p.2 p.1.val), p.1.property.rowInsert p.2,
    length_getD_succ_rowInsertIndex_lt p.1.property.sortedGE_map_length p.2⟩
  invFun p := (⟨(reverseRowInsert p.val.2 p.val.1).1, p.property.1.reverseRowInsert p.property.2⟩,
    (reverseRowInsert p.val.2 p.val.1).2.get
      (Option.isSome_iff_exists.mpr ((rowInsert_reverseRowInsert p.property.1 p.property.2).imp fun
          _ h => h.1)))
  left_inv p := by
    have h := reverseRowInsert_rowInsert p.2 p.1.property.nil_notMem p.1.property.sortedLE
    refine Prod.ext (Subtype.ext ?_) ?_
    · simp [h]
    · simp [h]
  right_inv p := by
    obtain ⟨x, hx, hins, hidx⟩ := rowInsert_reverseRowInsert p.property.1 p.property.2
    refine Subtype.ext (Prod.ext ?_ ?_)
    · simpa [hx] using hins
    · simpa [hx] using hidx

/-- `rowInsertEquiv` sends `(T, x)` to `T ← x` with the row of its new cell. -/
@[simp]
theorem rowInsertEquiv_apply_coe (rows : {rows : List (List α) // rows.IsTableauRows}) (x : α) :
    (rowInsertEquiv (rows, x) : List (List α) × ℕ) =
      (rowInsert x rows.val, rowInsertIndex x rows.val) := (rfl)

/-- The tableau of `rowInsertEquiv.symm p` is the result of reverse row insertion. -/
@[simp]
theorem rowInsertEquiv_symm_apply_fst_coe
    (p : {p : List (List α) × ℕ //
      p.1.IsTableauRows ∧ (p.1.getD (p.2 + 1) []).length < (p.1.getD p.2 []).length}) :
    ((rowInsertEquiv.symm p).1 : List (List α)) = (reverseRowInsert p.val.2 p.val.1).1 := (rfl)

/-- The letter of `rowInsertEquiv.symm p` is the letter returned by reverse row insertion. -/
theorem some_rowInsertEquiv_symm_apply_snd
    (p : {p : List (List α) × ℕ //
      p.1.IsTableauRows ∧ (p.1.getD (p.2 + 1) []).length < (p.1.getD p.2 []).length}) :
    some (rowInsertEquiv.symm p).2 = (reverseRowInsert p.val.2 p.val.1).2 := by
  simp [rowInsertEquiv]

end TauCeti
