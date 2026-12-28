/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Sort

/-!
# Row bumping and its inverse

Row insertion replaces the first entry strictly greater than the inserted letter and bumps
that entry to the next row. If there is no such entry, it appends the letter and stops.
The strict comparison is essential: repeated letters remain in the row, as required for
semistandard tableaux with weakly increasing rows and strictly increasing columns.

`TauCeti.rowBump` performs this local step on a list over any linearly ordered alphabet.
Its split characterization specifies both the changed row and the bumped letter. It preserves
weak row order and the combined content of the row and the travelling letter. In a weakly
increasing row the letter enters at the position given by the number of entries at most it
(`TauCeti.rowBump_of_sortedLE`).

The step common to this rule and to dual row insertion, which bumps the first entry at least the
inserted letter, is `TauCeti.bumpFirst`: it replaces the first entry with a given property.

Reverse insertion replaces the rightmost entry strictly smaller than the incoming letter.
This is the same operation on the reversed row over the order-dual alphabet.
`TauCeti.reverseRowBump` exposes this step in the original row orientation.
The recovery theorems prove both inverse directions for bumps in weakly increasing rows,
including when a row has repeated entries. These local inverse steps are iterated along the
bumping route in the Robinson--Schensted--Knuth correspondence.

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), for row insertion and
  reverse row insertion.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. One bumping step for both insertion rules,
  as in `TauCeti.bumpFirst`, is its `EnumerativeCombinatorics.rowBumpBy` in
  `EnumerativeCombinatorics/Definitions.lean`, which takes the comparison as a parameter.
-/

public section

namespace TauCeti

variable {α β : Type*}

/-! ### Replacing the first entry with a given property -/

/-- Insert a letter `x` into a row, replacing and returning its first entry satisfying `p`. If
there is none, append `x` and return `none`. Row bumping is the case `p = (x < ·)`, and bumping the
first entry at least `x`, as in dual row insertion, is the case `p = (x ≤ ·)`. -/
def bumpFirst (p : α → Prop) [DecidablePred p] (x : α) : List α → List α × Option α
  | [] => ([x], none)
  | y :: row => if p y then (x :: row, some y) else
      let result := bumpFirst p x row
      (y :: result.1, result.2)

section BumpFirst

variable (p : α → Prop) [DecidablePred p] (x : α)

@[simp]
theorem bumpFirst_nil : bumpFirst p x [] = ([x], none) := (rfl)

/-- Bumping stops at the first entry satisfying `p`. -/
theorem bumpFirst_cons (y : α) (row : List α) :
    bumpFirst p x (y :: row) = if p y then (x :: row, some y) else
      (y :: (bumpFirst p x row).1, (bumpFirst p x row).2) := (rfl)

variable {p}

/-- An entry satisfying `p` is replaced and returned. -/
@[simp]
theorem bumpFirst_cons_of_pos {y : α} (row : List α) (h : p y) :
    bumpFirst p x (y :: row) = (x :: row, some y) := by
  simp [bumpFirst_cons, h]

/-- An entry not satisfying `p` is passed without changing it. -/
@[simp]
theorem bumpFirst_cons_of_neg {y : α} (row : List α) (h : ¬ p y) :
    bumpFirst p x (y :: row) = (y :: (bumpFirst p x row).1, (bumpFirst p x row).2) := by
  simp [bumpFirst_cons, h]

/-- A prefix without an entry satisfying `p` is unchanged. -/
theorem bumpFirst_append (before row : List α) (h : ∀ z ∈ before, ¬ p z) :
    bumpFirst p x (before ++ row) =
      (before ++ (bumpFirst p x row).1, (bumpFirst p x row).2) := by
  induction before with
  | nil => simp
  | cons z before ih => simp_all

variable (p) in
/-- The letter returned is the first entry satisfying `p`. -/
theorem bumpFirst_snd (row : List α) : (bumpFirst p x row).2 = row.find? (p ·) := by
  induction row with
  | nil => simp
  | cons y row ih => by_cases h : p y <;> simp [h, ih]

variable {x} in
/-- The letter returned was an entry of the original row. -/
theorem mem_of_bumpFirst_snd_eq_some {y : α} {row : List α}
    (h : (bumpFirst p x row).2 = some y) : y ∈ row :=
  List.mem_of_find?_eq_some ((bumpFirst_snd p x row).symm.trans h)

variable {x} in
/-- The letter returned satisfies `p`. -/
theorem of_bumpFirst_snd_eq_some {y : α} {row : List α}
    (h : (bumpFirst p x row).2 = some y) : p y := by
  simpa using List.find?_some ((bumpFirst_snd p x row).symm.trans h)

variable (p) in
/-- Nothing is returned precisely when no entry satisfies `p`. -/
@[simp]
theorem bumpFirst_snd_eq_none_iff (row : List α) :
    (bumpFirst p x row).2 = none ↔ ∀ z ∈ row, ¬ p z := by
  simp [bumpFirst_snd]

/-- If no entry satisfies `p`, the letter is appended. -/
theorem bumpFirst_of_forall_not (row : List α) (h : ∀ z ∈ row, ¬ p z) :
    bumpFirst p x row = (row ++ [x], none) := by
  simpa using bumpFirst_append x row [] h

/-- The full characterization of a replacement: a prefix without an entry satisfying `p` is
followed by an entry `y` satisfying `p`, and only that entry is replaced. -/
theorem bumpFirst_eq_some_iff (y : α) (row result : List α) :
    bumpFirst p x row = (result, some y) ↔
      ∃ before after, row = before ++ y :: after ∧ result = before ++ x :: after ∧
        (∀ z ∈ before, ¬ p z) ∧ p y := by
  constructor
  · intro h
    have hfind : row.find? (p ·) = some y := by rw [← bumpFirst_snd p x, h]
    obtain ⟨hy, before, after, rfl, hbefore⟩ := List.find?_eq_some_iff_append.mp hfind
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hy hbefore
    rw [bumpFirst_append x before _ hbefore, bumpFirst_cons_of_pos x after hy] at h
    exact ⟨before, after, rfl, (congrArg Prod.fst h).symm, hbefore, hy⟩
  · rintro ⟨before, after, rfl, rfl, hbefore, hy⟩
    rw [bumpFirst_append x before _ hbefore, bumpFirst_cons_of_pos x after hy]

variable {x} in
/-- Replacing the first entry with a given property commutes with a relabelling `f` under which
the entries of the row satisfying `p` are those whose image satisfies `q`. -/
theorem bumpFirst_map {q : β → Prop} [DecidablePred q] {f : α → β} {row : List α}
    (h : ∀ z ∈ row, p z ↔ q (f z)) :
    bumpFirst q (f x) (row.map f) =
      ((bumpFirst p x row).1.map f, (bumpFirst p x row).2.map f) := by
  induction row with
  | nil => simp
  | cons y row ih =>
    obtain ⟨hy, hrow⟩ := List.forall_mem_cons.mp h
    by_cases hp : p y
    · simp [hp, hy.mp hp]
    · simp [hp, mt hy.mpr hp, ih hrow]

variable (p) in
/-- The changed row together with the letter returned has the content of the original row together
with the inserted letter. -/
theorem bumpFirst_perm (row : List α) :
    ((bumpFirst p x row).1 ++ (bumpFirst p x row).2.toList).Perm (x :: row) := by
  induction row with
  | nil => simp
  | cons y row ih =>
    by_cases h : p y
    · simp [h]
    · simpa [h] using (ih.cons y).trans (List.Perm.swap x y row)

variable (p) in
/-- The changed row is not empty. -/
@[simp]
theorem bumpFirst_fst_ne_nil (row : List α) : (bumpFirst p x row).1 ≠ [] := by
  cases row with
  | nil => simp
  | cons y row => by_cases h : p y <;> simp [h]

variable (p) in
/-- A replacement preserves row length; appending increases it by one. -/
theorem length_bumpFirst (row : List α) :
    (bumpFirst p x row).1.length + (bumpFirst p x row).2.toList.length = row.length + 1 := by
  simpa using (bumpFirst_perm p x row).length_eq

/-- Replacing the first entry satisfying `p` preserves a row in which every entry is `r`-related to
all later ones, when `r z x` for every entry `z` not satisfying `p`, and `x` is `r`-related to every
entry to which an entry satisfying `p` is. -/
theorem pairwise_bumpFirst {r : α → α → Prop} {row : List α} (hrow : row.Pairwise r)
    (hneg : ∀ z ∈ row, ¬ p z → r z x) (hpos : ∀ y ∈ row, ∀ z ∈ row, p y → r y z → r x z) :
    (bumpFirst p x row).1.Pairwise r := by
  induction row with
  | nil => simp
  | cons y row ih =>
    obtain ⟨hy, hrow⟩ := List.pairwise_cons.mp hrow
    by_cases h : p y
    · simpa [h] using ⟨fun z hz =>
        hpos y List.mem_cons_self z (List.mem_cons_of_mem _ hz) h (hy z hz), hrow⟩
    · rw [bumpFirst_cons_of_neg x row h, List.pairwise_cons]
      refine ⟨fun z hz => ?_, ih hrow (fun z hz => hneg z (List.mem_cons_of_mem _ hz))
        fun a ha z hz => hpos a (List.mem_cons_of_mem _ ha) z (List.mem_cons_of_mem _ hz)⟩
      rcases List.mem_cons.mp ((bumpFirst_perm p x row).subset (List.mem_append_left _ hz)) with
        rfl | hz
      · exact hneg y List.mem_cons_self h
      · exact hy z hz

end BumpFirst

/-! ### Row bumping -/

variable [LinearOrder α]

/-- Insert a letter into a row, bumping its first strictly larger entry. If no entry is larger,
append the letter. The second component is the letter to insert into the next row, if any. -/
def rowBump (x : α) (row : List α) : List α × Option α := bumpFirst (x < ·) x row

/-- Row bumping replaces the first strictly larger entry. -/
theorem rowBump_def (x : α) (row : List α) : rowBump x row = bumpFirst (x < ·) x row := (rfl)

@[simp]
theorem rowBump_nil (x : α) : rowBump x [] = ([x], none) := (rfl)

/-- Row bumping stops at the first strictly larger entry. -/
theorem rowBump_cons (x y : α) (row : List α) :
    rowBump x (y :: row) = if x < y then (x :: row, some y) else
      (y :: (rowBump x row).1, (rowBump x row).2) := (rfl)

/-- An entry at most the inserted letter is passed without changing it. -/
@[simp]
theorem rowBump_cons_of_le {x y : α} (row : List α) (h : y ≤ x) :
    rowBump x (y :: row) = (y :: (rowBump x row).1, (rowBump x row).2) :=
  bumpFirst_cons_of_neg x row h.not_gt

/-- A strictly larger entry is replaced and bumped. -/
@[simp]
theorem rowBump_cons_of_lt {x y : α} (row : List α) (h : x < y) :
    rowBump x (y :: row) = (x :: row, some y) :=
  bumpFirst_cons_of_pos x row h

/-- A prefix whose letters are at most the inserted letter is unchanged. -/
theorem rowBump_append (x : α) (before row : List α)
    (h : ∀ z ∈ before, z ≤ x) :
    rowBump x (before ++ row) =
      (before ++ (rowBump x row).1, (rowBump x row).2) :=
  bumpFirst_append x before row fun z hz => (h z hz).not_gt

/-- If the letter `x` bumps an entry of `row`, letters after the end of `row` are untouched. -/
theorem rowBump_append_of_snd_eq_some {x y : α} {row : List α} (h : (rowBump x row).2 = some y)
    (t : List α) : rowBump x (row ++ t) = ((rowBump x row).1 ++ t, some y) := by
  induction row with
  | nil => simp at h
  | cons z row ih =>
    rcases lt_or_ge x z with hxz | hxz <;> simp_all

/-- Appending occurs precisely when all existing letters are at most the inserted letter. -/
@[simp]
theorem rowBump_snd_eq_none_iff (x : α) (row : List α) :
    (rowBump x row).2 = none ↔ ∀ z ∈ row, z ≤ x := by
  simp [rowBump_def]

/-- If nothing is bumped, the output row is the original row with the inserted letter appended. -/
theorem rowBump_of_forall_le (x : α) (row : List α) (h : ∀ z ∈ row, z ≤ x) :
    rowBump x row = (row ++ [x], none) :=
  bumpFirst_of_forall_not x row fun z hz => (h z hz).not_gt

/-- The full characterization of a bump: a prefix at most `x` is followed by the first entry
`y > x`, and only that entry is replaced. No ordering hypothesis on the row is needed. -/
theorem rowBump_eq_some_iff (x y : α) (row result : List α) :
    rowBump x row = (result, some y) ↔
      ∃ before after, row = before ++ y :: after ∧ result = before ++ x :: after ∧
        (∀ z ∈ before, z ≤ x) ∧ x < y := by
  simp only [rowBump_def, bumpFirst_eq_some_iff, not_lt]

/-- The bumped letter was an entry of the original row. -/
theorem mem_of_rowBump_snd_eq_some {x y : α} {row : List α}
    (h : (rowBump x row).2 = some y) : y ∈ row :=
  mem_of_bumpFirst_snd_eq_some h

/-- A bumped letter is strictly greater than the inserted letter. -/
theorem lt_of_rowBump_snd_eq_some {x y : α} {row : List α}
    (h : (rowBump x row).2 = some y) : x < y :=
  of_bumpFirst_snd_eq_some h

/-- **Bumping commutes with relabelling** by a map `f` such that, for every entry `z` of the row,
the inserted letter satisfies `x < z` exactly when `f x < f z`. -/
theorem rowBump_map [LinearOrder β] {f : α → β} {x : α} {row : List α}
    (h : ∀ z ∈ row, x < z ↔ f x < f z) :
    rowBump (f x) (row.map f) = ((rowBump x row).1.map f, (rowBump x row).2.map f) :=
  bumpFirst_map h

/-- Index form of a bump: it replaces the entry at some position `j` by `x`, where every earlier
entry is at most `x` and the replaced entry is strictly greater. -/
theorem exists_set_of_rowBump_snd_eq_some {x y : α} {row : List α}
    (h : (rowBump x row).2 = some y) :
    ∃ j, ∃ hj : j < row.length, (rowBump x row).1 = row.set j x ∧ row[j] = y ∧
      (∀ (i : ℕ) (hi : i < j), row[i] ≤ x) ∧ x < y := by
  obtain ⟨before, after, hrow, hres, hle, hxy⟩ :=
    (rowBump_eq_some_iff x y row (rowBump x row).1).mp (Prod.ext rfl h)
  rw [hres]
  subst hrow
  refine ⟨before.length, by simp, by simp, by simp, fun i hi => ?_, hxy⟩
  rw [List.getElem_append_left hi]
  exact hle _ (List.getElem_mem _)

/-- The column of a bump: in a weakly increasing row with exactly `c` entries at most `x`, the
letter `x` enters at position `c`. It replaces and bumps the entry at that position, or is appended
when the row has only `c` entries. -/
theorem rowBump_of_sortedLE (x : α) {row : List α} (hrow : row.SortedLE) :
    rowBump x row =
      (row.take (row.countP (· ≤ x)) ++ x :: row.drop (row.countP (· ≤ x) + 1),
        row[row.countP (· ≤ x)]?) := by
  induction row with
  | nil => simp
  | cons y row ih =>
    obtain ⟨hhead, htail⟩ := List.sortedLE_cons.mp hrow
    rcases lt_or_ge x y with hxy | hxy
    · have hcount : row.countP (· ≤ x) = 0 :=
        List.countP_eq_zero.mpr fun z hz => by simpa using hxy.trans_le (hhead z hz)
      simp [rowBump_cons_of_lt row hxy, hcount, hxy]
    · simp [rowBump_cons_of_le row hxy, ih htail, hxy]

/-- Row insertion conserves the letters: the changed row together with the bumped letter
has the content of the original row together with the inserted letter. -/
theorem rowBump_perm (x : α) (row : List α) :
    ((rowBump x row).1 ++ (rowBump x row).2.toList).Perm (x :: row) :=
  bumpFirst_perm (x < ·) x row

/-- A bump preserves row length; appending increases it by one. -/
theorem length_rowBump (x : α) (row : List α) :
    (rowBump x row).1.length + (rowBump x row).2.toList.length = row.length + 1 :=
  length_bumpFirst (x < ·) x row

/-- Inserting into a weakly increasing row preserves weak increase. -/
theorem sortedLE_rowBump (x : α) {row : List α} (hrow : row.SortedLE) :
    (rowBump x row).1.SortedLE :=
  (pairwise_bumpFirst x hrow.pairwise (fun _ _ => le_of_not_gt)
    fun _ _ _ _ h => h.le.trans).sortedLE

/-- Inserting a new letter into a row without repetitions introduces no repetition. -/
theorem nodup_rowBump (x : α) {row : List α} (hrow : row.Nodup) (hx : x ∉ row) :
    (rowBump x row).1.Nodup :=
  ((rowBump_perm x row).nodup_iff.mpr (hrow.cons hx)).of_append_left

/-- Inserting a new letter into a strictly increasing row preserves strict increase. -/
theorem sortedLT_rowBump (x : α) {row : List α} (hrow : row.SortedLT) (hx : x ∉ row) :
    (rowBump x row).1.SortedLT :=
  (sortedLE_rowBump x hrow.sortedLE).sortedLT_of_nodup (nodup_rowBump x hrow.nodup hx)

/-- If a letter is appended to a row, then so is a letter at least as large inserted after it. -/
theorem rowBump_snd_eq_none_of_le {x x' : α} {row : List α} (hxx' : x ≤ x')
    (h : (rowBump x row).2 = none) : (rowBump x' (rowBump x row).1).2 = none := by
  rw [rowBump_snd_eq_none_iff] at h
  rw [rowBump_of_forall_le x row h, rowBump_snd_eq_none_iff]
  simpa [or_imp, forall_and, hxx'] using fun z hz => (h z hz).trans hxx'

/-- The letters bumped by two successively inserted weakly increasing letters are weakly
increasing. This is the one-row comparison used to propagate the order of bumping routes. -/
theorem rowBump_bumped_le_of_le {x x' y y' : α} {row : List α} (hrow : row.SortedLE)
    (hxx' : x ≤ x') (hfirst : (rowBump x row).2 = some y)
    (hsecond : (rowBump x' (rowBump x row).1).2 = some y') : y ≤ y' := by
  obtain ⟨before, after, rfl, hout, hle, _⟩ :=
    (rowBump_eq_some_iff x y _ (rowBump x _).1).mp (Prod.ext rfl hfirst)
  rw [List.sortedLE_append, List.sortedLE_cons] at hrow
  rw [hout, ← List.singleton_append, ← List.append_assoc,
    rowBump_append x' _ _ (List.forall_mem_append.mpr
      ⟨fun z hz => (hle z hz).trans hxx', by simpa⟩)] at hsecond
  exact hrow.2.1.1 y' (mem_of_rowBump_snd_eq_some hsecond)

/-- Inserting a strictly smaller letter after `x` always bumps a letter at most `x`.
No ordering hypothesis on the original row is needed. -/
theorem exists_rowBump_snd_eq_some_le_of_lt {x x' : α} (hxx' : x' < x)
    (row : List α) :
    ∃ y, (rowBump x' (rowBump x row).1).2 = some y ∧ y ≤ x := by
  induction row with
  | nil => exact ⟨x, by simp [rowBump_cons_of_lt [] hxx'], le_rfl⟩
  | cons z row ih =>
    by_cases hxz : x < z
    · exact ⟨x, by simp [rowBump_cons_of_lt row hxz,
        rowBump_cons_of_lt row hxx'], le_rfl⟩
    · rw [rowBump_cons_of_le row (not_lt.mp hxz)]
      by_cases hx'z : x' < z
      · exact ⟨z, by simp [rowBump_cons_of_lt _ hx'z], not_lt.mp hxz⟩
      · simpa only [rowBump_cons_of_le _ (not_lt.mp hx'z)] using ih

/-- Reverse insert a letter by replacing and returning the rightmost strictly smaller entry.
If no entry is smaller, prepend the letter and return `none`. The row is returned in its
original orientation. -/
def reverseRowBump (y : α) (row : List α) : List α × Option α :=
  let result := rowBump (α := OrderDual α) (OrderDual.toDual y) (row.reverse.map OrderDual.toDual)
  (result.1.map OrderDual.ofDual |>.reverse, result.2.map OrderDual.ofDual)

@[simp]
theorem reverseRowBump_nil (y : α) : reverseRowBump y [] = ([y], none) := by
  simp [reverseRowBump]

/-- A suffix whose letters are at least the incoming letter is unchanged. -/
theorem reverseRowBump_append (y : α) (row after : List α)
    (h : ∀ z ∈ after, y ≤ z) :
    reverseRowBump y (row ++ after) =
      ((reverseRowBump y row).1 ++ after, (reverseRowBump y row).2) := by
  have hd : ∀ z ∈ after.reverse.map OrderDual.toDual, z ≤ OrderDual.toDual y := by
    simpa using h
  dsimp only [reverseRowBump]
  simp only [List.reverse_append, List.map_append]
  rw [rowBump_append _ _ _ hd]
  simp [List.map_reverse, List.reverse_append]

/-- A final entry at least the incoming letter is passed without changing it. -/
@[simp]
theorem reverseRowBump_append_singleton_of_le {x y : α} (row : List α) (h : y ≤ x) :
    reverseRowBump y (row ++ [x]) =
      ((reverseRowBump y row).1 ++ [x], (reverseRowBump y row).2) := by
  simpa using reverseRowBump_append y row [x] (by simpa using h)

/-- A strictly smaller final entry is replaced and returned. -/
@[simp]
theorem reverseRowBump_append_singleton_of_lt {x y : α} (row : List α) (h : x < y) :
    reverseRowBump y (row ++ [x]) = (row ++ [y], some x) := by
  simp [reverseRowBump, List.reverse_append, h, List.map_reverse]

/-- Reverse insertion prepends precisely when no entry is strictly smaller. -/
@[simp]
theorem reverseRowBump_snd_eq_none_iff (y : α) (row : List α) :
    (reverseRowBump y row).2 = none ↔ ∀ z ∈ row, y ≤ z := by
  simp [reverseRowBump, rowBump_snd_eq_none_iff]

/-- With no smaller entry to replace, reverse insertion prepends the incoming letter. -/
theorem reverseRowBump_of_forall_le (y : α) (row : List α) (h : ∀ z ∈ row, y ≤ z) :
    reverseRowBump y row = (y :: row, none) := by
  have hd : ∀ z ∈ row.reverse.map OrderDual.toDual, z ≤ OrderDual.toDual y := by
    simpa using h
  dsimp only [reverseRowBump]
  rw [rowBump_of_forall_le _ _ hd]
  simp [List.map_reverse]

/-- Reverse insertion replaces the rightmost entry `x < y`, passing a suffix of entries at
least `y`. No ordering hypothesis on the row is needed. -/
theorem reverseRowBump_eq_some_iff (x y : α) (row result : List α) :
    reverseRowBump y row = (result, some x) ↔
      ∃ before after, row = before ++ x :: after ∧ result = before ++ y :: after ∧
        (∀ z ∈ after, y ≤ z) ∧ x < y := by
  constructor
  · intro h
    have hs : (rowBump (OrderDual.toDual y) (row.reverse.map OrderDual.toDual)).2 =
        some (OrderDual.toDual x) := by
      simpa [reverseRowBump] using congrArg Prod.snd h
    obtain ⟨after, before, hr, hout, hle, hxy⟩ :=
      (rowBump_eq_some_iff (α := OrderDual α) (OrderDual.toDual y)
        (OrderDual.toDual x) _ _).mp (Prod.ext rfl hs)
    refine ⟨before.reverse.map OrderDual.ofDual, after.reverse.map OrderDual.ofDual,
      ?_, ?_, ?_, hxy⟩
    · simpa [List.map_reverse, List.reverse_append, List.reverse_cons, List.append_assoc]
        using congrArg (fun l => (l.map OrderDual.ofDual).reverse) hr
    · have hf := congrArg Prod.fst h
      dsimp only [reverseRowBump] at hf
      have he := congrArg (fun l : List (OrderDual α) => (l.map OrderDual.ofDual).reverse) hout
      simpa [List.map_reverse, List.reverse_append,
        List.reverse_cons, List.append_assoc] using hf.symm.trans he
    · simpa using hle
  · rintro ⟨before, after, rfl, rfl, hle, hxy⟩
    have hd : ∀ z ∈ after.reverse.map OrderDual.toDual, z ≤ OrderDual.toDual y := by
      simpa using hle
    simp only [reverseRowBump, List.reverse_append, List.reverse_cons, List.map_append,
      List.map_cons, List.singleton_append, List.append_assoc]
    rw [rowBump_append _ _ _ hd,
      rowBump_cons_of_lt (α := OrderDual α) (x := OrderDual.toDual y)
        (y := OrderDual.toDual x) _ hxy]
    simp [List.map_reverse, List.reverse_append, List.reverse_cons, List.append_assoc]

/-- The letter returned by reverse insertion was an entry of the original row. -/
theorem mem_of_reverseRowBump_snd_eq_some {x y : α} {row : List α}
    (h : (reverseRowBump y row).2 = some x) : x ∈ row := by
  obtain ⟨before, after, rfl, _, _, _⟩ :=
    (reverseRowBump_eq_some_iff x y row (reverseRowBump y row).1).mp (Prod.ext rfl h)
  simp

/-- A letter returned by reverse insertion is strictly smaller than the incoming letter. -/
theorem lt_of_reverseRowBump_snd_eq_some {x y : α} {row : List α}
    (h : (reverseRowBump y row).2 = some x) : x < y := by
  obtain ⟨_, _, _, _, _, hxy⟩ :=
    (reverseRowBump_eq_some_iff x y row (reverseRowBump y row).1).mp (Prod.ext rfl h)
  exact hxy

/-- Index form of a reverse bump: it replaces the entry at some position `d` by `y`, where every
later entry is at least `y` and the replaced entry is strictly smaller. -/
theorem exists_set_of_reverseRowBump_snd_eq_some {x y : α} {row : List α}
    (h : (reverseRowBump y row).2 = some x) :
    ∃ d, ∃ hd : d < row.length, (reverseRowBump y row).1 = row.set d y ∧ row[d] = x ∧
      (∀ (i : ℕ) (hi : i < row.length), d < i → y ≤ row[i]) ∧ x < y := by
  obtain ⟨before, after, hrow, hres, hle, hxy⟩ :=
    (reverseRowBump_eq_some_iff x y row (reverseRowBump y row).1).mp (Prod.ext rfl h)
  rw [hres]
  subst hrow
  refine ⟨before.length, by simp, by simp, by simp, fun i hi hdi => ?_, hxy⟩
  rw [List.getElem_append_right hdi.le]
  simp only [List.getElem_cons, show i - before.length ≠ 0 by omega, ↓reduceDIte]
  exact hle _ (List.getElem_mem _)

/-- Reverse insertion conserves the letters: the changed row together with the returned letter
has the content of the original row together with the incoming letter. -/
theorem reverseRowBump_perm (y : α) (row : List α) :
    ((reverseRowBump y row).1 ++ (reverseRowBump y row).2.toList).Perm (y :: row) := by
  dsimp only [reverseRowBump]
  refine ((List.reverse_perm _).append_right _).trans
    (List.Perm.trans ?_ ((List.reverse_perm row).cons y))
  simpa [Option.toList_map] using (rowBump_perm (OrderDual.toDual y)
    (row.reverse.map OrderDual.toDual)).map OrderDual.ofDual

/-- A reverse bump preserves row length; prepending increases it by one. -/
theorem length_reverseRowBump (y : α) (row : List α) :
    (reverseRowBump y row).1.length + (reverseRowBump y row).2.toList.length =
      row.length + 1 := by
  simpa using (reverseRowBump_perm y row).length_eq

/-- Reverse inserting into a weakly increasing row preserves weak increase. -/
theorem sortedLE_reverseRowBump (y : α) {row : List α} (hrow : row.SortedLE) :
    (reverseRowBump y row).1.SortedLE := by
  have hd : (row.reverse.map OrderDual.toDual).SortedLE :=
    List.sortedLE_map_toDual.mpr hrow.reverse
  simpa [reverseRowBump] using sortedLE_rowBump (OrderDual.toDual y) hd

/-- Reverse inserting a new letter into a row without repetitions introduces no repetition. -/
theorem nodup_reverseRowBump (y : α) {row : List α} (hrow : row.Nodup) (hy : y ∉ row) :
    (reverseRowBump y row).1.Nodup :=
  ((reverseRowBump_perm y row).nodup_iff.mpr (hrow.cons hy)).of_append_left

/-- Reverse inserting a new letter into a strictly increasing row preserves strict increase. -/
theorem sortedLT_reverseRowBump (y : α) {row : List α} (hrow : row.SortedLT) (hy : y ∉ row) :
    (reverseRowBump y row).1.SortedLT :=
  (sortedLE_reverseRowBump y hrow.sortedLE).sortedLT_of_nodup
    (nodup_reverseRowBump y hrow.nodup hy)

/-- Reverse insertion recovers a forward bump in a weakly increasing row. -/
theorem reverseRowBump_rowBump_of_sortedLE (x y : α) {row : List α}
    (hrow : row.SortedLE) (hbump : (rowBump x row).2 = some y) :
    reverseRowBump y (rowBump x row).1 = (row, some x) := by
  obtain ⟨before, after, rfl, hout, -, hxy⟩ :=
    (rowBump_eq_some_iff x y _ (rowBump x _).1).mp (Prod.ext rfl hbump)
  rw [List.sortedLE_append, List.sortedLE_cons] at hrow
  exact (reverseRowBump_eq_some_iff x y _ _).mpr ⟨before, after, hout, rfl, hrow.2.1.1, hxy⟩

/-- Forward insertion recovers a reverse bump in a weakly increasing row. -/
theorem rowBump_reverseRowBump_of_sortedLE (x y : α) {row : List α}
    (hrow : row.SortedLE) (hbump : (reverseRowBump y row).2 = some x) :
    rowBump x (reverseRowBump y row).1 = (row, some y) := by
  obtain ⟨before, after, rfl, hout, -, hxy⟩ :=
    (reverseRowBump_eq_some_iff x y _ (reverseRowBump y _).1).mp (Prod.ext rfl hbump)
  rw [List.sortedLE_append] at hrow
  exact (rowBump_eq_some_iff x y _ _).mpr
    ⟨before, after, hout, rfl, fun z hz => hrow.2.2 z hz x (by simp), hxy⟩

end TauCeti
