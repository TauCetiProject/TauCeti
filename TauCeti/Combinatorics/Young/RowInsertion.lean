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

Reverse insertion replaces the rightmost entry strictly smaller than the incoming letter
(`TauCeti.reverseRowBump`). It is a case of `TauCeti.bumpLast`, which replaces the last entry with a
given property and is `TauCeti.bumpFirst` on the reversed row. For any comparison `r`, the two
replacements undo each other in a row in which no entry is `r`-related to an earlier one
(`List.Pairwise.bumpLast_bumpFirst`, `List.Pairwise.bumpFirst_bumpLast`).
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

/-! ### Replacing the last entry with a given property -/

/-- Insert a letter `x` into a row from the right, replacing and returning its last entry satisfying
`p`. If there is none, prepend `x` and return `none`. This is `TauCeti.bumpFirst` on the reversed
row. Reverse row bumping of `y` is the case `p = (· < y)`, and reverse dual row bumping is the case
`p = (· ≤ y)`. -/
def bumpLast (p : α → Prop) [DecidablePred p] (x : α) (row : List α) : List α × Option α :=
  ((bumpFirst p x row.reverse).1.reverse, (bumpFirst p x row.reverse).2)

section BumpLast

variable (p : α → Prop) [DecidablePred p] (x : α)

/-- Replacing the last entry satisfying `p` is replacing the first one in the reversed row. -/
theorem bumpLast_def (row : List α) : bumpLast p x row =
    ((bumpFirst p x row.reverse).1.reverse, (bumpFirst p x row.reverse).2) := (rfl)

@[simp]
theorem bumpLast_nil : bumpLast p x [] = ([x], none) := by simp [bumpLast_def]

variable {p}

/-- A suffix without an entry satisfying `p` is unchanged. -/
theorem bumpLast_append (row after : List α) (h : ∀ z ∈ after, ¬ p z) :
    bumpLast p x (row ++ after) = ((bumpLast p x row).1 ++ after, (bumpLast p x row).2) := by
  simp [bumpLast_def, bumpFirst_append x after.reverse row.reverse (by simpa using h)]

/-- A final entry satisfying `p` is replaced and returned. -/
@[simp]
theorem bumpLast_append_singleton_of_pos {y : α} (row : List α) (h : p y) :
    bumpLast p x (row ++ [y]) = (row ++ [x], some y) := by
  simp [bumpLast_def, h]

/-- A final entry not satisfying `p` is passed without changing it. -/
@[simp]
theorem bumpLast_append_singleton_of_neg {y : α} (row : List α) (h : ¬ p y) :
    bumpLast p x (row ++ [y]) = ((bumpLast p x row).1 ++ [y], (bumpLast p x row).2) :=
  bumpLast_append x row [y] (by simpa using h)

variable (p) in
/-- Nothing is returned precisely when no entry satisfies `p`. -/
@[simp]
theorem bumpLast_snd_eq_none_iff (row : List α) :
    (bumpLast p x row).2 = none ↔ ∀ z ∈ row, ¬ p z := by
  simp [bumpLast_def]

/-- If no entry satisfies `p`, the letter is prepended. -/
theorem bumpLast_of_forall_not (row : List α) (h : ∀ z ∈ row, ¬ p z) :
    bumpLast p x row = (x :: row, none) := by
  simpa using bumpLast_append x [] row h

/-- The full characterization of a replacement from the right: an entry `y` satisfying `p` is
followed by a suffix without an entry satisfying `p`, and only that entry is replaced. -/
theorem bumpLast_eq_some_iff (y : α) (row result : List α) :
    bumpLast p x row = (result, some y) ↔
      ∃ before after, row = before ++ y :: after ∧ result = before ++ x :: after ∧
        (∀ z ∈ after, ¬ p z) ∧ p y := by
  constructor
  · intro h
    rw [bumpLast_def, Prod.mk.injEq, List.reverse_eq_iff] at h
    obtain ⟨after, before, hrow, hres, hafter, hy⟩ :=
      (bumpFirst_eq_some_iff x y row.reverse result.reverse).mp (Prod.ext h.1 h.2)
    exact ⟨before.reverse, after.reverse, by simpa using congrArg List.reverse hrow,
      by simpa using congrArg List.reverse hres, by simpa using hafter, hy⟩
  · rintro ⟨before, after, rfl, rfl, hafter, hy⟩
    rw [List.append_cons, bumpLast_append x _ after hafter,
      bumpLast_append_singleton_of_pos x before hy, ← List.append_cons]

variable {x} in
/-- The letter returned was an entry of the original row. -/
theorem mem_of_bumpLast_snd_eq_some {y : α} {row : List α}
    (h : (bumpLast p x row).2 = some y) : y ∈ row :=
  List.mem_reverse.mp (mem_of_bumpFirst_snd_eq_some h)

variable {x} in
/-- The letter returned satisfies `p`. -/
theorem of_bumpLast_snd_eq_some {y : α} {row : List α}
    (h : (bumpLast p x row).2 = some y) : p y :=
  of_bumpFirst_snd_eq_some h

variable {x} in
/-- Index form of a replacement from the right: the entry at some position `d` satisfies `p` and is
replaced, and no later entry satisfies `p`. -/
theorem exists_set_of_bumpLast_snd_eq_some {y : α} {row : List α}
    (h : (bumpLast p x row).2 = some y) :
    ∃ d, ∃ hd : d < row.length, (bumpLast p x row).1 = row.set d x ∧ row[d] = y ∧
      (∀ (i : ℕ) (hi : i < row.length), d < i → ¬ p row[i]) ∧ p y := by
  obtain ⟨before, after, hrow, hres, hafter, hy⟩ :=
    (bumpLast_eq_some_iff x y row (bumpLast p x row).1).mp (Prod.ext rfl h)
  rw [hres]
  subst hrow
  refine ⟨before.length, by simp, by simp, by simp, fun i hi hdi => ?_, hy⟩
  rw [List.getElem_append_right hdi.le]
  simp only [List.getElem_cons, show i - before.length ≠ 0 by omega, ↓reduceDIte]
  exact hafter _ (List.getElem_mem _)

variable (p) in
/-- The changed row together with the letter returned has the content of the original row together
with the inserted letter. -/
theorem bumpLast_perm (row : List α) :
    ((bumpLast p x row).1 ++ (bumpLast p x row).2.toList).Perm (x :: row) :=
  ((List.reverse_perm _).append_right _).trans
    ((bumpFirst_perm p x row.reverse).trans ((List.reverse_perm row).cons x))

variable (p) in
/-- The changed row is not empty. -/
@[simp]
theorem bumpLast_fst_ne_nil (row : List α) : (bumpLast p x row).1 ≠ [] := by
  simp [bumpLast_def]

variable (p) in
/-- A replacement preserves row length; prepending increases it by one. -/
theorem length_bumpLast (row : List α) :
    (bumpLast p x row).1.length + (bumpLast p x row).2.toList.length = row.length + 1 := by
  simpa using (bumpLast_perm p x row).length_eq

/-- Replacing the last entry satisfying `p` preserves a row in which every entry is `r`-related to
all later ones, when `r x z` for every entry `z` not satisfying `p`, and every entry which is
`r`-related to an entry satisfying `p` is `r`-related to `x`. -/
theorem pairwise_bumpLast {r : α → α → Prop} {row : List α} (hrow : row.Pairwise r)
    (hneg : ∀ z ∈ row, ¬ p z → r x z) (hpos : ∀ y ∈ row, ∀ z ∈ row, p y → r z y → r z x) :
    (bumpLast p x row).1.Pairwise r := by
  rw [bumpLast_def, List.pairwise_reverse]
  exact pairwise_bumpFirst (r := fun a b => r b a) x (List.pairwise_reverse.mpr hrow)
    (by simpa using hneg) (by simpa using hpos)

end BumpLast

/-! ### The two replacements undo each other -/

section Inverse

variable {r : α → α → Prop} [DecidableRel r] {x y : α} {row : List α}

/-- Bumping from the right undoes bumping from the left: if `x` bumps `y`, the first entry with
`r x y`, out of a row in which no entry is `r`-related to an earlier one, then `y` bumps `x` back
as the last entry with `r x y`. -/
theorem _root_.List.Pairwise.bumpLast_bumpFirst (hrow : row.Pairwise fun a b => ¬ r b a)
    (hbump : (bumpFirst (r x) x row).2 = some y) :
    bumpLast (r · y) y (bumpFirst (r x) x row).1 = (row, some x) := by
  obtain ⟨before, after, rfl, hout, -, hxy⟩ :=
    (bumpFirst_eq_some_iff x y _ (bumpFirst (r x) x _).1).mp (Prod.ext rfl hbump)
  exact (bumpLast_eq_some_iff y x _ _).mpr ⟨before, after, hout, rfl,
    (List.pairwise_cons.mp (List.pairwise_append.mp hrow).2.1).1, hxy⟩

/-- Bumping from the left undoes bumping from the right: if `y` bumps `x`, the last entry with
`r x y`, out of a row in which no entry is `r`-related to an earlier one, then `x` bumps `y` back
as the first entry with `r x y`. -/
theorem _root_.List.Pairwise.bumpFirst_bumpLast (hrow : row.Pairwise fun a b => ¬ r b a)
    (hbump : (bumpLast (r · y) y row).2 = some x) :
    bumpFirst (r x) x (bumpLast (r · y) y row).1 = (row, some y) := by
  obtain ⟨before, after, rfl, hout, -, hxy⟩ :=
    (bumpLast_eq_some_iff y x _ (bumpLast (r · y) y _).1).mp (Prod.ext rfl hbump)
  exact (bumpFirst_eq_some_iff x y _ _).mpr ⟨before, after, hout, rfl,
    fun z hz => (List.pairwise_append.mp hrow).2.2 z hz x List.mem_cons_self, hxy⟩

end Inverse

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

open List in
/-- For a weakly increasing row, the row obtained by inserting `x` has at least `n`
entries at most `a` exactly when the original row does, or when `x ≤ a` and the original
row has at least `n - 1` entries at most `x`. -/
theorem le_countP_rowBump_fst_iff (x a : α) {row : List α} (hrow : row.SortedLE)
    (n : ℕ) :
    n ≤ ((rowBump x row).1.countP (fun y => y ≤ a)) ↔
      n ≤ row.countP (fun y => y ≤ a) ∨
        (x ≤ a ∧ n ≤ row.countP (fun y => y ≤ x) + 1) := by
  induction row generalizing n with
  | nil =>
    by_cases hxa : x ≤ a
    · simp [hxa]
      omega
    · simp [hxa]
  | cons y row ih =>
    obtain ⟨hhead, htail⟩ := sortedLE_cons.mp hrow
    by_cases hxy : x < y
    · have hxzero : row.countP (fun z => z ≤ x) = 0 := by
        apply countP_eq_zero.mpr
        intro z hz
        simpa using not_le.mpr (hxy.trans_le (hhead z hz))
      rw [rowBump_cons_of_lt row hxy]
      by_cases hya : y ≤ a
      · have hxa := hxy.le.trans hya
        simp only [countP_cons]
        simp [hya, hxa, hxzero, not_le.mpr hxy]
        omega
      · have hazero : row.countP (fun z => z ≤ a) = 0 := by
          apply countP_eq_zero.mpr
          intro z hz
          simpa using not_le.mpr ((lt_of_not_ge hya).trans_le (hhead z hz))
        by_cases hxa : x ≤ a
        · simp [hxzero, hazero, hya, hxa, not_le.mpr hxy]
          omega
        · simp [hxzero, hazero, hya, hxa, not_le.mpr hxy]
    · rw [rowBump_cons_of_le row (not_lt.mp hxy)]
      have hi := ih htail
      by_cases hya : y ≤ a
      · cases n with
        | zero => simp
        | succ n => simpa [hya, not_lt.mp hxy, Nat.succ_le_succ_iff] using hi n
      · have hxa : ¬ x ≤ a := fun h => hya ((not_lt.mp hxy).trans h)
        simpa [hya, hxa] using hi n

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

/-! ### Reverse row bumping -/

/-- Reverse insert a letter by replacing and returning the rightmost strictly smaller entry.
If no entry is smaller, prepend the letter and return `none`. The row is returned in its
original orientation. -/
def reverseRowBump (y : α) (row : List α) : List α × Option α := bumpLast (· < y) y row

/-- Reverse row bumping replaces the last strictly smaller entry. -/
theorem reverseRowBump_def (y : α) (row : List α) :
    reverseRowBump y row = bumpLast (· < y) y row := (rfl)

@[simp]
theorem reverseRowBump_nil (y : α) : reverseRowBump y [] = ([y], none) := bumpLast_nil _ y

/-- A suffix whose letters are at least the incoming letter is unchanged. -/
theorem reverseRowBump_append (y : α) (row after : List α)
    (h : ∀ z ∈ after, y ≤ z) :
    reverseRowBump y (row ++ after) =
      ((reverseRowBump y row).1 ++ after, (reverseRowBump y row).2) :=
  bumpLast_append y row after fun z hz => (h z hz).not_gt

/-- A final entry at least the incoming letter is passed without changing it. -/
@[simp]
theorem reverseRowBump_append_singleton_of_le {x y : α} (row : List α) (h : y ≤ x) :
    reverseRowBump y (row ++ [x]) =
      ((reverseRowBump y row).1 ++ [x], (reverseRowBump y row).2) :=
  bumpLast_append_singleton_of_neg y row h.not_gt

/-- A strictly smaller final entry is replaced and returned. -/
@[simp]
theorem reverseRowBump_append_singleton_of_lt {x y : α} (row : List α) (h : x < y) :
    reverseRowBump y (row ++ [x]) = (row ++ [y], some x) :=
  bumpLast_append_singleton_of_pos y row h

/-- Reverse insertion prepends precisely when no entry is strictly smaller. -/
@[simp]
theorem reverseRowBump_snd_eq_none_iff (y : α) (row : List α) :
    (reverseRowBump y row).2 = none ↔ ∀ z ∈ row, y ≤ z := by
  simp [reverseRowBump_def]

/-- With no smaller entry to replace, reverse insertion prepends the incoming letter. -/
theorem reverseRowBump_of_forall_le (y : α) (row : List α) (h : ∀ z ∈ row, y ≤ z) :
    reverseRowBump y row = (y :: row, none) :=
  bumpLast_of_forall_not y row fun z hz => (h z hz).not_gt

/-- Reverse insertion replaces the rightmost entry `x < y`, passing a suffix of entries at
least `y`. No ordering hypothesis on the row is needed. -/
theorem reverseRowBump_eq_some_iff (x y : α) (row result : List α) :
    reverseRowBump y row = (result, some x) ↔
      ∃ before after, row = before ++ x :: after ∧ result = before ++ y :: after ∧
        (∀ z ∈ after, y ≤ z) ∧ x < y := by
  simp only [reverseRowBump_def, bumpLast_eq_some_iff, not_lt]

/-- Reverse insertion conserves the letters: the changed row together with the returned letter
has the content of the original row together with the incoming letter. -/
theorem reverseRowBump_perm (y : α) (row : List α) :
    ((reverseRowBump y row).1 ++ (reverseRowBump y row).2.toList).Perm (y :: row) :=
  bumpLast_perm (· < y) y row

/-- Reverse inserting into a weakly increasing row preserves weak increase. -/
theorem sortedLE_reverseRowBump (y : α) {row : List α} (hrow : row.SortedLE) :
    (reverseRowBump y row).1.SortedLE :=
  (pairwise_bumpLast y hrow.pairwise (fun _ _ => le_of_not_gt)
    fun _ _ _ _ h h' => h'.trans h.le).sortedLE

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
    reverseRowBump y (rowBump x row).1 = (row, some x) :=
  (hrow.pairwise.imp not_lt_of_ge).bumpLast_bumpFirst (r := (· < ·)) hbump

/-- Forward insertion recovers a reverse bump in a weakly increasing row. -/
theorem rowBump_reverseRowBump_of_sortedLE (x y : α) {row : List α}
    (hrow : row.SortedLE) (hbump : (reverseRowBump y row).2 = some x) :
    rowBump x (reverseRowBump y row).1 = (row, some y) :=
  (hrow.pairwise.imp not_lt_of_ge).bumpFirst_bumpLast (r := (· < ·)) hbump

end TauCeti
