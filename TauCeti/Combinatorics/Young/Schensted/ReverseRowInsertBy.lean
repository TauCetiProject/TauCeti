/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Schensted.RowInsertBy

/-!
# Reverse row insertion for a general comparison

Insertion `TauCeti.rowInsertBy r` of a letter into a list of rows can be undone, once the row in
which it added its cell is known. Reverse insertion removes the last entry of that row and moves it
up: a letter `y` coming from below replaces the last entry `x` of a row with `r x y`, and the
replaced entry moves to the row above, until a letter leaves the first row. For `r = (· < ·)` this
is `TauCeti.reverseRowInsert`, and for `r = (· ≤ ·)` it is `TauCeti.reverseDualRowInsert`.

Reverse insertion undoes insertion into nonempty rows as soon as no entry of a row is `r`-related to
an earlier entry of that row. In the other direction, from the end of a row of a tableau for `r`
that is longer than the next row, reverse insertion returns rows and a letter whose insertion gives
back the original tableau. If moreover `r` is transitive and `r a c` implies `r a b` or `r b c` for
every `b`, as holds for `<` and `≤` in a linear order, then the rows returned form a tableau for
`r`, and insertion is a bijection from the pairs of a tableau and a letter onto the tableaux with a
chosen corner.

## Main definitions

* `TauCeti.reverseRowInsertBy`: reverse insertion from the end of a given row.
* `TauCeti.rowInsertByEquiv`: insertion as a bijection onto the tableaux with a chosen corner.

## Main results

* `TauCeti.reverseRowInsertBy_rowInsertBy`: reverse insertion undoes insertion.
* `TauCeti.rowInsertBy_reverseRowInsertBy`: insertion undoes reverse insertion from a corner.
* `List.IsTableauRowsBy.reverseRowInsertBy`: reverse insertion from a corner preserves tableaux.

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Section 1.1.
* D. E. Knuth, *Permutations, matrices, and generalized Young tableaux*, Pacific J. Math. 34
  (1970), 709--727.
-/

public section

namespace TauCeti

open List

variable {α : Type*} (r : α → α → Prop) [DecidableRel r]

/-- **Reverse row insertion for the comparison `r`** from the end of row `k`: remove the last entry
of row `k` (deleting the row if it becomes empty), let it replace the last entry of row `k - 1` that
is `r`-related to it, move the replaced entry to row `k - 2` in the same way, and so on up to the
first row. The second component is the letter that leaves the first row, or `none` if some step
fails, which does not happen at a corner of a tableau for `r`. -/
def reverseRowInsertBy : ℕ → List (List α) → List (List α) × Option α
  | _, [] => ([], none)
  | 0, row :: rows => (if row.dropLast = [] then rows else row.dropLast :: rows, row.getLast?)
  | k + 1, row :: rows =>
    (reverseRowInsertBy k rows).2.elim (row :: (reverseRowInsertBy k rows).1, none) fun y =>
      ((bumpLast (r · y) y row).1 :: (reverseRowInsertBy k rows).1, (bumpLast (r · y) y row).2)

/-- Reverse insertion into the empty list of rows fails. -/
@[simp]
theorem reverseRowInsertBy_nil (k : ℕ) :
    reverseRowInsertBy r k ([] : List (List α)) = ([], none) := by
  cases k <;> simp [reverseRowInsertBy]

/-- Reverse insertion from the end of the first row removes its last entry and returns it. -/
theorem reverseRowInsertBy_zero_cons (row : List α) (rows : List (List α)) :
    reverseRowInsertBy r 0 (row :: rows) =
      (if row.dropLast = [] then rows else row.dropLast :: rows, row.getLast?) := (rfl)

variable {r}

/-- A letter returned by reverse insertion into the rows below the first is bumped into the first
row. -/
theorem reverseRowInsertBy_succ_cons_of_eq_some {k : ℕ} {y : α} (row : List α)
    {rows : List (List α)} (h : (reverseRowInsertBy r k rows).2 = some y) :
    reverseRowInsertBy r (k + 1) (row :: rows) =
      ((bumpLast (r · y) y row).1 :: (reverseRowInsertBy r k rows).1,
        (bumpLast (r · y) y row).2) := by
  simp [reverseRowInsertBy, h]

/-- If reverse insertion into the rows below the first fails, it fails. -/
theorem reverseRowInsertBy_succ_cons_of_eq_none {k : ℕ} (row : List α) {rows : List (List α)}
    (h : (reverseRowInsertBy r k rows).2 = none) :
    reverseRowInsertBy r (k + 1) (row :: rows) =
      (row :: (reverseRowInsertBy r k rows).1, none) := by
  simp [reverseRowInsertBy, h]

/-- A property of rows that is preserved by removing the last of several entries, and by bumping a
letter into a row from the right, is preserved by reverse row insertion. -/
theorem forall_mem_reverseRowInsertBy {P : List α → Prop}
    (hdrop : ∀ row, row.dropLast ≠ [] → P row → P row.dropLast)
    (hbump : ∀ y row, P row → P (bumpLast (r · y) y row).1) (k : ℕ) {rows : List (List α)}
    (h : ∀ row ∈ rows, P row) : ∀ row ∈ (reverseRowInsertBy r k rows).1, P row := by
  induction rows generalizing k with
  | nil => simp
  | cons row rows ih =>
    obtain ⟨hrow, hrows⟩ := forall_mem_cons.mp h
    cases k with
    | zero =>
      rw [reverseRowInsertBy_zero_cons]
      split_ifs with hd
      · exact hrows
      · exact forall_mem_cons.mpr ⟨hdrop row hd hrow, hrows⟩
    | succ k =>
      cases hret : (reverseRowInsertBy r k rows).2 with
      | none =>
        rw [reverseRowInsertBy_succ_cons_of_eq_none row hret]
        exact forall_mem_cons.mpr ⟨hrow, ih k hrows⟩
      | some y =>
        rw [reverseRowInsertBy_succ_cons_of_eq_some row hret]
        exact forall_mem_cons.mpr ⟨hbump y row hrow, ih k hrows⟩

/-- Reverse row insertion into nonempty rows gives nonempty rows. -/
theorem nil_notMem_reverseRowInsertBy (k : ℕ) {rows : List (List α)} (h : [] ∉ rows) :
    [] ∉ (reverseRowInsertBy r k rows).1 := fun hnil =>
  forall_mem_reverseRowInsertBy (P := (· ≠ [])) (fun _ hd _ => hd)
    (fun y row _ => bumpLast_fst_ne_nil _ y row) k (fun _ hrow hrow' => h (hrow' ▸ hrow)) []
    hnil rfl

/-- **Reverse insertion undoes insertion**: reverse insertion from the new cell recovers the rows
and returns the inserted letter. The rows are assumed nonempty and without an entry that is
`r`-related to an earlier entry of its row; no condition on the columns is needed. -/
theorem reverseRowInsertBy_rowInsertBy (x : α) {rows : List (List α)} (hne : [] ∉ rows)
    (hs : ∀ row ∈ rows, row.Pairwise fun a b => ¬ r b a) :
    reverseRowInsertBy r (rowInsertIndexBy r x rows) (rowInsertBy r x rows) = (rows, some x) := by
  induction rows generalizing x with
  | nil => simp [reverseRowInsertBy_zero_cons]
  | cons row rows ih =>
    obtain ⟨hrow, hrows⟩ := forall_mem_cons.mp hs
    rw [mem_cons, not_or] at hne
    cases hb : (bumpFirst (r x) x row).2 with
    | none =>
      rw [rowInsertBy_cons_of_eq_none rows hb, rowInsertIndexBy_cons_of_eq_none rows hb,
        bumpFirst_of_forall_not x row ((bumpFirst_snd_eq_none_iff _ x row).mp hb),
        reverseRowInsertBy_zero_cons]
      simp [Ne.symm hne.1]
    | some y =>
      have ih' := ih y hne.2 hrows
      rw [rowInsertBy_cons_of_eq_some rows hb, rowInsertIndexBy_cons_of_eq_some rows hb,
        reverseRowInsertBy_succ_cons_of_eq_some _ (by rw [ih']), ih', hrow.bumpLast_bumpFirst hb]

/-! ### Reverse insertion from a corner -/

/-- If `U` sits on top of `L`, then the letter `L[c]` coming from `L` bumps a letter out of `U`,
from a column weakly right of `c`. -/
private theorem exists_bumpLast_snd_eq_some {U L : List α} (hUL : U.IsRowAboveBy r L) {c : ℕ}
    (hc : c < L.length) :
    ∃ d, ∃ hd : d < U.length, (bumpLast (r · L[c]) L[c] U).2 = some U[d] ∧
      (bumpLast (r · L[c]) L[c] U).1 = U.set d L[c] ∧ c ≤ d ∧ r U[d] L[c] ∧
        ∀ (j : ℕ) (hj : j < U.length), d < j → ¬ r U[j] L[c] := by
  -- column `c` of `U` holds an entry `r`-related to the incoming letter, so the bump succeeds
  have hcU : c < U.length := hc.trans_le hUL.length_le
  have hUc : r U[c] L[c] := hUL.getElem_rel c hcU hc
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp fun hnone =>
    (bumpLast_snd_eq_none_iff (r · L[c]) L[c] U).mp hnone _ (getElem_mem hcU) hUc
  obtain ⟨d, hd, hU', rfl, hpost, hxy⟩ := exists_set_of_bumpLast_snd_eq_some hx
  exact ⟨d, hd, hx, hU', not_lt.mp fun hdc => hpost c hcU hdc hUc, hxy, hpost⟩

/-- Reverse insertion from the end of a nonempty row succeeds when every row sits on top of the next
one: it returns an entry of the first row. -/
private theorem exists_reverseRowInsertBy_snd_eq_some {k : ℕ} {rows : List (List α)}
    (h : rows.IsChain (IsRowAboveBy r)) (hk : 0 < (rows.getD k []).length) :
    ∃ c, ∃ hc : c < (rows.headD []).length,
      (reverseRowInsertBy r k rows).2 = some (rows.headD [])[c] := by
  induction rows generalizing k with
  | nil => simp at hk
  | cons row rows ih =>
    obtain ⟨habove, hrows⟩ := isChain_isRowAboveBy_cons.mp h
    simp only [headD_cons]
    cases k with
    | zero =>
      rw [getD_cons_zero] at hk
      exact ⟨row.length - 1, by omega, by simp [reverseRowInsertBy_zero_cons, getLast?_eq_getElem?]⟩
    | succ k =>
      obtain ⟨c, hc, hret⟩ := ih hrows (by simpa using hk)
      obtain ⟨d, hd, hx, -⟩ := exists_bumpLast_snd_eq_some habove hc
      exact ⟨d, hd, by rw [reverseRowInsertBy_succ_cons_of_eq_some row hret, hx]⟩

variable (r) in
/-- The column relation between an old row `L` and the row `L'` replacing it after reverse
insertion, when the letter `a` left `L`: `L'` is no longer, each entry of `L` is kept or is
`r`-related to the one replacing it, and `a` is `r`-related to the entries of `L'` in the columns
from `c` on, where `c` is the column that `a` left. -/
private structure ReverseStep (L L' : List α) (c : ℕ) (a : α) : Prop where
  length_le : L'.length ≤ L.length
  eq_or_rel : ∀ (j : ℕ) (h₁ : j < L.length) (h₂ : j < L'.length), L[j] = L'[j] ∨ r L[j] L'[j]
  rel : ∀ (j : ℕ) (h₂ : j < L'.length), c ≤ j → r a L'[j]

/-- The column step of reverse insertion: if `U` sits on top of `L` and the letter `L[c]`
ejected from `L` bumps a letter out of `U`, then the new upper row sits on top of the new
lower row, and the relation `ReverseStep` passes from `(L, L')` to the upper rows. -/
private theorem reverseStep_bumpLast [IsTrans α r] (hr : ∀ a b c, r a c → r a b ∨ r b c)
    {U L L' : List α} {c : ℕ} {hc : c < L.length} (hUL : U.IsRowAboveBy r L)
    (hstep : ReverseStep r L L' c L[c]) :
    ∃ d, ∃ hd : d < U.length, (bumpLast (r · L[c]) L[c] U).2 = some U[d] ∧
      (bumpLast (r · L[c]) L[c] U).1.IsRowAboveBy r L' ∧
        ReverseStep r U (bumpLast (r · L[c]) L[c] U).1 d U[d] := by
  obtain ⟨d, hd, hx, hU', hcd, hxy, hpost⟩ := exists_bumpLast_snd_eq_some hUL hc
  refine ⟨d, hd, hx, ?_, ?_⟩ <;> rw [hU']
  · refine ⟨by simpa using hstep.length_le.trans hUL.length_le, fun j hu hl => ?_⟩
    rw [length_set] at hu
    rw [getElem_set]
    split_ifs with hdj
    · exact hstep.rel j hl (hdj ▸ hcd)
    · have hjL := hl.trans_le hstep.length_le
      have hUj := hUL.getElem_rel j hu hjL
      exact (hstep.eq_or_rel j hjL hl).elim (fun h => h ▸ hUj) (_root_.trans hUj)
  · refine ⟨by simp, fun j h₁ h₂ => ?_, fun j h₂ hdj => ?_⟩ <;> rw [getElem_set]
    · split_ifs with hdj
      · subst hdj
        exact .inr hxy
      · exact .inl rfl
    · split_ifs with hdj'
      · exact hxy
      · rw [length_set] at h₂
        exact (hr _ U[j] _ hxy).resolve_right (hpost j h₂ (by omega))

/-- The invariant of reverse insertion from a corner: the letter returned was ejected from some
column `c` of the first row, every row of the result sits on top of the next one, and its first row
satisfies `ReverseStep`. -/
private theorem exists_reverseStep_reverseRowInsertBy [IsTrans α r]
    (hr : ∀ a b c, r a c → r a b ∨ r b c) {k : ℕ} {rows : List (List α)}
    (h : rows.IsChain (IsRowAboveBy r))
    (hk : (rows.getD (k + 1) []).length < (rows.getD k []).length) :
    ∃ c, ∃ hc : c < (rows.headD []).length,
      (reverseRowInsertBy r k rows).2 = some (rows.headD [])[c] ∧
        (reverseRowInsertBy r k rows).1.IsChain (IsRowAboveBy r) ∧
        ReverseStep r (rows.headD []) ((reverseRowInsertBy r k rows).1.headD []) c
          (rows.headD [])[c] := by
  induction rows generalizing k with
  | nil => simp at hk
  | cons row rows ih =>
    obtain ⟨habove, hrows⟩ := isChain_isRowAboveBy_cons.mp h
    simp only [headD_cons]
    cases k with
    | zero =>
      have hk' : (rows.headD []).length < row.length := by
        cases rows <;> simpa using hk
      refine ⟨row.length - 1, by omega,
        by simp [reverseRowInsertBy_zero_cons, getLast?_eq_getElem?], ?_⟩
      rw [reverseRowInsertBy_zero_cons]
      split_ifs with hd
      · -- a one-cell first row at a corner has nothing below it
        have hnil : rows.headD [] = [] :=
          length_eq_zero_iff.mp (by have := dropLast_eq_nil_iff.mp hd; omega)
        refine ⟨hrows, ?_⟩
        rw [hnil]
        exact ⟨by simp, by simp, by simp⟩
      · refine ⟨isChain_isRowAboveBy_cons.mpr ⟨habove.dropLast hk', hrows⟩,
          by simp, fun j h₁ h₂ => .inl (by simp), fun j h₂ hj => ?_⟩
        simp only [headD_cons, length_dropLast] at h₂
        omega
    | succ k =>
      obtain ⟨c, hc, hret, hchain, hstep⟩ := ih hrows (by simpa using hk)
      obtain ⟨d, hd, hx, hU, hstep'⟩ := reverseStep_bumpLast hr habove hstep
      rw [reverseRowInsertBy_succ_cons_of_eq_some row hret]
      exact ⟨d, hd, hx, isChain_isRowAboveBy_cons.mpr ⟨hU, hchain⟩, hstep'⟩

/-- **Reverse insertion preserves tableaux at corners**: reverse insertion from the end of a row `k`
of a tableau for `r` whose next row is strictly shorter gives a tableau for `r`. The relation `r` is
assumed transitive, and such that `r a c` implies `r a b` or `r b c`. -/
theorem _root_.List.IsTableauRowsBy.reverseRowInsertBy [IsTrans α r]
    (hr : ∀ a b c, r a c → r a b ∨ r b c) {k : ℕ} {rows : List (List α)}
    (h : rows.IsTableauRowsBy r)
    (hk : (rows.getD (k + 1) []).length < (rows.getD k []).length) :
    (reverseRowInsertBy r k rows).1.IsTableauRowsBy r := by
  obtain ⟨-, -, -, hchain, -⟩ := exists_reverseStep_reverseRowInsertBy hr h.isChain hk
  exact ⟨nil_notMem_reverseRowInsertBy k h.nil_notMem,
    forall_mem_reverseRowInsertBy (fun row _ hrow => hrow.sublist (dropLast_sublist row))
      (fun y _ hrow => pairwise_bumpLast y hrow (fun _ _ => id) fun _ _ _ _ hwy hwz hyz =>
        hwz (_root_.trans hwy hyz)) k h.pairwise, hchain⟩

/-- **Insertion undoes reverse insertion at a corner.** If row `k + 1` of a tableau for `r` is
strictly shorter than row `k`, then reverse insertion from the end of row `k` returns a letter `x`
and rows into which the insertion of `x` recovers the tableau, with its new cell in row `k`. -/
theorem rowInsertBy_reverseRowInsertBy {k : ℕ} {rows : List (List α)} (h : rows.IsTableauRowsBy r)
    (hk : (rows.getD (k + 1) []).length < (rows.getD k []).length) :
    ∃ x, (reverseRowInsertBy r k rows).2 = some x ∧
      rowInsertBy r x (reverseRowInsertBy r k rows).1 = rows ∧
        rowInsertIndexBy r x (reverseRowInsertBy r k rows).1 = k := by
  obtain ⟨c, hc, hx⟩ := exists_reverseRowInsertBy_snd_eq_some h.isChain (Nat.zero_lt_of_lt hk)
  refine ⟨_, hx, ?_⟩
  obtain ⟨hne, hs, -⟩ := h
  generalize (rows.headD [])[c] = x at hx
  clear hc
  induction rows generalizing k x with
  | nil => simp at hk
  | cons row rows ih =>
    rw [mem_cons, not_or] at hne
    obtain ⟨hrow, hrows⟩ := forall_mem_cons.mp hs
    cases k with
    | zero =>
      -- the last entry `x` of the first row is appended to the remaining ones
      rw [reverseRowInsertBy_zero_cons] at hx ⊢
      obtain ⟨ys, rfl⟩ := getLast?_eq_some_iff.mp hx
      have hys : ∀ z ∈ ys, ¬ r x z := fun z hz =>
        (pairwise_append.mp hrow).2.2 z hz x mem_cons_self
      rw [dropLast_concat]
      split_ifs with hd
      · subst hd
        cases rows with
        | nil => simp
        | cons lower rows => simp_all
      · have hb := (bumpFirst_snd_eq_none_iff (r x) x ys).mpr hys
        rw [rowInsertBy_cons_of_eq_none rows hb, rowInsertIndexBy_cons_of_eq_none rows hb,
          bumpFirst_of_forall_not x ys hys]
        exact ⟨rfl, rfl⟩
    | succ k =>
      cases hret : (reverseRowInsertBy r k rows).2 with
      | none => simp [reverseRowInsertBy_succ_cons_of_eq_none row hret] at hx
      | some y =>
        rw [reverseRowInsertBy_succ_cons_of_eq_some row hret] at hx ⊢
        -- the first row is recovered by the local inverse, the remaining rows by induction
        have hb := hrow.bumpFirst_bumpLast hx
        obtain ⟨hins, hidx⟩ := ih (by simpa using hk) hne.2 hrows y hret
        rw [rowInsertBy_cons_of_eq_some _ (by rw [hb]), rowInsertIndexBy_cons_of_eq_some _
          (by rw [hb]), hb, hins, hidx]
        exact ⟨rfl, rfl⟩

/-- **The shape after reverse insertion** from a corner: row `k` loses one cell and every other row
keeps its length. Rows beyond the last one are read as empty. -/
theorem length_getD_reverseRowInsertBy {k : ℕ} {rows : List (List α)} (h : rows.IsTableauRowsBy r)
    (hk : (rows.getD (k + 1) []).length < (rows.getD k []).length) (i : ℕ) :
    ((reverseRowInsertBy r k rows).1.getD i []).length =
      (rows.getD i []).length - if i = k then 1 else 0 := by
  obtain ⟨x, -, hins, hidx⟩ := rowInsertBy_reverseRowInsertBy h hk
  have := length_getD_rowInsertBy r x (reverseRowInsertBy r k rows).1 i
  rw [hins, hidx] at this
  omega

/-! ### Insertion as a bijection -/

/-- **Row insertion for the comparison `r` is a bijection** between pairs of a tableau for `r` and a
letter, and pairs of a tableau for `r` and a row `k` ending in a corner, that is, whose next row is
strictly shorter. It sends the rows and the letter to the result of the insertion with the row of
the new cell; the inverse is reverse insertion. The relation `r` is assumed transitive, and such
that `r a c` implies `r a b` or `r b c`. -/
def rowInsertByEquiv [IsTrans α r] (hr : ∀ a b c, r a c → r a b ∨ r b c) :
    {rows : List (List α) // rows.IsTableauRowsBy r} × α ≃
      {p : List (List α) × ℕ //
        p.1.IsTableauRowsBy r ∧ (p.1.getD (p.2 + 1) []).length < (p.1.getD p.2 []).length} where
  toFun p := ⟨(rowInsertBy r p.2 p.1.val, rowInsertIndexBy r p.2 p.1.val),
    p.1.property.rowInsertBy hr p.2, length_getD_succ_rowInsertIndexBy_lt r
      p.1.property.isChain.sortedGE_map_length_of_isRowAboveBy p.2⟩
  invFun p := (⟨(reverseRowInsertBy r p.val.2 p.val.1).1,
      p.property.1.reverseRowInsertBy hr p.property.2⟩,
    (reverseRowInsertBy r p.val.2 p.val.1).2.get (Option.isSome_iff_exists.mpr
      ((rowInsertBy_reverseRowInsertBy p.property.1 p.property.2).imp fun _ h => h.1)))
  left_inv p := by
    have h := reverseRowInsertBy_rowInsertBy p.2 p.1.property.nil_notMem p.1.property.pairwise
    exact Prod.ext (Subtype.ext (by simp [h])) (by simp [h])
  right_inv p := by
    obtain ⟨x, hx, hins, hidx⟩ :=
      rowInsertBy_reverseRowInsertBy p.property.1 p.property.2
    exact Subtype.ext (Prod.ext (by simpa [hx] using hins) (by simpa [hx] using hidx))

/-- `rowInsertByEquiv` sends rows and a letter to the result of the insertion with the row of the
new cell. -/
@[simp]
theorem rowInsertByEquiv_apply_coe [IsTrans α r] (hr : ∀ a b c, r a c → r a b ∨ r b c)
    (rows : {rows : List (List α) // rows.IsTableauRowsBy r}) (x : α) :
    (rowInsertByEquiv hr (rows, x) : List (List α) × ℕ) =
      (rowInsertBy r x rows.val, rowInsertIndexBy r x rows.val) := (rfl)

/-- The rows of `(rowInsertByEquiv hr).symm p` are the result of reverse insertion. -/
@[simp]
theorem rowInsertByEquiv_symm_apply_fst_coe [IsTrans α r] (hr : ∀ a b c, r a c → r a b ∨ r b c)
    (p : {p : List (List α) × ℕ //
      p.1.IsTableauRowsBy r ∧ (p.1.getD (p.2 + 1) []).length < (p.1.getD p.2 []).length}) :
    (((rowInsertByEquiv hr).symm p).1 : List (List α)) =
      (reverseRowInsertBy r p.val.2 p.val.1).1 := (rfl)

/-- The letter of `(rowInsertByEquiv hr).symm p` is the letter returned by reverse insertion. -/
theorem some_rowInsertByEquiv_symm_apply_snd [IsTrans α r] (hr : ∀ a b c, r a c → r a b ∨ r b c)
    (p : {p : List (List α) × ℕ //
      p.1.IsTableauRowsBy r ∧ (p.1.getD (p.2 + 1) []).length < (p.1.getD p.2 []).length}) :
    some ((rowInsertByEquiv hr).symm p).2 = (reverseRowInsertBy r p.val.2 p.val.1).2 := by
  simp [rowInsertByEquiv]

end TauCeti
