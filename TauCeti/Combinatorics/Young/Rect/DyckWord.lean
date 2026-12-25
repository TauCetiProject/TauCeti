/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Catalan.Narayana
public import TauCeti.Combinatorics.Young.Rect.Basic
public import TauCeti.Combinatorics.Young.StandardTableau.Descent
public import TauCeti.Combinatorics.Young.StandardTableau.LatticeWord
import TauCeti.Combinatorics.Enumerative.TransitionCount
import TauCeti.Data.List.FindIdx

/-!
# Standard Young tableaux with two rows of equal length as Dyck words

Let `T` be a standard Young tableau of shape `YoungDiagram.rect 2 n`, labelled by
`0, …, 2 n - 1`. Reading the labels in increasing order and recording an up step `U` for a label in
the top row and a down step `D` for a label in the bottom row gives a Dyck word of semilength `n`,
and every Dyck word of semilength `n` comes from exactly one such tableau. In terms of the word, the
`j`-th `U` is at the position given by the label of the cell `(0, j)`, and the `j`-th `D` at that of
the cell `(1, j)`. The peaks `U D` of the word are the descents of the tableau: the labels `k` in
the top row for which `k + 1` is in the bottom row.

The word is the row word of `T`, with `U` for the letter `0` and `D` for the letter `1`; for words
in these two letters, being a lattice word is the prefix condition of a Dyck word. The analogous
equivalence for planar matchings is `TauCeti.PlanarMatching.dyckWordEquiv`.

## Main definitions

* `TauCeti.StandardYoungTableau.twoRowSteps`: the list of steps of a tableau of shape `(n, n)`.
* `TauCeti.StandardYoungTableau.toDyckWord`: the Dyck word with these steps.
* `TauCeti.StandardYoungTableau.dyckWordEquiv`: the equivalence between the standard tableaux of
  shape `(n, n)` and the Dyck words of semilength `n`.

## Main results

* `TauCeti.StandardYoungTableau.dyckWordEquiv_symm_apply_val`: the labels of the tableau of a Dyck
  word are the positions of its up and down steps.
* `TauCeti.StandardYoungTableau.mem_descents_iff_getElem?_twoRowSteps`: the descents of the tableau
  are the positions of the peaks of the word.
* `TauCeti.StandardYoungTableau.numPeaks_toDyckWord`,
  `TauCeti.StandardYoungTableau.numPeaks_toDyckWord_eq_card_top_to_bottom`: the number of peaks of
  the word is the number of descents of the tableau, that is, of changes from the top row to the
  bottom row.

## References

* R. P. Stanley, *Catalan Numbers*, Cambridge University Press, 2015, item 168, p. 44.
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, Cambridge University Press, 1999,
  Proposition 7.10.3 (c)–(d), for standard tableaux of any shape as ballot sequences.
-/

public section

namespace TauCeti.StandardYoungTableau

open DyckStep List YoungTableau

variable {n : ℕ}

/-- The steps of a standard tableau with two rows of length `n`: for the labels in increasing
order, `U` when the label is in the top row and `D` when it is in the bottom row. -/
def twoRowSteps (T : StandardYoungTableau (YoungDiagram.rect 2 n)) : List DyckStep :=
  ofFn fun k => if rowIndex T.toTableau k = 0 then U else D

/-- The steps of a two-row tableau list the rows of its labels, as `U` for the top row and `D` for
the bottom row. -/
theorem twoRowSteps_def (T : StandardYoungTableau (YoungDiagram.rect 2 n)) :
    T.twoRowSteps = ofFn fun k => if rowIndex T.toTableau k = 0 then U else D := (rfl)

/-- The steps of a two-row tableau are the letters of its row word, with `U` for `0` and `D` for the
other letter `1`. -/
theorem twoRowSteps_eq_map_rowWord (T : StandardYoungTableau (YoungDiagram.rect 2 n)) :
    T.twoRowSteps = T.rowWord.map fun i => if i = 0 then U else D := by
  rw [twoRowSteps_def, rowWord_def, map_ofFn, Function.comp_def]

/-- There is one step for each of the `2 * n` labels. -/
@[simp]
theorem length_twoRowSteps (T : StandardYoungTableau (YoungDiagram.rect 2 n)) :
    T.twoRowSteps.length = 2 * n := by
  simp [twoRowSteps_def]

/-- The step at position `k` records the row of the label `k`. -/
@[simp]
theorem getElem_twoRowSteps (T : StandardYoungTableau (YoungDiagram.rect 2 n)) (k : ℕ)
    (hk : k < T.twoRowSteps.length) :
    T.twoRowSteps[k] = if rowIndex T.toTableau ⟨k, by simpa using hk⟩ = 0 then U else D := by
  simp [twoRowSteps_def]

/-- A label of a two-row tableau is in row `0` or in row `1`. -/
private theorem rowIndex_lt_two (T : StandardYoungTableau (YoungDiagram.rect 2 n))
    (k : Fin (YoungDiagram.rect 2 n).card) : rowIndex T.toTableau k < 2 :=
  (YoungDiagram.mem_rect.mp (rowIndex_colIndex_mem T.toTableau k)).1

/-! ### Dyck steps as rows -/

/-- The row recorded by a step: `0` for `U` and `1` for `D`. -/
private def stepRow : DyckStep → ℕ
  | U => 0
  | D => 1

private theorem stepRow_injective : Function.Injective stepRow := by
  rintro (_ | _) (_ | _) h <;> simp_all [stepRow]

private theorem stepRow_ite {i : ℕ} (hi : i < 2) : stepRow (if i = 0 then U else D) = i := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · simp [stepRow]
  · simp [stepRow]

private theorem map_stepRow_twoRowSteps (T : StandardYoungTableau (YoungDiagram.rect 2 n)) :
    T.twoRowSteps.map stepRow = T.rowWord := by
  rw [twoRowSteps_def, rowWord_def, map_ofFn, Function.comp_def]
  simp only [stepRow_ite (T.rowIndex_lt_two _)]

private theorem count_map_stepRow (l : List DyckStep) (i : ℕ) :
    (l.map stepRow).count i = if i = 0 then l.count U else if i = 1 then l.count D else 0 := by
  rcases i with _ | _ | i
  · simpa [stepRow] using count_map_of_injective l stepRow stepRow_injective U
  · simpa [stepRow] using count_map_of_injective l stepRow stepRow_injective D
  · refine count_eq_zero_of_not_mem fun h => ?_
    obtain ⟨_ | _, -, h⟩ := mem_map.mp h <;> simp [stepRow] at h

/-- A list of steps corresponds to a lattice word exactly when each of its prefixes has at least as
many `U` as `D`. -/
private theorem isLatticeWord_map_stepRow {l : List DyckStep} :
    (l.map stepRow).IsLatticeWord ↔ ∀ k, (l.take k).count D ≤ (l.take k).count U := by
  rw [isLatticeWord_iff]
  refine ⟨fun h k => ?_, fun h q hq i => ?_⟩
  · simpa only [count_map_stepRow, zero_add, one_ne_zero, ↓reduceIte] using
      h _ ((take_prefix k l).map stepRow) 0
  · rw [prefix_iff_eq_take.mp hq, ← map_take, count_map_stepRow, count_map_stepRow]
    have := h q.length
    grind

/-! ### The Dyck word of a two-row tableau -/

/-- A tableau with two rows of length `n` has `n` up steps. -/
@[simp]
theorem count_U_twoRowSteps (T : StandardYoungTableau (YoungDiagram.rect 2 n)) :
    T.twoRowSteps.count U = n := by
  simpa [← map_stepRow_twoRowSteps, count_map_stepRow] using T.count_rowWord 0

/-- A tableau with two rows of length `n` has `n` down steps. -/
@[simp]
theorem count_D_twoRowSteps (T : StandardYoungTableau (YoungDiagram.rect 2 n)) :
    T.twoRowSteps.count D = n := by
  simpa [← map_stepRow_twoRowSteps, count_map_stepRow] using T.count_rowWord 1

/-- The **Dyck word of a standard tableau of shape `(n, n)`**: its steps are `U` for the labels in
the top row and `D` for those in the bottom row, in increasing order of labels. -/
def toDyckWord (T : StandardYoungTableau (YoungDiagram.rect 2 n)) : DyckWord where
  toList := T.twoRowSteps
  count_U_eq_count_D := by rw [count_U_twoRowSteps, count_D_twoRowSteps]
  count_D_le_count_U := isLatticeWord_map_stepRow.mp <| by
    rw [map_stepRow_twoRowSteps]
    exact T.isLatticeWord_rowWord

/-- The letters of the Dyck word of a two-row tableau are its steps. -/
@[simp]
theorem toList_toDyckWord (T : StandardYoungTableau (YoungDiagram.rect 2 n)) :
    T.toDyckWord.toList = T.twoRowSteps := (rfl)

/-- The Dyck word of a tableau with two rows of length `n` has semilength `n`. -/
@[simp]
theorem semilength_toDyckWord (T : StandardYoungTableau (YoungDiagram.rect 2 n)) :
    T.toDyckWord.semilength = n := by
  rw [DyckWord.semilength, toList_toDyckWord, count_U_twoRowSteps]

/-- A standard tableau of shape `(n, n)` is determined by its Dyck word. -/
theorem toDyckWord_injective : Function.Injective (toDyckWord (n := n)) := fun T T' h =>
  rowWord_injective <| by
    rw [← map_stepRow_twoRowSteps, ← map_stepRow_twoRowSteps, ← toList_toDyckWord, h,
      toList_toDyckWord]

/-- Two standard tableaux of shape `(n, n)` are equal exactly when their Dyck words are. -/
@[simp]
theorem toDyckWord_inj {T T' : StandardYoungTableau (YoungDiagram.rect 2 n)} :
    T.toDyckWord = T'.toDyckWord ↔ T = T' :=
  toDyckWord_injective.eq_iff

private theorem exists_toDyckWord_eq (p : DyckWord) (hp : p.semilength = n) :
    ∃ T : StandardYoungTableau (YoungDiagram.rect 2 n), T.toDyckWord = p := by
  have hU : p.toList.count U = n := by rw [← hp, DyckWord.semilength]
  have hD : p.toList.count D = n := by rw [← DyckWord.semilength_eq_count_D, hp]
  obtain ⟨T, hT⟩ := (exists_rowWord_eq_iff (μ := YoungDiagram.rect 2 n) (p.toList.map stepRow)).mpr
    ⟨isLatticeWord_map_stepRow.mpr p.count_D_le_count_U, fun i => by
      rw [count_map_stepRow, hU, hD, YoungDiagram.rowLen_rect]
      grind⟩
  refine ⟨T, DyckWord.ext (stepRow_injective.list_map ?_)⟩
  rw [toList_toDyckWord, map_stepRow_twoRowSteps, hT]

/-- **Standard tableaux of shape `(n, n)` are Dyck words** (Stanley, *Catalan Numbers*, item 168):
recording the rows of the labels, with `U` for the top row and `D` for the bottom row, is an
equivalence between the standard tableaux with two rows of length `n` and the Dyck words of
semilength `n`. -/
noncomputable def dyckWordEquiv (n : ℕ) :
    StandardYoungTableau (YoungDiagram.rect 2 n) ≃ {p : DyckWord // p.semilength = n} :=
  Equiv.ofBijective (fun T => ⟨T.toDyckWord, T.semilength_toDyckWord⟩)
    ⟨fun _ _ h => toDyckWord_injective (congrArg Subtype.val h),
      fun p => (exists_toDyckWord_eq p.val p.property).imp fun _ h => Subtype.ext h⟩

/-- The equivalence with Dyck words sends a tableau to its Dyck word. -/
@[simp]
theorem coe_dyckWordEquiv_apply (T : StandardYoungTableau (YoungDiagram.rect 2 n)) :
    (dyckWordEquiv n T : DyckWord) = T.toDyckWord := (rfl)

/-- The tableau of a Dyck word has that Dyck word. -/
@[simp]
theorem toDyckWord_dyckWordEquiv_symm_apply (p : {p : DyckWord // p.semilength = n}) :
    ((dyckWordEquiv n).symm p).toDyckWord = p := by
  rw [← coe_dyckWordEquiv_apply, Equiv.apply_symm_apply]

/-- The steps of the tableau of a Dyck word are the letters of that word. -/
@[simp]
theorem twoRowSteps_dyckWordEquiv_symm_apply (p : {p : DyckWord // p.semilength = n}) :
    ((dyckWordEquiv n).symm p).twoRowSteps = p.val.toList := by
  rw [← toList_toDyckWord, toDyckWord_dyckWordEquiv_symm_apply]

/-! ### Labels as positions of steps -/

/-- The label of the cell `(0, j)` of a two-row tableau is the position of its `j`-th step `U`, and
that of the cell `(1, j)` is the position of its `j`-th step `D`, counting from `0`. -/
@[simp]
theorem idxOfNth_twoRowSteps (T : StandardYoungTableau (YoungDiagram.rect 2 n))
    (c : ↥(YoungDiagram.rect 2 n).cells) :
    T.twoRowSteps.idxOfNth (if c.val.1 = 0 then U else D) c.val.2 = T c := by
  rw [← idxOfNth_rowWord, ← map_stepRow_twoRowSteps, ← idxOfNth_map_of_injective stepRow_injective,
    stepRow_ite (YoungDiagram.mem_rect.mp c.property).1]

/-- In the tableau of a Dyck word `p`, the label of the cell `(0, j)` is the position of the `j`-th
`U` of `p`, and that of the cell `(1, j)` is the position of the `j`-th `D`, counting from `0`. -/
@[simp]
theorem dyckWordEquiv_symm_apply_val (p : {p : DyckWord // p.semilength = n})
    (c : ↥(YoungDiagram.rect 2 n).cells) :
    ((dyckWordEquiv n).symm p c : ℕ) =
      p.val.toList.idxOfNth (if c.val.1 = 0 then U else D) c.val.2 := by
  rw [← idxOfNth_twoRowSteps, twoRowSteps_dyckWordEquiv_symm_apply]

/-! ### Peaks as descents -/

/-- The descents of a two-row tableau are the changes of row from top to bottom: the labels `k` in
the top row for which `k + 1` is a label in the bottom row. -/
theorem mem_descents_rect_two_iff {T : StandardYoungTableau (YoungDiagram.rect 2 n)} {k : ℕ} :
    k ∈ T.descents ↔ ∃ h : k + 1 < (YoungDiagram.rect 2 n).card,
      rowIndex T.toTableau ⟨k, by omega⟩ = 0 ∧ rowIndex T.toTableau ⟨k + 1, h⟩ = 1 := by
  rw [mem_descents]
  refine exists_congr fun h => ?_
  have := T.rowIndex_lt_two ⟨k + 1, h⟩
  omega

/-- A label `k` is a descent of a two-row tableau exactly when its steps have a peak `U D` at the
positions `k` and `k + 1`. -/
theorem mem_descents_iff_getElem?_twoRowSteps
    {T : StandardYoungTableau (YoungDiagram.rect 2 n)} {k : ℕ} :
    k ∈ T.descents ↔ T.twoRowSteps[k]? = some U ∧ T.twoRowSteps[k + 1]? = some D := by
  rw [mem_descents_rect_two_iff]
  simp only [getElem?_eq_some_iff, getElem_twoRowSteps, length_twoRowSteps,
    YoungDiagram.card_rect, ite_eq_left_iff, ite_eq_right_iff, reduceCtorEq, imp_false, not_not]
  constructor
  · rintro ⟨h, h₀, h₁⟩
    exact ⟨⟨by omega, h₀⟩, h, by omega⟩
  · rintro ⟨⟨_, h₀⟩, h, h₁⟩
    have := T.rowIndex_lt_two ⟨k + 1, by simpa using h⟩
    exact ⟨h, h₀, by omega⟩

/-- **Peaks are descents.** The number of peaks `U D` of the Dyck word of a standard tableau of
shape `(n, n)` is the number of descents of the tableau. -/
@[simp]
theorem numPeaks_toDyckWord (T : StandardYoungTableau (YoungDiagram.rect 2 n)) :
    T.toDyckWord.numPeaks = T.descents.card := by
  have hlt {k : ℕ} (hk : k ∈ T.descents) : k + 1 < 2 * n := by
    simpa only [YoungDiagram.card_rect] using (mem_descents.mp hk).1
  rw [DyckWord.numPeaks_eq_count_consecutivePairs, toList_toDyckWord]
  rcases n with _ | n
  · have hsteps : T.twoRowSteps = [] := eq_nil_of_length_eq_zero (by simp)
    have hdesc : T.descents = ∅ := Finset.eq_empty_of_forall_notMem fun k hk => by
      have := hlt hk
      omega
    simp [hsteps, hdesc]
  · rw [← transitionCount_getD U U D (2 * n + 1) _ (by rw [length_twoRowSteps, mul_add_one]),
      transitionCount_eq_card_filter]
    have hiff {k : ℕ} (hk : k + 1 < 2 * (n + 1)) : k ∈ T.descents ↔
        T.twoRowSteps.getD k U = U ∧ T.twoRowSteps.getD (k + 1) U = D := by
      have h₁ : k + 1 < T.twoRowSteps.length := by rwa [length_twoRowSteps]
      rw [mem_descents_iff_getElem?_twoRowSteps, getD_eq_getElem _ _ h₁,
        getD_eq_getElem _ _ (Nat.lt_of_succ_lt h₁), getElem?_eq_getElem h₁,
        getElem?_eq_getElem (Nat.lt_of_succ_lt h₁), Option.some_inj, Option.some_inj]
    refine Finset.card_bij (fun k _ => k.val) (fun k hk => ?_) (fun _ _ _ _ h => Fin.ext h)
      fun k hk => ⟨⟨k, by have := hlt hk; omega⟩, ?_, rfl⟩
    · exact (hiff (by omega)).mpr (by simpa using hk)
    · simpa using (hiff (hlt hk)).mp hk

/-- The number of peaks of the Dyck word of a standard tableau of shape `(n, n)` is the number of
labels `k` in the top row for which `k + 1` is a label in the bottom row. -/
theorem numPeaks_toDyckWord_eq_card_top_to_bottom
    (T : StandardYoungTableau (YoungDiagram.rect 2 n)) :
    T.toDyckWord.numPeaks = Nat.card {k : Fin (YoungDiagram.rect 2 n).card //
      ∃ h : k.val + 1 < (YoungDiagram.rect 2 n).card,
        rowIndex T.toTableau k = 0 ∧ rowIndex T.toTableau ⟨k + 1, h⟩ = 1} := by
  rw [numPeaks_toDyckWord, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr
    { toFun k := ⟨⟨k, by have := (mem_descents.mp k.property).1; omega⟩,
        mem_descents_rect_two_iff.mp k.property⟩
      invFun k := ⟨k.val, mem_descents_rect_two_iff.mpr k.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }

end TauCeti.StandardYoungTableau
