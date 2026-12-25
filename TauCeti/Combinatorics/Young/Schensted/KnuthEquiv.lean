/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Words.Plactic
public import TauCeti.Combinatorics.Young.RobinsonSchensted

/-!
# Reading words of tableaux and Knuth equivalence

The **Knuth reading word** of a tableau, given by its list of rows from top to bottom, reads the
rows from the bottom row up, each from left to right. This is the opposite order to that of
`TauCeti.SkewSemistandardYoungTableau.readingWord`. The Knuth reading word relates tableaux to words
in two ways:

* every word is Knuth equivalent to the reading word of its insertion tableau
  (`TauCeti.knuthEquiv_rowsKnuthReadingWord_robinsonSchensted`), because appending a letter to the
  reading word of a tableau is, up to Knuth equivalence, inserting it into the tableau
  (`TauCeti.knuthEquiv_rowsKnuthReadingWord_rowInsert`);
* inserting the reading word of a tableau gives back the tableau
  (`List.IsTableauRows.robinsonSchensted_rowsKnuthReadingWord`), so a tableau is determined by its
  reading word (`TauCeti.injOn_rowsKnuthReadingWord`).

In particular every Knuth class contains the reading word of a tableau, and two words with the same
insertion tableau are Knuth equivalent (`TauCeti.knuthEquiv_of_robinsonSchensted_fst_eq`).

## Main definitions

* `List.rowsKnuthReadingWord`: the Knuth reading word of a list of rows.

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Section 2.1.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999),
  Appendix 1, Lemmas A1.1.8 and A1.1.10.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. The reading word is
  `EnumerativeCombinatorics.readingWord` in `EnumerativeCombinatorics/Definitions.lean`. The proof
  that insertion is a sequence of Knuth moves adapts, from tableaux with distinct entries to
  tableaux with repeated entries, the following theorems of namespace `EnumerativeCombinatorics` in
  `EnumerativeCombinatorics/YoungTableau/GreeneTheorem.lean`: `knuthEquiv_cons_append_singleton`,
  `knuthEquiv_append_cons_cons`, `knuthEquiv_append_rowBump`, `knuthEquiv_readingWord_rowInsert` and
  `knuthEquiv_readingWord_insertWord`. `TauCeti.knuthEquiv_of_robinsonSchensted_fst_eq` follows
  `EnumerativeCombinatorics.knuthEquiv_iff_insertWord_eq` in
  `EnumerativeCombinatorics/YoungTableau/Knuth/KnuthEquivalence.lean`. With other proofs,
  `List.IsTableauRows.robinsonSchensted_rowsKnuthReadingWord` and
  `TauCeti.injOn_rowsKnuthReadingWord` correspond to
  `EnumerativeCombinatorics.insertWord_readingWord` and
  `EnumerativeCombinatorics.sigma_eq_of_readingWord_ssytRows_eq` in
  `EnumerativeCombinatorics/YoungTableau/Knuth/KnuthReadingWord.lean`.
-/

public section

namespace List

variable {α β : Type*}

/-- The **Knuth reading word** of a list of rows, listed from top to bottom: the rows from the
bottom row up, each from left to right. -/
def rowsKnuthReadingWord (rows : List (List α)) : List α :=
  rows.reverse.flatten

/-- Unfolds `List.rowsKnuthReadingWord`. -/
theorem rowsKnuthReadingWord_def (rows : List (List α)) :
    rows.rowsKnuthReadingWord = rows.reverse.flatten := (rfl)

/-- The reading word of the empty tableau is empty. -/
@[simp]
theorem rowsKnuthReadingWord_nil : rowsKnuthReadingWord ([] : List (List α)) = [] := (rfl)

/-- The first row is read last. -/
@[simp]
theorem rowsKnuthReadingWord_cons (row : List α) (rows : List (List α)) :
    rowsKnuthReadingWord (row :: rows) = rowsKnuthReadingWord rows ++ row := by
  simp [rowsKnuthReadingWord_def]

/-- Rows placed below others are read before them. -/
@[simp]
theorem rowsKnuthReadingWord_append (rows rows' : List (List α)) :
    rowsKnuthReadingWord (rows ++ rows') =
      rowsKnuthReadingWord rows' ++ rowsKnuthReadingWord rows := by
  simp [rowsKnuthReadingWord_def]

/-- The reading word has the entries of the rows as its letters. -/
theorem rowsKnuthReadingWord_perm_flatten (rows : List (List α)) :
    rows.rowsKnuthReadingWord.Perm rows.flatten :=
  (reverse_perm rows).flatten

/-- The letters of the reading word are the entries of the rows. -/
@[simp]
theorem mem_rowsKnuthReadingWord {a : α} {rows : List (List α)} :
    a ∈ rows.rowsKnuthReadingWord ↔ ∃ row ∈ rows, a ∈ row := by
  rw [rows.rowsKnuthReadingWord_perm_flatten.mem_iff, mem_flatten]

/-- Reading words commute with relabelling the entries. -/
@[simp]
theorem rowsKnuthReadingWord_map (f : α → β) (rows : List (List α)) :
    rowsKnuthReadingWord (rows.map (map f)) = rows.rowsKnuthReadingWord.map f := by
  simp [rowsKnuthReadingWord_def]

end List

namespace TauCeti

open List

variable {α : Type*} [LinearOrder α]

/-- A letter `x` smaller than the first letter `y` of a weakly increasing word `y :: row` moves
from the end of the word to the place after `y`, up to Knuth equivalence. -/
private theorem knuthEquiv_cons_append_singleton {x y : α} {row : List α}
    (hrow : (y :: row).SortedLE) (hxy : x < y) :
    KnuthEquiv (y :: (row ++ [x])) (y :: x :: row) := by
  induction row generalizing y with
  | nil => exact .refl _
  | cons z row ih =>
    obtain ⟨hy, hrow⟩ := sortedLE_cons.mp hrow
    have hyz : y ≤ z := hy z mem_cons_self
    exact ((ih hrow (hxy.trans_le hyz)).cons y).trans
      (KnuthMove.yxz [] row hxy hyz).knuthEquiv.symm

/-- A letter `y` greater than the last letter `x` of a weakly increasing word `row ++ [x]` moves
from the place before `x` to the front of the word, up to Knuth equivalence. -/
private theorem knuthEquiv_append_cons_cons {x y : α} {row : List α}
    (hrow : (row ++ [x]).SortedLE) (hxy : x < y) :
    KnuthEquiv (row ++ [y, x]) (y :: (row ++ [x])) := by
  induction row with
  | nil => exact .refl _
  | cons z row ih =>
    obtain ⟨hz, hrow⟩ := sortedLE_cons.mp hrow
    refine ((ih hrow).cons z).trans ?_
    -- The letter after `y` is the first letter of `row ++ [x]`.
    cases row with
    | nil => exact (KnuthMove.xzy [] [] (hz x (by simp)) hxy).knuthEquiv
    | cons a row =>
      have hax : a ≤ x := (sortedLE_cons.mp hrow).1 x (by simp)
      exact (KnuthMove.xzy [] (row ++ [x]) (hz a (by simp)) (hax.trans_lt hxy)).knuthEquiv

/-- **Row bumping by Knuth relations**: a weakly increasing row followed by the letter `x` is Knuth
equivalent to the letter bumped by `x`, if there is one, followed by the new row. -/
theorem knuthEquiv_append_rowBump (x : α) {row : List α} (hrow : row.SortedLE) :
    KnuthEquiv (row ++ [x]) ((rowBump x row).2.toList ++ (rowBump x row).1) := by
  cases hb : (rowBump x row).2 with
  | none => simp [rowBump_of_forall_le x row ((rowBump_snd_eq_none_iff x row).mp hb)]
  | some y =>
    obtain ⟨before, after, rfl, hout, hle, hxy⟩ :=
      (rowBump_eq_some_iff x y row _).mp (Prod.ext rfl hb)
    obtain ⟨hbefore, hafter, -⟩ := sortedLE_append.mp hrow
    have hbeforex : (before ++ [x]).SortedLE := by
      simpa only [concat_eq_append] using sortedLE_concat.mpr ⟨hle, hbefore⟩
    -- First `x` moves left to the place after `y`, then `y` moves left to the front.
    have h₁ : KnuthEquiv (before ++ y :: after ++ [x]) (before ++ y :: x :: after) := by
      simpa using (knuthEquiv_cons_append_singleton hafter hxy).append_left before
    have h₂ : KnuthEquiv (before ++ y :: x :: after) (y :: (before ++ x :: after)) := by
      simpa using (knuthEquiv_append_cons_cons hbeforex hxy).append_right after
    simpa [hout] using h₁.trans h₂

/-- **Row insertion by Knuth relations**: appending a letter `x` to the reading word of a tableau
gives a word Knuth equivalent to the reading word of the tableau with `x` inserted. Only weakly
increasing rows are needed. -/
theorem knuthEquiv_rowsKnuthReadingWord_rowInsert (x : α) {rows : List (List α)}
    (hrows : ∀ row ∈ rows, row.SortedLE) :
    KnuthEquiv (rows.rowsKnuthReadingWord ++ [x]) (rowInsert x rows).rowsKnuthReadingWord := by
  induction rows generalizing x with
  | nil => simp
  | cons row rows ih =>
    obtain ⟨hrow, hrows⟩ := forall_mem_cons.mp hrows
    have h := (knuthEquiv_append_rowBump x hrow).append_left rows.rowsKnuthReadingWord
    cases hb : (rowBump x row).2 with
    | none => simpa [rowInsert_cons_of_eq_none rows hb, hb] using h
    | some y =>
      -- First `x` bumps `y` out of `row`, then `y` is inserted into the remaining rows.
      have h₁ : KnuthEquiv (rows.rowsKnuthReadingWord ++ (row ++ [x]))
          (rows.rowsKnuthReadingWord ++ [y] ++ (rowBump x row).1) := by
        simpa [hb] using h
      have h₂ : KnuthEquiv (rows.rowsKnuthReadingWord ++ [y] ++ (rowBump x row).1)
          ((rowInsert y rows).rowsKnuthReadingWord ++ (rowBump x row).1) :=
        (ih y hrows).append_right _
      simpa [rowInsert_cons_of_eq_some rows hb] using h₁.trans h₂

/-- **Every word is Knuth equivalent to the reading word of its insertion tableau.** -/
theorem knuthEquiv_rowsKnuthReadingWord_robinsonSchensted (w : List α) :
    KnuthEquiv w (robinsonSchensted w).1.rowsKnuthReadingWord := by
  induction w using reverseRecOn with
  | nil => simp
  | append_singleton w x ih =>
    rw [robinsonSchensted_append_singleton]
    exact (ih.append_right [x]).trans (knuthEquiv_rowsKnuthReadingWord_rowInsert x
      (isTableauRows_robinsonSchensted_fst w).sortedLE)

/-- Two words with the same insertion tableau are Knuth equivalent. -/
theorem knuthEquiv_of_robinsonSchensted_fst_eq {u v : List α}
    (h : (robinsonSchensted u).1 = (robinsonSchensted v).1) : KnuthEquiv u v :=
  (knuthEquiv_rowsKnuthReadingWord_robinsonSchensted u).trans
    (h ▸ (knuthEquiv_rowsKnuthReadingWord_robinsonSchensted v).symm)

/-- **Inserting the reading word of a tableau gives back the tableau.** -/
theorem _root_.List.IsTableauRows.robinsonSchensted_rowsKnuthReadingWord {rows : List (List α)}
    (h : rows.IsTableauRows) : (robinsonSchensted rows.rowsKnuthReadingWord).1 = rows := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    rw [rowsKnuthReadingWord_cons, robinsonSchensted_append_fst, ih h.tail,
      h.foldl_rowInsert_eq_cons]

/-- **A tableau is determined by its reading word**, its shape included. -/
theorem injOn_rowsKnuthReadingWord :
    Set.InjOn rowsKnuthReadingWord {rows : List (List α) | rows.IsTableauRows} :=
  Set.LeftInvOn.injOn (f₁' := fun w => (robinsonSchensted w).1)
    fun _ h => IsTableauRows.robinsonSchensted_rowsKnuthReadingWord h

end TauCeti
