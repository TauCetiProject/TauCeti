/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Words.Plactic
public import TauCeti.Combinatorics.Young.RobinsonSchensted
import Mathlib.Order.UpperLower.Basic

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

Knuth equivalent words have the same insertion tableau
(`List.KnuthEquiv.robinsonSchensted_fst_eq`): for the two sides of a Knuth relation, insertion into
a weakly increasing row gives the same row, and the words of bumped letters are equal or again
related by a Knuth relation. Hence:

* two words are Knuth equivalent exactly when they have the same insertion tableau
  (`TauCeti.knuthEquiv_iff_robinsonSchensted_fst_eq`), and every Knuth class contains the reading
  word of exactly one tableau (`TauCeti.existsUnique_isTableauRows_knuthEquiv`);
* the plactic monoid is in bijection with tableaux (`TauCeti.Plactic.equivTableauRows`), and the
  product of two tableaux is obtained by inserting the reading word of the second into the first
  (`TauCeti.Plactic.coe_equivTableauRows_mul`);
* the insertion tableau of the letters of a word less than `k` is the part of its insertion tableau
  with entries less than `k` (`TauCeti.robinsonSchensted_filter_lt_fst`), and likewise for the
  letters in any lower set (`TauCeti.robinsonSchensted_filter_fst`).

## Main definitions

* `List.rowsKnuthReadingWord`: the Knuth reading word of a list of rows.
* `TauCeti.Plactic.equivTableauRows`: the bijection from the plactic monoid onto tableaux.

## References

* D. E. Knuth, *Permutations, matrices, and generalized Young tableaux*, Pacific J. Math. 34 (1970),
  for the characterization of Knuth equivalence by insertion tableaux.
* A. Lascoux, M.-P. Schützenberger, *Le monoïde plaxique*, Quad. Ric. Sci. 109 (1981).
* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Section 2.1.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999),
  Appendix 1, Theorems A1.1.4 and A1.1.6, Lemmas A1.1.8 and A1.1.10, and the proof of
  Corollary A1.1.12.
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
  `List.KnuthEquiv.robinsonSchensted_fst_eq` is the other implication of
  `EnumerativeCombinatorics.knuthEquiv_iff_insertWord_eq`, which is about words with distinct
  letters. It has another proof here, because the one there uses Greene's theorem.
  `List.IsTableauRows.knuthEquiv_rowsKnuthReadingWord_iff` and
  `TauCeti.existsUnique_isTableauRows_knuthEquiv` correspond to
  `EnumerativeCombinatorics.knuthEquiv_iff_rsk_fst_eq_ssytRows` and
  `EnumerativeCombinatorics.existsUnique_knuthEquiv_readingWord` in
  `EnumerativeCombinatorics/YoungTableau/Knuth/KnuthReadingWord.lean`, which are about permutations.
  `TauCeti.robinsonSchensted_filter_lt_fst` follows `EnumerativeCombinatorics.insertWord_filter_lt`
  in `EnumerativeCombinatorics/YoungTableau/Knuth/KnuthEquivalence.lean`, again for words with
  distinct letters, with `List.rowsKnuthReadingWord_map_filter` and
  `List.rowsKnuthReadingWord_filter_not_isEmpty` in the place of
  `EnumerativeCombinatorics.readingWord_restrictRows` of
  `EnumerativeCombinatorics/YoungTableau/RowColumnInsertion.lean`.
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

/-- A relation holds from each letter of the reading word to all later ones exactly when it holds
from each entry of a row to the later entries of that row, and from the entries of each row to those
of the higher rows. -/
theorem pairwise_rowsKnuthReadingWord {R : α → α → Prop} {rows : List (List α)} :
    rows.rowsKnuthReadingWord.Pairwise R ↔ (∀ row ∈ rows, row.Pairwise R) ∧
      rows.Pairwise fun upper lower => ∀ a ∈ lower, ∀ b ∈ upper, R a b := by
  simp [rowsKnuthReadingWord_def, pairwise_flatten, pairwise_reverse]

/-- Reading words commute with relabelling the entries. -/
@[simp]
theorem rowsKnuthReadingWord_map (f : α → β) (rows : List (List α)) :
    rowsKnuthReadingWord (rows.map (map f)) = rows.rowsKnuthReadingWord.map f := by
  simp [rowsKnuthReadingWord_def]

/-- Reading words commute with keeping only the entries that satisfy `p`. -/
@[simp]
theorem rowsKnuthReadingWord_map_filter (p : α → Bool) (rows : List (List α)) :
    rowsKnuthReadingWord (rows.map (filter p)) = rows.rowsKnuthReadingWord.filter p := by
  simp [rowsKnuthReadingWord_def, filter_flatten]

/-- Dropping the empty rows does not change the reading word. -/
@[simp]
theorem rowsKnuthReadingWord_filter_not_isEmpty (rows : List (List α)) :
    rowsKnuthReadingWord (rows.filter (!·.isEmpty)) = rows.rowsKnuthReadingWord := by
  simp [rowsKnuthReadingWord_def, ← filter_reverse, flatten_filter_not_isEmpty]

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

/-! ### Knuth equivalent words have the same insertion tableau -/

/-- Insert the letters of a word one after another into a single row by `TauCeti.rowBump`. The
second component is the word of the bumped letters, in the order in which they are bumped. -/
private def rowBumpWord : List α → List α → List α × List α
  | [], row => (row, [])
  | x :: w, row => ((rowBumpWord w (rowBump x row).1).1,
      (rowBump x row).2.toList ++ (rowBumpWord w (rowBump x row).1).2)

/-- Inserting a word into a tableau inserts it into the first row, and then inserts the word of
bumped letters into the remaining rows. -/
private theorem foldl_rowInsert_cons (w row : List α) (rows : List (List α)) :
    w.foldl (fun T x => rowInsert x T) (row :: rows) =
      (rowBumpWord w row).1 :: (rowBumpWord w row).2.foldl (fun T x => rowInsert x T) rows := by
  induction w generalizing row rows with
  | nil => simp [rowBumpWord]
  | cons x w ih => simp [rowBumpWord, rowInsert_cons, ih]

/-- A function on words that takes the same value on the two sides of each Knuth relation between
words of three letters. -/
private structure RespectsKnuth {β : Type*} (F : List α → β) : Prop where
  /-- The relation `x z y ≡ z x y` for `x ≤ y < z`. -/
  xzy {x y z : α} : x ≤ y → y < z → F [x, z, y] = F [z, x, y]
  /-- The relation `y x z ≡ y z x` for `x < y ≤ z`. -/
  yxz {x y z : α} : x < y → y ≤ z → F [y, x, z] = F [y, z, x]

/-- For `x ≤ y < z`, inserting `x z y` or `z x y` into a weakly increasing row gives the same row,
and a function `F` that respects the Knuth relations takes the same value on the two words of bumped
letters: they are equal or related by a Knuth relation. -/
private theorem rowBumpWord_xzy {β : Type*} {F : List α → β} (hF : RespectsKnuth F) {x y z : α}
    {row : List α} (hrow : row.SortedLE) (hxy : x ≤ y) (hyz : y < z) :
    (rowBumpWord [x, z, y] row).1 = (rowBumpWord [z, x, y] row).1 ∧
      F (rowBumpWord [x, z, y] row).2 = F (rowBumpWord [z, x, y] row).2 := by
  have hxz := hxy.trans_lt hyz
  simp only [rowBumpWord]
  induction row with
  | nil => simp [hxy, hxz.le, hyz, hxz]
  | cons a row ih =>
    obtain ⟨ha, hrow⟩ := sortedLE_cons.mp hrow
    rcases le_or_gt a x with hax | hxa
    · simpa [hax, hax.trans hxy, hax.trans hxz.le] using ih hrow
    rcases le_or_gt a z with haz | hza
    · -- `x` bumps `a`, and `z`, `y` go into the rest of the row, where `y` bumps `c ≤ z`.
      obtain ⟨c, hc, hcz⟩ := exists_rowBump_snd_eq_some_le_of_lt hyz row
      cases hd : (rowBump z row).2 with
      | none => simp [hxa, haz, hxy, hxz.le, hc, hd]
      | some d =>
        have hac : a ≤ c := by
          have h := sortedLE_rowBump z (sortedLE_cons.mpr ⟨ha, hrow⟩)
          rw [rowBump_cons_of_le row haz, sortedLE_cons] at h
          exact h.1 c (mem_of_rowBump_snd_eq_some hc)
        simpa [hxa, haz, hxy, hxz.le, hc, hd] using
          hF.xzy hac (hcz.trans_lt (lt_of_rowBump_snd_eq_some hd))
    · -- `x` and `z` compete for the first place, and all later entries are greater than `z`.
      cases row with
      | nil => simp [hxa, hza, hxz, hxy, hxz.le, hyz]
      | cons e row =>
        have hae := ha e mem_cons_self
        have hze := hza.trans_le hae
        simpa [hxa, hza, hxz, hxy, hxz.le, hyz, hze, hyz.trans hze] using
          (hF.yxz hza hae).symm

/-- For `x < y ≤ z`, inserting `y x z` or `y z x` into a weakly increasing row gives the same row,
and a function `F` that respects the Knuth relations takes the same value on the two words of bumped
letters: they are equal or related by a Knuth relation. -/
private theorem rowBumpWord_yxz {β : Type*} {F : List α → β} (hF : RespectsKnuth F) {x y z : α}
    {row : List α} (hrow : row.SortedLE) (hxy : x < y) (hyz : y ≤ z) :
    (rowBumpWord [y, x, z] row).1 = (rowBumpWord [y, z, x] row).1 ∧
      F (rowBumpWord [y, x, z] row).2 = F (rowBumpWord [y, z, x] row).2 := by
  have hxz := hxy.trans_le hyz
  simp only [rowBumpWord]
  induction row with
  | nil => simp [hxy, hxz.le, hyz]
  | cons a row ih =>
    obtain ⟨ha, hrow⟩ := sortedLE_cons.mp hrow
    rcases le_or_gt a x with hax | hxa
    · simpa [hax, hax.trans hxy.le, hax.trans hxz.le] using ih hrow
    rcases le_or_gt a y with hay | hya
    · -- `x` bumps `a`, and `y`, `z` go into the rest of the row.
      cases hc : (rowBump z (rowBump y row).1).2 with
      | none => simp [hxa, hay, hay.trans hyz, hxz.le, hc]
      | some c =>
        cases hb : (rowBump y row).2 with
        | none => simp [rowBump_snd_eq_none_of_le hyz hb] at hc
        | some b =>
          simpa [hxa, hay, hay.trans hyz, hxz.le, hc, hb] using
            hF.yxz (hay.trans_lt (lt_of_rowBump_snd_eq_some hb))
              (rowBump_bumped_le_of_le hrow hyz hb hc)
    · -- `y` bumps `a` and `x` bumps `y`, both in the first place.
      cases hc : (rowBump z row).2 with
      | none => simp [hya, hxy, hyz, hxz.le, hc]
      | some c =>
        simpa [hya, hxy, hyz, hxz.le, hc] using
          hF.yxz hya (ha c (mem_of_rowBump_snd_eq_some hc))

/-- Inserting the two sides of a Knuth relation into a list of weakly increasing rows gives the
same result. -/
private theorem respectsKnuth_foldl_rowInsert {rows : List (List α)}
    (h : ∀ row ∈ rows, row.SortedLE) :
    RespectsKnuth fun w : List α => w.foldl (fun T x => rowInsert x T) rows := by
  induction rows with
  | nil =>
    refine ⟨fun hxy hyz => ?_, fun hxy hyz => ?_⟩
    · have hxz := hxy.trans_lt hyz
      simp [rowInsert_cons, hxy, hyz, hxz, hxz.le]
    · simp [rowInsert_cons, hxy, hyz, (hxy.trans_le hyz).le]
  | cons row rows ih =>
    obtain ⟨hrow, hrows⟩ := forall_mem_cons.mp h
    refine ⟨fun hxy hyz => ?_, fun hxy hyz => ?_⟩
    · simpa only [foldl_rowInsert_cons, cons.injEq] using rowBumpWord_xzy (ih hrows) hrow hxy hyz
    · simpa only [foldl_rowInsert_cons, cons.injEq] using rowBumpWord_yxz (ih hrows) hrow hxy hyz

/-- **Knuth equivalent words have the same insertion tableau.** -/
theorem _root_.List.KnuthEquiv.robinsonSchensted_fst_eq {u v : List α} (h : KnuthEquiv u v) :
    (robinsonSchensted u).1 = (robinsonSchensted v).1 := by
  refine Relation.eqvGen_le (r' := InvImage Eq fun w : List α => (robinsonSchensted w).1)
    (fun u v h => ?_) _ _ (knuthEquiv_iff_eqvGen.mp h)
  have key (p : List α) :=
    respectsKnuth_foldl_rowInsert (isTableauRows_robinsonSchensted_fst p).sortedLE
  cases h with
  | xzy p q hxy hyz => simp only [InvImage, robinsonSchensted_append_fst, (key p).xzy hxy hyz]
  | yxz p q hxy hyz => simp only [InvImage, robinsonSchensted_append_fst, (key p).yxz hxy hyz]

/-- **Two words are Knuth equivalent exactly when they have the same insertion tableau.** -/
theorem knuthEquiv_iff_robinsonSchensted_fst_eq {u v : List α} :
    KnuthEquiv u v ↔ (robinsonSchensted u).1 = (robinsonSchensted v).1 :=
  ⟨KnuthEquiv.robinsonSchensted_fst_eq, knuthEquiv_of_robinsonSchensted_fst_eq⟩

/-- **The Knuth class of a tableau**: a word is Knuth equivalent to the reading word of a tableau
exactly when that tableau is its insertion tableau. -/
theorem _root_.List.IsTableauRows.knuthEquiv_rowsKnuthReadingWord_iff {rows : List (List α)}
    (h : rows.IsTableauRows) {w : List α} :
    KnuthEquiv w rows.rowsKnuthReadingWord ↔ (robinsonSchensted w).1 = rows := by
  rw [knuthEquiv_iff_robinsonSchensted_fst_eq, h.robinsonSchensted_rowsKnuthReadingWord]

/-- **Every Knuth class contains the reading word of exactly one tableau.** -/
theorem existsUnique_isTableauRows_knuthEquiv (w : List α) :
    ∃! rows : List (List α), rows.IsTableauRows ∧ KnuthEquiv w rows.rowsKnuthReadingWord :=
  ⟨(robinsonSchensted w).1, ⟨isTableauRows_robinsonSchensted_fst w,
    knuthEquiv_rowsKnuthReadingWord_robinsonSchensted w⟩,
    fun _ h => (h.1.knuthEquiv_rowsKnuthReadingWord_iff.mp h.2).symm⟩

/-- **Insertion of the letters in a lower set**: the insertion tableau of the letters of `w` in a
lower set consists of the entries of the insertion tableau of `w` in this set, with empty rows
dropped. -/
theorem robinsonSchensted_filter_fst {p : α → Bool} (hp : IsLowerSet {a | p a}) (w : List α) :
    (robinsonSchensted (w.filter p)).1 =
      ((robinsonSchensted w).1.map (List.filter p)).filter (!·.isEmpty) := by
  rw [← ((isTableauRows_robinsonSchensted_fst w).filter hp).knuthEquiv_rowsKnuthReadingWord_iff,
    rowsKnuthReadingWord_filter_not_isEmpty, rowsKnuthReadingWord_map_filter]
  exact (knuthEquiv_rowsKnuthReadingWord_robinsonSchensted w).filter hp.ordConnected

/-- **Insertion of the small letters**: the insertion tableau of the letters of `w` less than `k`
consists of the entries of the insertion tableau of `w` less than `k`, with empty rows dropped. -/
theorem robinsonSchensted_filter_lt_fst (w : List α) (k : α) :
    (robinsonSchensted (w.filter (· < k))).1 =
      ((robinsonSchensted w).1.map (List.filter (· < k))).filter (!·.isEmpty) :=
  robinsonSchensted_filter_fst
    (by simpa only [decide_eq_true_eq, Set.Iio_def] using IsLowerSet.Iio k) w

/-! ### The plactic monoid and tableaux -/

/-- **The plactic monoid is in bijection with tableaux**: the class of a word goes to its insertion
tableau, and a tableau comes from the class of its reading word. -/
def Plactic.equivTableauRows : Plactic α ≃ {rows : List (List α) // rows.IsTableauRows} :=
  -- `PresentedMonoid` is by definition the quotient by the congruence `knuthCon`, which is the
  -- kernel of the map from words to their insertion tableaux.
  (Quotient.congrRight (r := (knuthCon α).toSetoid) fun _ _ =>
      knuthCon_iff.trans <| knuthEquiv_iff_robinsonSchensted_fst_eq.trans
        (by rw [Setoid.ker_def, Subtype.mk.injEq])).trans
    (Setoid.quotientKerEquivOfRightInverse
      (fun w : FreeMonoid α =>
        ⟨(robinsonSchensted w.toList).1, isTableauRows_robinsonSchensted_fst w.toList⟩)
      (fun T => FreeMonoid.ofList T.val.rowsKnuthReadingWord)
      fun T => Subtype.ext T.property.robinsonSchensted_rowsKnuthReadingWord)

/-- The tableau of the class of a word is its insertion tableau. -/
@[simp]
theorem Plactic.coe_equivTableauRows_mk (w : FreeMonoid α) :
    (Plactic.equivTableauRows (PresentedMonoid.mk _ w) : List (List α)) =
      (robinsonSchensted w.toList).1 := (rfl)

/-- The element of the plactic monoid with a given tableau is the class of its reading word. -/
theorem Plactic.equivTableauRows_symm_apply
    (T : {rows : List (List α) // rows.IsTableauRows}) :
    Plactic.equivTableauRows.symm T =
      PresentedMonoid.mk _ (FreeMonoid.ofList T.val.rowsKnuthReadingWord) := (rfl)

/-- The unit of the plactic monoid corresponds to the empty tableau. -/
@[simp]
theorem Plactic.coe_equivTableauRows_one :
    (Plactic.equivTableauRows (1 : Plactic α) : List (List α)) = [] := by
  rw [← map_one (PresentedMonoid.mk _), Plactic.coe_equivTableauRows_mk]
  simp

/-- Multiplying by the class of a word on the right in the plactic monoid inserts the letters of the
word one after another into the tableau. -/
@[simp]
theorem Plactic.coe_equivTableauRows_mul_mk (a : Plactic α) (w : FreeMonoid α) :
    (Plactic.equivTableauRows (a * PresentedMonoid.mk _ w) : List (List α)) =
      w.toList.foldl (fun T x => rowInsert x T) (Plactic.equivTableauRows a) := by
  refine PresentedMonoid.inductionOn a fun u => ?_
  simp [← map_mul, robinsonSchensted_append_fst]

/-- **The product of tableaux**: the tableau of a product in the plactic monoid is obtained by
inserting the reading word of the second tableau into the first. -/
theorem Plactic.coe_equivTableauRows_mul (a b : Plactic α) :
    (Plactic.equivTableauRows (a * b) : List (List α)) =
      (Plactic.equivTableauRows b).val.rowsKnuthReadingWord.foldl (fun T x => rowInsert x T)
        (Plactic.equivTableauRows a) := by
  conv_lhs => rw [← Plactic.equivTableauRows.symm_apply_apply b,
    Plactic.equivTableauRows_symm_apply, Plactic.coe_equivTableauRows_mul_mk,
    FreeMonoid.toList_ofList]

/-- The generator of the plactic monoid given by a letter corresponds to the tableau with that
letter in its only cell. -/
@[simp]
theorem Plactic.coe_equivTableauRows_of (x : α) :
    (Plactic.equivTableauRows (PresentedMonoid.of _ x : Plactic α) : List (List α)) = [[x]] := by
  rw [PresentedMonoid.of, Plactic.coe_equivTableauRows_mk, FreeMonoid.toList_of]
  simpa using robinsonSchensted_append_fst [] [x]

/-- **Row insertion is multiplication by a generator**: multiplying by a letter on the right in the
plactic monoid inserts the letter into the tableau. -/
@[simp]
theorem Plactic.coe_equivTableauRows_mul_of (a : Plactic α) (x : α) :
    (Plactic.equivTableauRows (a * PresentedMonoid.of _ x) : List (List α)) =
      rowInsert x (Plactic.equivTableauRows a) := by
  simp [PresentedMonoid.of]

end TauCeti
