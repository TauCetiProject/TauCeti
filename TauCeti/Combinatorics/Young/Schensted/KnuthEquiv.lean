/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Words.Plactic
public import TauCeti.Combinatorics.Young.RobinsonSchensted
public import TauCeti.Combinatorics.Young.Schensted.DualRowInsertion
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

The insertion of a word into a row (`TauCeti.knuthEquiv_append_of_forall₂_lt`) gives the two-row
exchange (`TauCeti.knuthEquiv_two_row_exchange`), by which a letter moves from a row to the row
above it.

Dual row insertion, which bumps the first entry at least the inserted letter, is also a sequence of
Knuth relations when every row is strictly increasing, for the words that read the rows from top to
bottom, each from right to left: there the inserted letter is put in front of the word
(`TauCeti.knuthEquiv_reverse_rowsKnuthReadingWord_dualRowInsert`).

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
  letters in any lower set (`TauCeti.robinsonSchensted_filter_fst`);
* deleting all copies of the smallest letter of a word amounts, in its insertion tableau, to
  inserting the other entries of the first row into the lower rows
  (`TauCeti.robinsonSchensted_filter_gt_fst`).

Knuth equivalence of words of natural numbers also preserves the ballot condition of the
Littlewood--Richardson rule, which is imposed on the word read backwards
(`List.KnuthEquiv.isLatticeWord_reverse_iff`).

## Main definitions

* `List.rowsKnuthReadingWord`: the Knuth reading word of a list of rows.
* `TauCeti.Plactic.equivTableauRows`: the bijection from the plactic monoid onto tableaux.

## References

* D. E. Knuth, *Permutations, matrices, and generalized Young tableaux*, Pacific J. Math. 34 (1970),
  for the characterization of Knuth equivalence by insertion tableaux.
* A. Lascoux, M.-P. Schützenberger, *Le monoïde plaxique*, Quad. Ric. Sci. 109 (1981).
* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Section 2.1, and Appendix A.2 for
  the dual insertion, there in the form of column insertion.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999),
  Appendix 1, Theorems A1.1.4 and A1.1.6, Lemmas A1.1.8 and A1.1.10, the proof of
  Corollary A1.1.12, and p. 421 for the two-row exchange.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. The reading word is
  `EnumerativeCombinatorics.readingWord` in `EnumerativeCombinatorics/Definitions.lean`. The proof
  that insertion is a sequence of Knuth moves adapts, from tableaux with distinct entries to
  tableaux with repeated entries, the following theorems of namespace `EnumerativeCombinatorics` in
  `EnumerativeCombinatorics/YoungTableau/GreeneTheorem.lean`: `knuthEquiv_cons_append_singleton`,
  `knuthEquiv_append_cons_cons`, `knuthEquiv_append_rowBump`, `knuthEquiv_readingWord_rowInsert` and
  `knuthEquiv_readingWord_insertWord`. In this file the comparison that decides which entry is
  bumped is a parameter, so that the proof also covers dual row insertion.
  `TauCeti.knuthEquiv_two_row_exchange` is `EnumerativeCombinatorics.knuthEquiv_two_row_exchange` in
  `EnumerativeCombinatorics/YoungTableau/Knuth/TwoRowExchange.lean`, there for words with distinct
  letters. The insertion of a word into two rows on which that proof rests is
  `EnumerativeCombinatorics.foldl_rowInsert_two_rows`, and corresponds to
  `TauCeti.knuthEquiv_append_of_forall₂_lt`.
  `TauCeti.knuthEquiv_of_robinsonSchensted_fst_eq` follows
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

/-- **The ballot condition read from the right is invariant under Knuth equivalence**: if two words
of natural numbers are Knuth equivalent and one of them read backwards is a lattice word, then so is
the other read backwards. -/
theorem KnuthEquiv.isLatticeWord_reverse_iff {u v : List ℕ} (h : KnuthEquiv u v) :
    u.reverse.IsLatticeWord ↔ v.reverse.IsLatticeWord := by
  refine Relation.eqvGen_le (r' := InvImage (· ↔ ·) fun w : List ℕ => w.reverse.IsLatticeWord)
    (fun u v h => ?_) _ _ (knuthEquiv_iff_eqvGen.mp h)
  -- Read backwards, only the prefixes that end in one of the three exchanged letters matter.
  cases h with
  | @xzy u v x y z hxy hyz =>
    simp only [InvImage, reverse_append, reverse_cons, reverse_nil, nil_append, ← append_assoc]
    refine Perm.isLatticeWord_append_congr_left (by simp [perm_append_left_iff, Perm.swap]) ?_ _
    simp only [isLatticeWord_append_singleton, and_assoc, count_append, count_singleton, beq_iff_eq]
    refine and_congr_right fun hv => and_congr_right fun hy => ?_
    have hc := hv.count_succ_le
    obtain - | x := x <;> obtain - | y := y <;> obtain - | z := z <;> grind
  | @yxz u v x y z hxy hyz =>
    simp only [InvImage, reverse_append, reverse_cons, reverse_nil, nil_append, ← append_assoc]
    refine Perm.isLatticeWord_append_congr_left (by simp [perm_append_left_iff, Perm.swap]) ?_ _
    simp only [isLatticeWord_append_singleton, and_assoc, count_append, count_singleton, beq_iff_eq]
    refine and_congr_right fun hv => ?_
    have hc := hv.count_succ_le
    obtain - | x := x <;> obtain - | y := y <;> obtain - | z := z <;> grind

end List

namespace TauCeti

open List

variable {α : Type*}

/-! ### Insertion by Knuth relations -/

/-- What is needed of a relation `R` between words so that appending a letter to the reading word of
a list of rows is related by `R` to inserting it, when a letter `x` bumps the first `y` with
`r x y` and the entries of each row increase for the relation `s`. For `r = (<)` and `s = (≤)` this
holds for Knuth equivalence, and for `r = (≤)` and `s = (<)` it holds for Knuth equivalence of the
reversed words. -/
private structure RespectsBumping (r s : α → α → Prop) (R : List α → List α → Prop) : Prop where
  /-- A letter that bumps `y` also bumps the letters that follow `y` in a row. -/
  rel_of_rel_of_row {x y z : α} : r x y → s y z → r x z
  /-- A letter that is bumped by `x` is also bumped by the letters that precede `x` in a row. -/
  rel_of_row_of_rel {x y z : α} : s x y → r y z → r x z
  /-- Every word is related to itself. -/
  refl (u : List α) : R u u
  /-- The relation is transitive. -/
  trans {u v w : List α} : R u v → R v w → R u w
  /-- The relation is compatible with concatenation. -/
  append (p q : List α) {u v : List α} : R u v → R (p ++ u ++ q) (p ++ v ++ q)
  /-- A letter `x` that bumps `y` moves to the left of a letter `z` that follows `y` in a row. -/
  move_inserted {x y z : α} : r x y → s y z → R [y, z, x] [y, x, z]
  /-- A letter `y` bumped by `x` moves to the left of a letter `z` that precedes `x` in a row. -/
  move_bumped {x y z : α} : s z x → r x y → R [z, y, x] [y, z, x]

namespace RespectsBumping

variable {r s : α → α → Prop} {R : List α → List α → Prop}

/-- Let `y :: row` be a row whose entries increase for `s`. A letter `x` that bumps `y`
moves from the end of the word `y :: row ++ [x]` to the place after `y`. -/
private theorem cons_append_singleton (hR : RespectsBumping r s R) {x y : α} {row : List α}
    (hrow : (y :: row).Pairwise s) (hxy : r x y) :
    R (y :: (row ++ [x])) (y :: x :: row) := by
  induction row generalizing y with
  | nil => exact hR.refl _
  | cons z row ih =>
    obtain ⟨hy, hrow⟩ := pairwise_cons.mp hrow
    have hyz : s y z := hy z mem_cons_self
    have h := hR.append [y] [] (ih hrow (hR.rel_of_rel_of_row hxy hyz))
    exact hR.trans (by simpa using h) (hR.append [] row (hR.move_inserted hxy hyz))

/-- Let `row ++ [x]` be a row whose entries increase for `s`. A letter `y` bumped by `x` moves from
the place before `x` to the front of the word. -/
private theorem append_cons_cons (hR : RespectsBumping r s R) {x y : α} {row : List α}
    (hrow : (row ++ [x]).Pairwise s) (hxy : r x y) :
    R (row ++ [y, x]) (y :: (row ++ [x])) := by
  induction row with
  | nil => exact hR.refl _
  | cons z row ih =>
    obtain ⟨hz, hrow⟩ := pairwise_cons.mp hrow
    have h := hR.append [z] [] (ih hrow)
    refine hR.trans (by simpa using h) ?_
    -- The letter after `y` is the first letter of `row ++ [x]`.
    cases row with
    | nil => exact hR.move_bumped (hz x (by simp)) hxy
    | cons a row =>
      have hay : r a y := hR.rel_of_row_of_rel ((pairwise_cons.mp hrow).1 x (by simp)) hxy
      exact hR.append [] (row ++ [x]) (hR.move_bumped (hz a (by simp)) hay)

/-- Let `y :: after` and `before ++ [x]` be rows whose entries increase for `s`, where `x` bumps
`y`. Then the row `before ++ y :: after` followed by `x` is related to `y` followed by the row with
`x` in the place of `y`. -/
private theorem append_cons_append_singleton (hR : RespectsBumping r s R) {x y : α}
    {before after : List α} (hafter : (y :: after).Pairwise s)
    (hbefore : (before ++ [x]).Pairwise s) (hxy : r x y) :
    R (before ++ y :: after ++ [x]) (y :: (before ++ x :: after)) := by
  -- First `x` moves left to the place after `y`, then `y` moves left to the front.
  have h₁ := hR.append before [] (hR.cons_append_singleton hafter hxy)
  have h₂ := hR.append [] after (hR.append_cons_cons hbefore hxy)
  exact hR.trans (by simpa using h₁) (by simpa using h₂)

/-- Let `row` be a row whose entries increase for `s`, where `s a b` holds whenever `b` does not
bump `a`. Then `row` followed by the letter `x` is related to the letter bumped by `x`, if there is
one, followed by the new row. -/
private theorem append_bumpFirst [DecidableRel r] (hR : RespectsBumping r s R)
    (hrs : ∀ {a b : α}, ¬ r b a → s a b) (x : α) {row : List α} (hrow : row.Pairwise s) :
    R (row ++ [x]) ((bumpFirst (r x) x row).2.toList ++ (bumpFirst (r x) x row).1) := by
  cases hb : (bumpFirst (r x) x row).2 with
  | none =>
    simpa [bumpFirst_of_forall_not x row ((bumpFirst_snd_eq_none_iff _ x row).mp hb)] using
      hR.refl _
  | some y =>
    obtain ⟨before, after, rfl, hout, hle, hxy⟩ :=
      (bumpFirst_eq_some_iff x y row _).mp (Prod.ext rfl hb)
    obtain ⟨hbefore, hafter, -⟩ := pairwise_append.mp hrow
    have hbeforex : (before ++ [x]).Pairwise s :=
      pairwise_append.mpr ⟨hbefore, pairwise_singleton _ _, by
        simpa using fun a ha => hrs (hle a ha)⟩
    simpa [hout] using hR.append_cons_append_singleton hafter hbeforex hxy

/-- Let `rows` be a list of rows whose entries increase for `s`, where `s a b` holds whenever `b`
does not bump `a`. Then the reading word of `rows` followed by the letter `x` is related to the
reading word of the rows with `x` inserted. -/
private theorem rowsKnuthReadingWord_rowInsertBy [DecidableRel r] (hR : RespectsBumping r s R)
    (hrs : ∀ {a b : α}, ¬ r b a → s a b) (x : α) {rows : List (List α)}
    (hrows : ∀ row ∈ rows, row.Pairwise s) :
    R (rows.rowsKnuthReadingWord ++ [x]) (rowInsertBy r x rows).rowsKnuthReadingWord := by
  induction rows generalizing x with
  | nil => simpa using hR.refl [x]
  | cons row rows ih =>
    obtain ⟨hrow, hrows⟩ := forall_mem_cons.mp hrows
    have h := hR.append rows.rowsKnuthReadingWord [] (hR.append_bumpFirst hrs x hrow)
    cases hb : (bumpFirst (r x) x row).2 with
    | none => simpa [rowInsertBy_cons_of_eq_none rows hb, hb] using h
    | some y =>
      -- First `x` bumps `y` out of `row`, then `y` is inserted into the remaining rows.
      have h₂ := hR.append [] (bumpFirst (r x) x row).1 (ih y hrows)
      simpa [rowInsertBy_cons_of_eq_some rows hb] using hR.trans (by simpa [hb] using h) h₂

end RespectsBumping

section Preorder

variable [Preorder α]

/-- Knuth equivalence respects the bumping of row insertion. -/
private theorem respectsBumping_lt : RespectsBumping (α := α) (· < ·) (· ≤ ·) KnuthEquiv where
  rel_of_rel_of_row := lt_of_lt_of_le
  rel_of_row_of_rel := lt_of_le_of_lt
  refl := .refl
  trans := .trans
  append p q _ _ h := (h.append_left p).append_right q
  move_inserted hxy hyz := (KnuthMove.yxz [] [] hxy hyz).knuthEquiv.symm
  move_bumped hzx hxy := (KnuthMove.xzy [] [] hzx hxy).knuthEquiv

/-- Knuth equivalence of the reversed words respects the bumping of dual row insertion. -/
private theorem respectsBumping_le :
    RespectsBumping (α := α) (· ≤ ·) (· < ·) fun u v => KnuthEquiv u.reverse v.reverse where
  rel_of_rel_of_row h h' := h.trans h'.le
  rel_of_row_of_rel h h' := h.le.trans h'
  refl _ := .refl _
  trans := .trans
  append p q _ _ h := by simpa using (h.append_left q.reverse).append_right p.reverse
  move_inserted hxy hyz := (KnuthMove.xzy [] [] hxy hyz).knuthEquiv
  move_bumped hzx hxy := (KnuthMove.yxz [] [] hzx hxy).knuthEquiv.symm

/-- **Row bumping by a word**: let `U W` and `A X` be weakly increasing words, where `X` is as long
as `U` and each letter of `X` is less than the letter of `U` in the same position. Then the row
`A U W` followed by `X` is Knuth equivalent to the bumped letters `U` followed by the new row
`A X W`. -/
theorem knuthEquiv_append_of_forall₂_lt {A U W X : List α} (hU : (U ++ W).SortedLE)
    (hX : (A ++ X).SortedLE) (hXU : Forall₂ (· < ·) X U) :
    KnuthEquiv (A ++ U ++ W ++ X) (U ++ (A ++ X ++ W)) := by
  induction hXU generalizing A with
  | nil => simp
  | @cons x u X U hxu _ ih =>
    have hX' : (A ++ [x] ++ X).SortedLE := by simpa using hX
    -- First `x` bumps `u`, then the rest of `X` bumps the rest of `U`.
    have h := (respectsBumping_lt.append_cons_append_singleton hU.pairwise
      (pairwise_append.mp hX'.pairwise).1 hxu).append_right X
    have h' := (ih hU.pairwise.of_cons.sortedLE hX').cons u
    exact (by simpa using h : KnuthEquiv _ _).trans (by simpa using h')

/-- **The two-row exchange**: let `U k V` and `X k Y` be weakly increasing rows, where `X` is as
long as `U`, with each letter less than the letter of `U` in the same position, and `Y` is related
to `V` in the same way. In the word of a lower row `U k V` and an upper row `X Y`, moving the letter
`k` to the upper row, between `X` and `Y`, gives a Knuth equivalent word. -/
theorem knuthEquiv_two_row_exchange {U V X Y : List α} {k : α} (hUV : (U ++ k :: V).SortedLE)
    (hXY : (X ++ k :: Y).SortedLE) (hXU : Forall₂ (· < ·) X U) (hYV : Forall₂ (· < ·) Y V) :
    KnuthEquiv ((U ++ k :: V) ++ (X ++ Y)) ((U ++ V) ++ (X ++ k :: Y)) := by
  have hX : X.SortedLE := (pairwise_append.mp hXY.pairwise).1.sortedLE
  have hV : V.SortedLE := (pairwise_append.mp hUV.pairwise).2.1.of_cons.sortedLE
  have h₁ := (knuthEquiv_append_of_forall₂_lt (A := []) hUV hX hXU).append_right Y
  have h₂ := (knuthEquiv_append_of_forall₂_lt (A := X ++ [k]) (W := []) (by simpa using hV)
    (by simpa using hXY) hYV).append_left U
  exact (by simpa using h₁ : KnuthEquiv _ _).trans (by simpa using h₂)

end Preorder

variable [LinearOrder α]

/-- **Row bumping by Knuth relations**: a weakly increasing row followed by the letter `x` is Knuth
equivalent to the letter bumped by `x`, if there is one, followed by the new row. -/
theorem knuthEquiv_append_rowBump (x : α) {row : List α} (hrow : row.SortedLE) :
    KnuthEquiv (row ++ [x]) ((rowBump x row).2.toList ++ (rowBump x row).1) := by
  simpa only [rowBump_def] using respectsBumping_lt.append_bumpFirst le_of_not_gt x hrow.pairwise

/-- **Row insertion by Knuth relations**: appending a letter `x` to the reading word of a tableau
gives a word Knuth equivalent to the reading word of the tableau with `x` inserted. Only weakly
increasing rows are needed. -/
theorem knuthEquiv_rowsKnuthReadingWord_rowInsert (x : α) {rows : List (List α)}
    (hrows : ∀ row ∈ rows, row.SortedLE) :
    KnuthEquiv (rows.rowsKnuthReadingWord ++ [x]) (rowInsert x rows).rowsKnuthReadingWord := by
  simpa only [rowInsert_def] using respectsBumping_lt.rowsKnuthReadingWord_rowInsertBy
    le_of_not_gt x fun row hrow => (hrows row hrow).pairwise

/-- **Dual row bumping by Knuth relations**: the letter `x` followed by a strictly increasing row
read backwards is Knuth equivalent to the new row read backwards, followed by the letter bumped by
`x`, if there is one. -/
theorem knuthEquiv_cons_reverse_dualRowBump (x : α) {row : List α} (hrow : row.SortedLT) :
    KnuthEquiv (x :: row.reverse)
      ((dualRowBump x row).1.reverse ++ (dualRowBump x row).2.toList) := by
  have h := respectsBumping_le.append_bumpFirst lt_of_not_ge x hrow.pairwise
  rw [← dualRowBump_def] at h
  cases hb : (dualRowBump x row).2 <;> simpa [hb] using h

/-- **Dual row insertion by Knuth relations**: let the word of a list of rows consist of the rows
from top to bottom, each from right to left. Putting a letter `x` in front of it gives a word Knuth
equivalent to that of the rows after dual row insertion of `x`. Only strictly increasing rows are
needed. -/
theorem knuthEquiv_reverse_rowsKnuthReadingWord_dualRowInsert (x : α) {rows : List (List α)}
    (hrows : ∀ row ∈ rows, row.SortedLT) :
    KnuthEquiv (x :: rows.rowsKnuthReadingWord.reverse)
      (dualRowInsert x rows).rowsKnuthReadingWord.reverse := by
  simpa [dualRowInsert_def] using respectsBumping_le.rowsKnuthReadingWord_rowInsertBy
    lt_of_not_ge x fun row hrow => (hrows row hrow).pairwise

/-! ### Reading words and insertion tableaux -/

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

/-- **Knuth equivalence is preserved by a monotone relabelling** `f` of the letters, as long as the
letters of each fibre of `f` occur in weakly increasing order in one of the two words, and hence in
both (`List.KnuthEquiv.pairwise_iff`). Without that condition it fails: `0 2 1` and `2 0 1` are
Knuth equivalent, while `0 1 1` and `1 0 1` are not. -/
theorem _root_.List.KnuthEquiv.map_of_pairwise {β : Type*} [PartialOrder β] {f : α → β}
    (hf : Monotone f) {u v : List α} (hv : v.Pairwise fun a b => f a = f b → a ≤ b)
    (h : KnuthEquiv u v) : KnuthEquiv (u.map f) (v.map f) := by
  classical
  -- The image of `f` is a chain, to which the comparison of insertion tableaux applies.
  let : LinearOrder (Set.range f) := IsChain.linearOrder fun _ ⟨a, ha⟩ _ ⟨b, hb⟩ hne => by
    subst ha hb
    exact (le_total a b).imp (hf · |>.lt_of_ne hne) (hf · |>.lt_of_ne hne.symm)
  let g : α → Set.range f := fun a => ⟨f a, a, rfl⟩
  have hg : Monotone g := fun _ _ hab => hf hab
  have hgv : v.Pairwise fun a b => g a = g b → a ≤ b :=
    hv.imp fun hab he => hab (congrArg Subtype.val he)
  have key : KnuthEquiv (u.map g) (v.map g) := by
    rw [knuthEquiv_iff_robinsonSchensted_fst_eq,
      robinsonSchensted_map hg ((h.pairwise_iff hg).mpr hgv), robinsonSchensted_map hg hgv,
      h.robinsonSchensted_fst_eq]
  have := key.map (f := Subtype.val) fun _ _ hab => hab
  rw [map_map, map_map] at this
  exact this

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

/-- **Deleting the smallest letters**: if `a` is a lower bound for the letters of a word, then
deleting all letters `a` from the word amounts, in its insertion tableau, to inserting the entries
larger than `a` of the first row into the lower rows. -/
theorem robinsonSchensted_filter_gt_fst {w : List α} {a : α} (ha : ∀ x ∈ w, a ≤ x) :
    (robinsonSchensted (w.filter (a < ·))).1 =
      (((robinsonSchensted w).1.headD []).filter (a < ·)).foldl (fun T y => rowInsert y T)
        (robinsonSchensted w).1.tail := by
  have hIoi : {x | decide (a < x) = true}.OrdConnected := by
    simpa only [decide_eq_true_eq, Set.Ioi_def] using Set.ordConnected_Ioi
  rw [((knuthEquiv_rowsKnuthReadingWord_robinsonSchensted w).filter hIoi).robinsonSchensted_fst_eq]
  have hflat (z) (hz : z ∈ (robinsonSchensted w).1.flatten) : a ≤ z :=
    ha z ((flatten_robinsonSchensted_fst_perm w).subset hz)
  have hT := isTableauRows_robinsonSchensted_fst w
  generalize (robinsonSchensted w).1 = T at *
  obtain _ | ⟨_ | ⟨c, row⟩, rows⟩ := T
  · simp
  · exact absurd mem_cons_self hT.nil_notMem
  have hrows (z) (hz : z ∈ rows.rowsKnuthReadingWord) : a < z :=
    (hflat c (by simp)).trans_lt (hT.lt_of_mem_flatten (by simpa using hz))
  rw [rowsKnuthReadingWord_cons, filter_append,
    filter_eq_self.mpr fun z hz => decide_eq_true (hrows z hz), robinsonSchensted_append_fst,
    hT.tail.robinsonSchensted_rowsKnuthReadingWord, headD_cons, tail_cons]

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
