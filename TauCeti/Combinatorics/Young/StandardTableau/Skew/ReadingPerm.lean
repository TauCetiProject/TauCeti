/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.StandardTableau.Skew.KnuthReadingWord
import TauCeti.Combinatorics.Young.Schensted.Reversal
import TauCeti.Combinatorics.Young.SkewTableau.RecordingWord

/-!
# The reading permutation of a standard skew tableau

The Littlewood--Richardson reading word of a standard skew tableau `T` reads the rows from the top
row down, each from right to left; it is the Knuth reading word read backwards. For a tableau with
`n` cells it is a permutation of the labels `0, …, n - 1`, so it is the one-line notation of a
permutation of `Fin n`, the **reading permutation** `T.readingPerm h`. The argument
`h : outer.card - inner.card = n` names the number of cells, so that the reading permutations of
tableaux of different shapes with the same number of cells can be compared. A tableau of a given
shape is determined by its reading permutation.

The set of reading permutations of the standard tableaux of a skew shape is closed under equal
recording words (`exists_readingPerm_eq_of_robinsonSchensted_snd_eq`): with a permutation it
contains every permutation with the same recording tableau. For Knuth reading words this is
`TauCeti.SkewSemistandardYoungTableau.exists_knuthReadingWord_eq_of_robinsonSchensted_snd_eq`, and
it carries over because two words without repeated letters have the same recording word exactly when
the reversed words do.

For example, the standard tableaux of shape `(2, 1)` have rows `0 1 / 2` and `0 2 / 1`, and their
reading permutations are `1 0 2` and `2 0 1` in one-line notation. These are the two permutations of
`Fin 3` whose recording tableau has rows `0 2 / 1`.

## Main definitions

* `TauCeti.SkewStandardYoungTableau.readingPerm`: the reading permutation.

## Main results

* `TauCeti.SkewStandardYoungTableau.ofFn_val_readingPerm`: its one-line notation is the
  Littlewood--Richardson reading word.
* `TauCeti.SkewStandardYoungTableau.readingPerm_injective`: a standard tableau of a given skew shape
  is determined by its reading permutation.
* `TauCeti.SkewStandardYoungTableau.exists_readingPerm_eq_of_robinsonSchensted_snd_eq`: the reading
  permutations of the standard tableaux of a skew shape are closed under equal recording words.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999),
  Appendix 1, Section A1.3, p. 435, where this is the reverse reading word.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. In
  `EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/InverseReadingWords.lean`,
  `EnumerativeCombinatorics.exists_map_eq_oneLineWord` gives the permutation,
  `EnumerativeCombinatorics.eq_of_map_eq` the injectivity, and
  `EnumerativeCombinatorics.isRecordingClosed_isRevReadingWord` the closure under equal recording
  tableaux. There the closure is proved by exchanging consecutive labels, for both reading orders;
  here it is deduced from the one for the Knuth reading word.
-/

public section

namespace TauCeti.SkewStandardYoungTableau

open List

variable {inner outer : YoungDiagram} {n : ℕ}

/-- The Littlewood--Richardson reading word of a standard skew tableau with `n` cells is a
permutation of its labels `0, …, n - 1`. -/
theorem readingWord_toSemistandard_perm_range (T : SkewStandardYoungTableau inner outer) :
    T.toSemistandard.readingWord.Perm (range (outer.card - inner.card)) := by
  rw [← SkewSemistandardYoungTableau.reverse_knuthReadingWord]
  exact (reverse_perm _).trans T.knuthReadingWord_toSemistandard_perm_range

/-- The **reading permutation** of a standard skew tableau with `n` cells: the permutation of
`Fin n` whose one-line notation is the Littlewood--Richardson reading word of the tableau, which
reads the rows from the top row down, each from right to left
(`TauCeti.SkewStandardYoungTableau.ofFn_val_readingPerm`). It is defined as the standardization of
this word, which is the word itself because its letters are `0, …, n - 1` in some order. -/
def readingPerm (T : SkewStandardYoungTableau inner outer) (_ : outer.card - inner.card = n) :
    Equiv.Perm (Fin n) :=
  Tuple.standardize fun i : Fin n => T.toSemistandard.readingWord.getD i 0

/-- **The one-line notation of the reading permutation** is the Littlewood--Richardson reading
word. -/
@[simp]
theorem ofFn_val_readingPerm (T : SkewStandardYoungTableau inner outer)
    (h : outer.card - inner.card = n) :
    (ofFn fun i => (T.readingPerm h i : ℕ)) = T.toSemistandard.readingWord := by
  subst h
  have hperm := T.readingWord_toSemistandard_perm_range
  have hlen : T.toSemistandard.readingWord.length = outer.card - inner.card := by
    simpa using hperm.length_eq
  rw [readingPerm, ← stdWord_ofFn]
  have hw : (ofFn fun i : Fin (outer.card - inner.card) =>
      T.toSemistandard.readingWord.getD i 0) = T.toSemistandard.readingWord :=
    ext_getElem (by simp [hlen]) fun i _ hi => by simp [hi]
  rw [hw, stdWord_eq_self_iff, hlen]
  exact hperm

/-- **The Knuth reading word** of a standard skew tableau is the one-line notation of the reading
permutation read backwards. -/
theorem knuthReadingWord_toSemistandard_eq_reverse (T : SkewStandardYoungTableau inner outer)
    (h : outer.card - inner.card = n) :
    T.toSemistandard.knuthReadingWord = ((ofFn (T.readingPerm h)).map Fin.val).reverse := by
  rw [SkewSemistandardYoungTableau.knuthReadingWord_eq_reverse_readingWord,
    ← T.ofFn_val_readingPerm h, map_ofFn, Function.comp_def]

/-- The letter at position `i` of the Littlewood--Richardson reading word is the value of the
reading permutation at `i`. -/
theorem getElem?_readingWord_toSemistandard (T : SkewStandardYoungTableau inner outer)
    (h : outer.card - inner.card = n) (i : Fin n) :
    T.toSemistandard.readingWord[(i : ℕ)]? = some (T.readingPerm h i : ℕ) := by
  rw [← T.ofFn_val_readingPerm h, List.getElem?_ofFn, dite_eq_left i.isLt]

/-- A permutation is the reading permutation of a standard skew tableau exactly when its one-line
notation is the Littlewood--Richardson reading word of the tableau. -/
theorem readingPerm_eq_iff {T : SkewStandardYoungTableau inner outer}
    {h : outer.card - inner.card = n} {σ : Equiv.Perm (Fin n)} :
    T.readingPerm h = σ ↔ T.toSemistandard.readingWord = ofFn fun i => (σ i : ℕ) := by
  rw [← T.ofFn_val_readingPerm h, ofFn_inj, funext_iff, Equiv.ext_iff]
  simp only [Fin.val_inj]

/-- **A standard skew tableau of a given shape is determined by its reading permutation.** -/
theorem readingPerm_injective (h : outer.card - inner.card = n) : Function.Injective
    fun T : SkewStandardYoungTableau inner outer => T.readingPerm h := fun T U hTU => by
  rw [readingPerm_eq_iff, U.ofFn_val_readingPerm h] at hTU
  refine toSemistandard_injective (SkewSemistandardYoungTableau.knuthReadingWord_injective ?_)
  simp only [SkewSemistandardYoungTableau.knuthReadingWord_eq_reverse_readingWord, hTU]

/-- Two standard skew tableaux of the same shape have the same reading permutation exactly when they
are equal. -/
@[simp]
theorem readingPerm_inj {T U : SkewStandardYoungTableau inner outer}
    {h : outer.card - inner.card = n} : T.readingPerm h = U.readingPerm h ↔ T = U :=
  (readingPerm_injective h).eq_iff

/-- **The reading permutations of the standard tableaux of a skew shape are closed under equal
recording words**: a permutation with the same recording word as the reading permutation of a
standard tableau of shape `outer / inner` is the reading permutation of a standard tableau of this
shape. -/
theorem exists_readingPerm_eq_of_robinsonSchensted_snd_eq
    (T : SkewStandardYoungTableau inner outer) (h : outer.card - inner.card = n)
    {σ : Equiv.Perm (Fin n)}
    (hσ : (robinsonSchensted (ofFn σ)).2 = (robinsonSchensted (ofFn (T.readingPerm h))).2) :
    ∃ U : SkewStandardYoungTableau inner outer, U.readingPerm h = σ := by
  have hval (τ : Equiv.Perm (Fin n)) : (ofFn τ).map Fin.val = ofFn fun i => (τ i : ℕ) := by
    simp [map_ofFn, Function.comp_def]
  -- Read backwards, the words of `T` and `σ` still have the same recording word.
  obtain ⟨U, hU⟩ := T.toSemistandard.exists_knuthReadingWord_eq_of_robinsonSchensted_snd_eq
    (v := ((ofFn σ).map Fin.val).reverse) <| by
      simp only [T.knuthReadingWord_toSemistandard_eq_reverse h, ← map_reverse,
        robinsonSchensted_map_of_strictMono Fin.val_strictMono]
      exact ((nodup_ofFn.mpr σ.injective).robinsonSchensted_reverse_snd_eq_iff
        (nodup_ofFn.mpr (T.readingPerm h).injective)).mpr hσ
  have hcontent : ⇑U.content = fun k => if k < outer.card - inner.card then 1 else 0 := by
    ext k
    rw [← U.count_knuthReadingWord, hU, count_reverse, hval, σ.ofFn_val_perm_range.count_eq,
      nodup_range.count, h]
    simp only [mem_range]
  refine ⟨ofSemistandard U hcontent, readingPerm_eq_iff.mpr ?_⟩
  rw [toSemistandard_ofSemistandard, ← SkewSemistandardYoungTableau.reverse_knuthReadingWord, hU,
    reverse_reverse, hval]

end TauCeti.SkewStandardYoungTableau
