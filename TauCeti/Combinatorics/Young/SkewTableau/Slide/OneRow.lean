/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.SkewTableau.Slide.Rectification
import TauCeti.Combinatorics.Young.Schensted.GreeneTheorem

/-!
# Skew tableaux that rectify to one row

The rectification of a semistandard skew tableau has at most one row exactly when the Knuth reading
word of the tableau is weakly increasing
(`TauCeti.SkewSemistandardYoungTableau.colLen_zero_rectify_fst_le_one_iff`). The row then lists
the reading word (`TauCeti.SkewSemistandardYoungTableau.rectify_apply_zero_of_sortedLE`).

The reason is that no Knuth relation applies to a weakly increasing word, so it is the only word of
its Knuth class. For the same reason, a skew tableau is jeu de taquin equivalent to one with a
weakly increasing reading word exactly when the two reading words are equal
(`TauCeti.SkewSemistandardYoungTableau.jdtEquiv_iff_knuthReadingWord_eq_of_sortedLE`).

For example, the tableau of shape `(3, 1) / (1)` with rows `· 1 1` and `0` has the reading word
`0 1 1`, and its rectification is the row `0 1 1`. The tableau of the same shape with rows `· 0 1`
and `1` has the reading word `1 0 1`, and its rectification has the two rows `0 1` and `1`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999),
  Appendix 1 (by S. Fomin), the proof of Lemma A1.3.6, p. 434.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. The description of the rectification is
  `EnumerativeCombinatorics.rectify_eq_of_pairwise_lt_readingWord` in
  `EnumerativeCombinatorics/YoungTableau/JeuDeTaquin/RectifyOneRow.lean`, there for a strictly
  increasing reading word. The proof follows its plan, except that the shape is found from Greene's
  theorem. The criterion for jeu de taquin equivalence is
  `EnumerativeCombinatorics.jdtEquiv_iff_readingWord_eq` in
  `EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/StandardizationJdt.lean`, also there
  for a strictly increasing reading word.
-/

public section

namespace TauCeti.SkewSemistandardYoungTableau

open List

variable {inner outer : YoungDiagram}

/-- **The rectification of a skew tableau has at most one row exactly when the Knuth reading word of
the tableau is weakly increasing.** -/
@[simp]
theorem colLen_zero_rectify_fst_le_one_iff (T : SkewSemistandardYoungTableau inner outer) :
    T.rectify.1.colLen 0 ≤ 1 ↔ T.knuthReadingWord.SortedLE := by
  rw [rectify_fst, colLen_zero_wordShape_le_one_iff]

/-- A skew tableau is jeu de taquin equivalent to one with a weakly increasing Knuth reading word
exactly when the two have the same reading word. -/
theorem jdtEquiv_iff_knuthReadingWord_eq_of_sortedLE
    {S T : Σ inner outer, SkewSemistandardYoungTableau inner outer}
    (hS : S.2.2.knuthReadingWord.SortedLE) :
    JdtEquiv S T ↔ S.2.2.knuthReadingWord = T.2.2.knuthReadingWord := by
  rw [jdtEquiv_iff_knuthEquiv]
  exact ⟨fun h => h.eq_of_isChain_not_gt (hS.isChain.imp fun _ _ h => h.not_gt),
    fun h => h ▸ .refl _⟩

/-- Rectification does not change a weakly increasing Knuth reading word. -/
theorem knuthReadingWord_rectify_of_sortedLE {T : SkewSemistandardYoungTableau inner outer}
    (hT : T.knuthReadingWord.SortedLE) :
    T.rectify.2.knuthReadingWord = T.knuthReadingWord :=
  ((jdtEquiv_iff_knuthReadingWord_eq_of_sortedLE (S := ⟨_, _, T⟩) hT).mp T.jdtEquiv_rectify).symm

/-- If the Knuth reading word of a skew tableau is weakly increasing, then row `0` of its
rectification has as many cells as the skew tableau, and so contains all cells. -/
theorem rowLen_zero_rectify_fst_of_sortedLE {T : SkewSemistandardYoungTableau inner outer}
    (hT : T.knuthReadingWord.SortedLE) : T.rectify.1.rowLen 0 = outer.card - inner.card := by
  rw [← YoungDiagram.card_eq_rowLen_of_colLen_le_one (T.colLen_zero_rectify_fst_le_one_iff.mpr hT),
    card_rectify_fst]

/-- **The one-row rectification**: if the Knuth reading word of a skew tableau is weakly increasing,
then row `0` of its rectification, which contains all cells, is the reading word. Beyond the end of
the word both sides are `0`. -/
theorem rectify_apply_zero_of_sortedLE {T : SkewSemistandardYoungTableau inner outer}
    (hT : T.knuthReadingWord.SortedLE) (j : ℕ) :
    T.rectify.2 0 j = T.knuthReadingWord.getD j 0 := by
  rw [← knuthReadingWord_rectify_of_sortedLE hT, knuthReadingWord_eq_rowKnuthReadingWord_zero _
    (T.colLen_zero_rectify_fst_le_one_iff.mpr hT), getD_rowKnuthReadingWord,
    YoungDiagram.rowLen_bot, zero_add]

end TauCeti.SkewSemistandardYoungTableau
