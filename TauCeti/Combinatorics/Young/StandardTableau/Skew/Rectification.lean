/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.SkewTableau.Slide.Rectification
public import TauCeti.Combinatorics.Young.StandardTableau.Skew.KnuthReadingWord
import TauCeti.Combinatorics.Young.Schensted.Standardize
import TauCeti.Combinatorics.Young.StandardTableau.Skew.Blocks

/-!
# Rectification of standard skew tableaux

The rectification of a skew tableau has as many cells and the same entries as the tableau, so the
rectification of a standard skew tableau is a standard Young tableau
(`TauCeti.SkewStandardYoungTableau.exists_rectify_toSemistandard_eq`). Which one it is can be read
off from Schensted insertion of the Knuth reading word
(`TauCeti.SkewStandardYoungTableau.rectify_toSemistandard_eq_iff_robinsonSchensted_fst_eq`).

Standardization is compatible with jeu de taquin: two semistandard skew tableaux with the same
content are jeu de taquin equivalent exactly when their standardizations are
(`TauCeti.SkewSemistandardYoungTableau.jdtEquiv_standardize_iff`). The same holds for the
restrictions to the letters in an interval and to the corresponding labels
(`TauCeti.SkewSemistandardYoungTableau.jdtEquiv_restrict_standardize_iff`).

## Main results

* `TauCeti.SkewStandardYoungTableau.exists_rectify_toSemistandard_eq`: the rectification of a
  standard skew tableau is standard.
* `TauCeti.SkewStandardYoungTableau.rectify_toSemistandard_eq_iff_robinsonSchensted_fst_eq`:
  rectification to a standard Young tableau in terms of Schensted insertion.
* `TauCeti.SkewSemistandardYoungTableau.jdtEquiv_standardize_iff`: jeu de taquin equivalence of
  tableaux with the same content in terms of their standardizations.
* `TauCeti.SkewSemistandardYoungTableau.jdtEquiv_restrict_standardize_iff`: the same for the
  letters in an interval.

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Sections 1.2 and 2.1.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999),
  Appendix 1 (by S. Fomin), the proof of Lemma A1.3.6, pp. 433--434, for the restrictions to
  intervals of labels.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. The results on rectification correspond to
  `EnumerativeCombinatorics.exists_rectify_eq_ofSkewSSYT` in
  `EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/JeuDeTaquinRule.lean` and to
  `EnumerativeCombinatorics.jdtEquiv_iff_insertWord_readingWord_eq` in
  `EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/InverseReadingWords.lean`.
-/

public section

namespace TauCeti

variable {inner outer ν : YoungDiagram}

namespace SkewStandardYoungTableau

open SkewSemistandardYoungTableau

/-- **The rectification of a standard skew tableau is standard.** -/
theorem exists_rectify_toSemistandard_eq (T : SkewStandardYoungTableau inner outer) :
    ∃ U : StandardYoungTableau T.toSemistandard.rectify.1,
      T.toSemistandard.rectify = ⟨_, ((botEquiv _).symm U).toSemistandard⟩ := by
  have h : ⇑T.toSemistandard.rectify.2.content = fun k =>
      if k < T.toSemistandard.rectify.1.card - (⊥ : YoungDiagram).card then 1 else 0 := by
    ext k
    simp [YoungDiagram.card]
  exact ⟨botEquiv _ (ofSemistandard _ h), by simp⟩

/-- A standard Young tableau `U` is the rectification of a standard skew tableau exactly when
Schensted insertion of the Knuth reading word of the skew tableau gives the rows of `U`. -/
theorem rectify_toSemistandard_eq_iff_robinsonSchensted_fst_eq
    {T : SkewStandardYoungTableau inner outer} {U : StandardYoungTableau ν} :
    T.toSemistandard.rectify = ⟨ν, ((botEquiv ν).symm U).toSemistandard⟩ ↔
      (robinsonSchensted T.toSemistandard.knuthReadingWord).1 =
        U.toRows.map (List.map Fin.val) := by
  rw [rectify_eq_iff_robinsonSchensted_fst_eq, knuthReadingWord_toSemistandard_botEquiv_symm,
    robinsonSchensted_map_of_strictMono Fin.val_strictMono,
    U.isTableauRows_toRows.robinsonSchensted_rowsKnuthReadingWord]

end SkewStandardYoungTableau

namespace SkewSemistandardYoungTableau

/-- **Tableaux with the same content are jeu de taquin equivalent exactly when their
standardizations are.** The content matters: the one-row tableaux `0 0` and `0 1` have the same
standardization. -/
theorem jdtEquiv_standardize_iff {inner' outer' : YoungDiagram}
    {S : SkewSemistandardYoungTableau inner outer} {T : SkewSemistandardYoungTableau inner' outer'}
    (h : S.content = T.content) :
    JdtEquiv ⟨_, _, S.standardize.toSemistandard⟩ ⟨_, _, T.standardize.toSemistandard⟩ ↔
      JdtEquiv ⟨_, _, S⟩ ⟨_, _, T⟩ := by
  simp only [jdtEquiv_iff_knuthEquiv, knuthReadingWord_toSemistandard_standardize,
    (knuthReadingWord_perm_iff.mpr h).knuthEquiv_stdWord_iff]

/-- **Jeu de taquin equivalence of blocks of the standardizations**: let `S` and `T` have the same
content, and let `m` and `n` be the numbers of their entries less than `k` and less than `l`. The
restrictions of their standardizations to the labels in `[m, n)` are jeu de taquin equivalent
exactly when the restrictions of `S` and `T` to the letters in `[k, l)` are. -/
theorem jdtEquiv_restrict_standardize_iff {inner' outer' : YoungDiagram}
    {S : SkewSemistandardYoungTableau inner outer} {T : SkewSemistandardYoungTableau inner' outer'}
    (h : S.content = T.content) {k l m n : ℕ} (hkl : k ≤ l) (hmn : m ≤ n)
    (hm : ∑ i ∈ Finset.range k, S.content i = m) (hn : ∑ i ∈ Finset.range l, S.content i = n) :
    JdtEquiv ⟨_, _, S.standardize.toSemistandard.restrict hmn rfl rfl⟩
        ⟨_, _, T.standardize.toSemistandard.restrict hmn rfl rfl⟩ ↔
      JdtEquiv ⟨_, _, S.restrict hkl rfl rfl⟩ ⟨_, _, T.restrict hkl rfl rfl⟩ := by
  subst hm hn
  have hstd : S.standardize.toSemistandard.content = T.standardize.toSemistandard.content := by
    ext k
    rw [SkewStandardYoungTableau.content_toSemistandard,
      SkewStandardYoungTableau.content_toSemistandard, ← S.sum_content, ← T.sum_content, h]
  simp only [jdtEquiv_iff_knuthEquiv, knuthReadingWord_restrict]
  rw [← ((knuthReadingWord_perm_iff.mpr hstd).filter _).knuthEquiv_stdWord_iff,
    ← ((knuthReadingWord_perm_iff.mpr h).filter _).knuthEquiv_stdWord_iff,
    S.stdWord_filter_knuthReadingWord_standardize, h,
    T.stdWord_filter_knuthReadingWord_standardize]

end SkewSemistandardYoungTableau

end TauCeti
