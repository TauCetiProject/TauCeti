/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.SkewTableau.Slide.Rectification
public import TauCeti.Combinatorics.Young.StandardTableau.Skew.KnuthReadingWord
import TauCeti.Combinatorics.Young.Schensted.Standardize

/-!
# Rectification of standard skew tableaux

The rectification of a skew tableau has as many cells and the same entries as the tableau, so the
rectification of a standard skew tableau is a standard Young tableau
(`TauCeti.SkewStandardYoungTableau.exists_rectify_toSemistandard_eq`). Which one it is can be read
off from Schensted insertion of the Knuth reading word
(`TauCeti.SkewStandardYoungTableau.rectify_toSemistandard_eq_iff_robinsonSchensted_fst_eq`).

Standardization is compatible with jeu de taquin: two semistandard skew tableaux with the same
content are jeu de taquin equivalent exactly when their standardizations are
(`TauCeti.SkewSemistandardYoungTableau.jdtEquiv_standardize_iff`).

## Main results

* `TauCeti.SkewStandardYoungTableau.exists_rectify_toSemistandard_eq`: the rectification of a
  standard skew tableau is standard.
* `TauCeti.SkewStandardYoungTableau.rectify_toSemistandard_eq_iff_robinsonSchensted_fst_eq`:
  rectification to a standard Young tableau in terms of Schensted insertion.
* `TauCeti.SkewSemistandardYoungTableau.jdtEquiv_standardize_iff`: jeu de taquin equivalence of
  tableaux with the same content in terms of their standardizations.

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Sections 1.2 and 2.1.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. The results correspond to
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

end SkewSemistandardYoungTableau

end TauCeti
