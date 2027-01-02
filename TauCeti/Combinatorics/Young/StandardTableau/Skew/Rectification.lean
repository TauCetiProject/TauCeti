/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.StandardTableau.Skew.Slide

/-!
# Rectification of standard skew tableaux

The rectification of a skew tableau has as many cells and the same entries as the tableau, so the
rectification of a standard skew tableau is a standard Young tableau
(`TauCeti.SkewStandardYoungTableau.exists_rectify_toSemistandard_eq`). Which one it is can be read
off from Schensted insertion of the Knuth reading word
(`TauCeti.SkewStandardYoungTableau.rectify_toSemistandard_eq_iff_robinsonSchensted_fst_eq`).

Rectification commutes with standardization
(`TauCeti.SkewSemistandardYoungTableau.rectify_toSemistandard_standardize`), because standardization
preserves the Knuth equivalence of reading words. For the rectification
`TauCeti.SkewStandardYoungTableau.rectify` of standard skew tableaux this is
`TauCeti.SkewSemistandardYoungTableau.rectify_standardize`. Hence standardization is a bijection
from the semistandard tableaux of a given skew shape whose rectification is a given tableau `U` onto
the standard tableaux of that skew shape whose rectification is the standardization of `U`
(`TauCeti.SkewSemistandardYoungTableau.bijOn_standardize_rectify_eq`). To find a semistandard
tableau with a given standardization, relabel the entries as `U` is obtained from its own
standardization.

## Main results

* `TauCeti.SkewStandardYoungTableau.exists_rectify_toSemistandard_eq`: the rectification of a
  standard skew tableau is standard.
* `TauCeti.SkewStandardYoungTableau.rectify_toSemistandard_eq_iff_robinsonSchensted_fst_eq`:
  rectification to a standard Young tableau in terms of Schensted insertion.
* `TauCeti.SkewSemistandardYoungTableau.rectify_toSemistandard_standardize`: rectification commutes
  with standardization.
* `TauCeti.SkewSemistandardYoungTableau.rectify_standardize`: the same for the rectification of the
  standardization as a standard Young tableau.
* `TauCeti.SkewSemistandardYoungTableau.bijOn_standardize_rectify_eq`: standardization is a
  bijection between the tableaux with corresponding rectifications.

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Sections 1.2, 2.1, 5.1 and 5.2.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999),
  Appendix 1 (by S. Fomin), Lemma A1.3.7, p. 434, for the bijection when row `i` of the tableau `U`
  consists of the letter `i`.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. The results on standard tableaux
  correspond to
  `EnumerativeCombinatorics.exists_rectify_eq_ofSkewSSYT` in
  `EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/JeuDeTaquinRule.lean` and to
  `EnumerativeCombinatorics.jdtEquiv_iff_insertWord_readingWord_eq` in
  `EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/InverseReadingWords.lean`. For the
  tableau `U` whose row `i` consists of the letter `i`, that the bijection is onto corresponds to
  `EnumerativeCombinatorics.exists_isLRTableau_standardization_iff_jdtEquiv`, in
  `EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/LRTableauCount.lean`, there for the
  Littlewood--Richardson tableaux, and that it is injective to
  `EnumerativeCombinatorics.standardization_injOn`, in
  `EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/Standardization.lean`. The proof of
  the former there compares the restrictions of the tableaux to the letters of two consecutive rows.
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
  rw [← T.toSemistandard_rectify]
  exact ⟨T.rectify.2, rfl⟩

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

/-- **Rectification commutes with standardization**: the rectification of the standardization is the
standardization of the rectification. -/
@[simp]
theorem rectify_toSemistandard_standardize (T : SkewSemistandardYoungTableau inner outer) :
    T.standardize.toSemistandard.rectify =
      ⟨T.rectify.1, T.rectify.2.standardize.toSemistandard⟩ := by
  rw [← jdtEquiv_bot_iff_rectify_eq, jdtEquiv_iff_knuthEquiv]
  simpa using T.knuthEquiv_knuthReadingWord_rectify.symm.stdWord

/-- **Rectification commutes with standardization**, as standard Young tableaux: the standard Young
tableau to which the standardization rectifies is the standardization of the rectification. -/
@[simp]
theorem rectify_standardize (T : SkewSemistandardYoungTableau inner outer) :
    T.standardize.rectify =
      ⟨T.rectify.1, SkewStandardYoungTableau.botEquiv _ T.rectify.2.standardize⟩ := by
  rw [SkewStandardYoungTableau.rectify_eq_iff, rectify_toSemistandard_standardize,
    Equiv.symm_apply_apply]

/-- **Standardization is a bijection between tableaux with corresponding rectifications**: it maps
the semistandard tableaux of a skew shape that rectify to `U` bijectively onto the standard tableaux
of this shape that rectify to the standardization of `U`. -/
theorem bijOn_standardize_rectify_eq (U : Σ μ, SkewSemistandardYoungTableau ⊥ μ) :
    Set.BijOn (standardize (inner := inner) (outer := outer)) {T | T.rectify = U}
      {S | S.toSemistandard.rectify = ⟨U.1, U.2.standardize.toSemistandard⟩} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro T rfl
    exact T.rectify_toSemistandard_standardize
  · rintro T hT T' hT' h
    refine eq_of_standardize_eq_of_content_eq h ?_
    rw [← content_rectify T, ← content_rectify T', hT, hT']
  · intro S hS
    obtain ⟨f, hf, h, hU⟩ := U.2.exists_map_toSemistandard_standardize_eq
    have hjdt := jdtEquiv_bot_iff_rectify_eq.mpr hS
    have h' := (hjdt.knuthEquiv.pairwise_gt_imp_map_gt_iff hf).mpr h
    refine ⟨S.toSemistandard.map f hf (map_lt_map_of_pairwise_knuthReadingWord h'), ?_,
      (standardize_map _ hf h').trans S.standardize_toSemistandard⟩
    have := jdtEquiv_bot_iff_rectify_eq.mp (hjdt.map hf h')
    simpa [hU] using this

end SkewSemistandardYoungTableau

end TauCeti
