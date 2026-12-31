/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.SkewTableau.Slide.Rectification
public import TauCeti.Combinatorics.Young.StandardTableau.Skew.KnuthReadingWord

/-!
# Rectification and standardization

Rectification commutes with standardization
(`TauCeti.SkewSemistandardYoungTableau.rectify_toSemistandard_standardize`): a skew tableau is a
monotone relabelling of its standardization, strictly monotone on the inversions of the Knuth
reading word, and both operations are compatible with such relabellings.

Hence standardization is a bijection from the semistandard tableaux of a given skew shape whose
rectification is a given tableau `U` onto the standard tableaux of that skew shape whose
rectification is the standardization of `U`
(`TauCeti.SkewSemistandardYoungTableau.bijOn_standardize_rectify_eq`).

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Sections 5.1 and 5.2.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999),
  Appendix 1 (by S. Fomin), Lemma A1.3.7, p. 434, for the tableau `U` whose row `i` consists of the
  letter `i`.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. For the same `U`, that the bijection is
  onto corresponds to
  `EnumerativeCombinatorics.exists_isLRTableau_standardization_iff_jdtEquiv`, in
  `EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/LRTableauCount.lean`, there for the
  Littlewood--Richardson tableaux, and that it is injective to
  `EnumerativeCombinatorics.standardization_injOn`, in
  `EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/Standardization.lean`. The proof of
  the former there compares the restrictions of the tableaux to the letters of two consecutive rows.
-/

public section

namespace TauCeti.SkewSemistandardYoungTableau

open List

variable {inner outer : YoungDiagram}

/-- **Rectification commutes with standardization**: the rectification of the standardization is the
standardization of the rectification. -/
@[simp]
theorem rectify_toSemistandard_standardize (T : SkewSemistandardYoungTableau inner outer) :
    T.standardize.toSemistandard.rectify =
      ⟨T.rectify.1, T.rectify.2.standardize.toSemistandard⟩ := by
  obtain ⟨f, hf, h, hT⟩ := T.exists_map_toSemistandard_standardize_eq
  set S := T.standardize.toSemistandard
  have hS := S.knuthEquiv_knuthReadingWord_rectify
  rw [← hT, rectify_map S hf h]
  refine Sigma.ext rfl (heq_of_eq ?_)
  rw [standardize_map _ hf ((hS.pairwise_lt_imp_map_lt_iff hf).mpr h), eq_comm,
    toSemistandard_standardize_eq_self_iff]
  simpa [YoungDiagram.card] using hS.perm.trans
    T.standardize.knuthReadingWord_toSemistandard_perm_range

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
    have h' := (hjdt.knuthEquiv.pairwise_lt_imp_map_lt_iff hf).mpr h
    refine ⟨S.toSemistandard.map f hf (map_lt_map_of_pairwise_knuthReadingWord h'), ?_,
      (standardize_map _ hf h').trans S.standardize_toSemistandard⟩
    have := jdtEquiv_bot_iff_rectify_eq.mp (hjdt.map hf h')
    simpa [hU] using this

end TauCeti.SkewSemistandardYoungTableau
