/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.SkewTableau.Slide.Rectification
public import TauCeti.Combinatorics.Young.StandardTableau.Skew.KnuthReadingWord

/-!
# Slides, rectification and descents of standard skew tableaux

Inward jeu de taquin slides preserve the content of a semistandard skew tableau. So a slide of a
standard skew tableau is again standard (`TauCeti.SkewStandardYoungTableau.slide`), and so is its
rectification, which is a standard Young tableau (`TauCeti.SkewStandardYoungTableau.rectify`).

A label `k` of a standard skew tableau is a descent if `k + 1` lies in a strictly lower row than
`k`, that is, if the Knuth reading word has `k + 1` before `k`. Knuth equivalence does not change
the order of the letters `k` and `k + 1` in such a word. So jeu de taquin equivalent standard
tableaux have the same descents, whatever their shapes
(`TauCeti.SkewStandardYoungTableau.descents_eq_of_jdtEquiv`). In particular a slide does not change
the descents, and a standard skew tableau has the descents of its rectification.

For example, the tableau of shape `(2, 1) / (1)` with rows `· 1` and `0` has no descent, and it
rectifies to the row `0 1`. With the two labels exchanged it has the descent `0`, and it rectifies
to the column with entries `0` and `1`, which has the descent `0` as well.

## Main definitions

* `TauCeti.SkewStandardYoungTableau.slide`: the inward slide of a standard skew tableau into a
  corner of the inner diagram.
* `TauCeti.SkewStandardYoungTableau.rectify`: the rectification of a standard skew tableau.

## Main results

* `TauCeti.SkewStandardYoungTableau.toSemistandard_slide`,
  `TauCeti.SkewStandardYoungTableau.toSemistandard_rectify`: both operations are those of the
  underlying semistandard tableau.
* `TauCeti.SkewStandardYoungTableau.jdtEquiv_iff_rectify_eq`: standard skew tableaux are jeu de
  taquin equivalent exactly when they have the same rectification.
* `TauCeti.SkewStandardYoungTableau.descents_eq_of_jdtEquiv`: jeu de taquin equivalent standard skew
  tableaux have the same descents.
* `TauCeti.SkewStandardYoungTableau.descents_slide`,
  `TauCeti.SkewStandardYoungTableau.descents_rectify`: a slide preserves the descents, and so does
  rectification.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999),
  Appendix 1 (by S. Fomin), Section A1.3, p. 431.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. The invariance of the descents and its proof
  by reading words follow `EnumerativeCombinatorics.skewSytDescentSet_eq_of_jdtEquiv` in
  `EnumerativeCombinatorics/YoungTableau/JeuDeTaquin/DescentSet.lean`.
-/

public section

namespace TauCeti.SkewStandardYoungTableau

open List YoungDiagram SkewSemistandardYoungTableau

variable {inner outer inner' outer' : YoungDiagram}

/-! ### Slides -/

/-- The **inward slide** of a standard skew tableau into a corner `b` of its inner diagram: the
standard tableau with the entries of the slide `TauCeti.SkewSemistandardYoungTableau.slide` of the
underlying semistandard tableau. -/
noncomputable def slide (T : SkewStandardYoungTableau inner outer) {b : ℕ × ℕ}
    (hb : inner.IsCorner b) :
    SkewStandardYoungTableau (inner.erase b) (outer.erase (T.toSemistandard.slideHole b)) :=
  (toSemistandardEquiv _ _).symm ⟨T.toSemistandard.slide hb,
    T.coe_content_eq_of_content_eq (T.toSemistandard.content_slide hb)⟩

/-- Slides commute with forgetting that a skew tableau is standard. -/
@[simp]
theorem toSemistandard_slide (T : SkewStandardYoungTableau inner outer) {b : ℕ × ℕ}
    (hb : inner.IsCorner b) : (T.slide hb).toSemistandard = T.toSemistandard.slide hb := by
  rw [slide, toSemistandard_toSemistandardEquiv_symm_apply]

/-- The labels of the slid tableau are the entries of the slide of the underlying semistandard
tableau. -/
@[simp]
theorem slide_apply_val (T : SkewStandardYoungTableau inner outer) {b : ℕ × ℕ}
    (hb : inner.IsCorner b)
    (c : ↥((outer.erase (T.toSemistandard.slideHole b)).cells \ (inner.erase b).cells)) :
    (T.slide hb c : ℕ) = T.toSemistandard.slide hb c.val.1 c.val.2 := by
  rw [← toSemistandard_apply, toSemistandard_slide]

/-! ### Rectification -/

/-- The **rectification** of a standard skew tableau: the standard Young tableau with the entries of
the rectification `TauCeti.SkewSemistandardYoungTableau.rectify` of the underlying semistandard
tableau. -/
noncomputable def rectify (T : SkewStandardYoungTableau inner outer) :
    Σ μ, StandardYoungTableau μ :=
  ⟨T.toSemistandard.rectify.1, botEquiv _ <| (toSemistandardEquiv _ _).symm
    ⟨T.toSemistandard.rectify.2, T.coe_content_eq_of_content_eq T.toSemistandard.content_rectify⟩⟩

/-- Rectification commutes with forgetting that a skew tableau is standard. -/
@[simp]
theorem toSemistandard_rectify (T : SkewStandardYoungTableau inner outer) :
    (⟨T.rectify.1, ((botEquiv _).symm T.rectify.2).toSemistandard⟩ :
      Σ μ, SkewSemistandardYoungTableau ⊥ μ) = T.toSemistandard.rectify := by
  rw [rectify, Equiv.symm_apply_apply, toSemistandard_toSemistandardEquiv_symm_apply]

/-- The reading word of the rectification of a standard skew tableau, as a word of natural numbers,
is Knuth equivalent to the Knuth reading word of the tableau. -/
theorem knuthEquiv_rowsKnuthReadingWord_toRows_rectify (T : SkewStandardYoungTableau inner outer) :
    KnuthEquiv (T.rectify.2.toRows.rowsKnuthReadingWord.map Fin.val)
      T.toSemistandard.knuthReadingWord := by
  have h := T.toSemistandard.knuthEquiv_knuthReadingWord_rectify
  rwa [← toSemistandard_rectify, knuthReadingWord_toSemistandard_botEquiv_symm] at h

/-- The shape of the rectification is that of the rectification of the underlying semistandard
tableau. -/
theorem rectify_fst (T : SkewStandardYoungTableau inner outer) :
    T.rectify.1 = T.toSemistandard.rectify.1 :=
  congrArg Sigma.fst T.toSemistandard_rectify

/-- The rectification has as many cells as the skew tableau. -/
@[simp]
theorem card_rectify_fst (T : SkewStandardYoungTableau inner outer) :
    T.rectify.1.card = outer.card - inner.card := by
  rw [rectify_fst, SkewSemistandardYoungTableau.card_rectify_fst]

/-- A standard Young tableau is the rectification of a standard skew tableau exactly when this holds
for the underlying semistandard tableaux. -/
theorem rectify_eq_iff {T : SkewStandardYoungTableau inner outer}
    {U : Σ μ, StandardYoungTableau μ} :
    T.rectify = U ↔
      T.toSemistandard.rectify = ⟨U.1, ((botEquiv _).symm U.2).toSemistandard⟩ := by
  have hinj : Function.Injective fun U : Σ μ, StandardYoungTableau μ =>
      (⟨U.1, ((botEquiv _).symm U.2).toSemistandard⟩ : Σ μ, SkewSemistandardYoungTableau ⊥ μ) :=
    Function.injective_id.sigma_map fun μ =>
      toSemistandard_injective.comp (botEquiv μ).symm.injective
  rw [← T.toSemistandard_rectify]
  exact hinj.eq_iff.symm

/-- **Standard skew tableaux are jeu de taquin equivalent exactly when they have the same
rectification.** -/
theorem jdtEquiv_iff_rectify_eq {S : SkewStandardYoungTableau inner outer}
    {T : SkewStandardYoungTableau inner' outer'} :
    JdtEquiv ⟨_, _, S.toSemistandard⟩ ⟨_, _, T.toSemistandard⟩ ↔ S.rectify = T.rectify := by
  rw [rectify_eq_iff, toSemistandard_rectify, SkewSemistandardYoungTableau.jdtEquiv_iff_rectify_eq]

/-- An inward slide does not change the rectification. -/
@[simp]
theorem rectify_slide (T : SkewStandardYoungTableau inner outer) {b : ℕ × ℕ}
    (hb : inner.IsCorner b) : (T.slide hb).rectify = T.rectify := by
  rw [rectify_eq_iff, toSemistandard_slide, SkewSemistandardYoungTableau.rectify_slide,
    toSemistandard_rectify]

/-- A standard skew tableau with empty inner diagram is its own rectification. -/
@[simp]
theorem rectify_bot {μ : YoungDiagram} (T : SkewStandardYoungTableau ⊥ μ) :
    T.rectify = ⟨μ, botEquiv μ T⟩ := by
  rw [rectify_eq_iff, SkewSemistandardYoungTableau.rectify_bot, Equiv.symm_apply_apply]

/-- A standard skew tableau whose inner diagram is empty is its own rectification, as an equality of
standard skew tableaux of any shape. -/
theorem sigma_rectify_eq_self (T : SkewStandardYoungTableau inner outer) (h : inner = ⊥) :
    (⟨⊥, T.rectify.1, (botEquiv _).symm T.rectify.2⟩ :
      Σ inner outer, SkewStandardYoungTableau inner outer) = ⟨inner, outer, T⟩ := by
  subst h
  rw [rectify_bot, Equiv.symm_apply_apply]

/-! ### Descents -/

/-- **Jeu de taquin equivalent standard skew tableaux have the same descents**, whatever their
shapes. -/
theorem descents_eq_of_jdtEquiv {S : SkewStandardYoungTableau inner outer}
    {T : SkewStandardYoungTableau inner' outer'}
    (h : JdtEquiv ⟨_, _, S.toSemistandard⟩ ⟨_, _, T.toSemistandard⟩) :
    S.descents = T.descents := by
  ext k
  rw [mem_descents_iff_pair_sublist, mem_descents_iff_pair_sublist]
  exact h.knuthEquiv.pair_sublist_iff (Order.covBy_add_one k)

/-- **A slide preserves the descents** of a standard skew tableau. -/
@[simp]
theorem descents_slide (T : SkewStandardYoungTableau inner outer) {b : ℕ × ℕ}
    (hb : inner.IsCorner b) : (T.slide hb).descents = T.descents :=
  descents_eq_of_jdtEquiv (jdtEquiv_iff_rectify_eq.mpr (T.rectify_slide hb))

/-- **A standard skew tableau has the descents of its rectification.** -/
@[simp]
theorem descents_rectify (T : SkewStandardYoungTableau inner outer) :
    T.rectify.2.descents = T.descents := by
  rw [← descents_botEquiv_symm]
  refine descents_eq_of_jdtEquiv (jdtEquiv_iff_rectify_eq.mpr ?_)
  rw [rectify_bot, Equiv.apply_symm_apply]

end TauCeti.SkewStandardYoungTableau
