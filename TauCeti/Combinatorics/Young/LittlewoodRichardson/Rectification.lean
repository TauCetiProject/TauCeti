/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.LittlewoodRichardson.Basic
public import TauCeti.Combinatorics.Young.SkewTableau.RecordingWord
public import TauCeti.Combinatorics.Young.StandardTableau.Reading
public import TauCeti.Combinatorics.Young.StandardTableau.Skew.Rectification
import TauCeti.Combinatorics.Young.StandardTableau.Skew.Blocks

/-!
# Littlewood--Richardson coefficients count tableaux with a given rectification

The Littlewood--Richardson tableaux of shape `λ / μ` and content `ν` are the semistandard tableaux
of shape `λ / μ` whose rectification is the highest-weight tableau of shape `ν`, with the letter `i`
in every cell of row `i`
(`TauCeti.SkewSemistandardYoungTableau.rectify_eq_highestWeight_iff`). Since the number of tableaux
of shape `λ / μ` with a given rectification depends only on the shape of the rectification, **the
Littlewood--Richardson coefficient `Nat.card (LRTableau μ λ ν)` is the number of tableaux of shape
`λ / μ` with rectification `U`, for every tableau `U` of shape `ν`**
(`TauCeti.SkewSemistandardYoungTableau.natCard_rectify_eq_natCard_lrTableau`).

If `U` is standard, so are the tableaux with rectification `U`, and the coefficient is a number of
standard tableaux (`TauCeti.SkewStandardYoungTableau.natCard_rectify_eq_natCard_lrTableau`).
Grouping all standard tableaux of shape `λ / μ` by their rectification gives
`f^(λ/μ) = ∑_ν c^λ_(μν) f^ν`
(`YoungDiagram.card_skewStandardYoungTableau_eq_sum_natCard_lrTableau_mul_standardCount`).

For the row-superstandard tableau `P_ν`, which numbers the cells of `ν` row by row, the count is
realized by standardization. The standardization of the highest-weight tableau of shape `ν` is `P_ν`
(`TauCeti.LRTableau.standardize_highestWeight`), and standardization is a bijection from the
Littlewood--Richardson tableaux of shape `λ / μ` and content `ν` onto the standard tableaux of shape
`λ / μ` that rectify to `P_ν` (`TauCeti.LRTableau.standardizeEquiv`). A standard tableau `T`
rectifying to `P_ν` is recovered from the tableau `L` obtained by replacing each label of `T` by its
row in `P_ν`: restricted to the labels of one row of `P_ν`, the Knuth reading word of `T` is Knuth
equivalent to an increasing word, hence increasing, so these labels increase from left to right in
`T` and `L` is semistandard with standardization `T`. Moreover, tableaux with the same content are
jeu de taquin equivalent exactly when their standardizations are, so `L` rectifies to the
highest-weight tableau of shape `ν`.

For example, let `λ = (3, 2, 1)` and `μ = (2, 1)`. The six standard tableaux of shape `λ / μ` have
as Knuth reading words the six permutations of `0 1 2`. Two of them rectify to each of the two
standard tableaux of shape `(2, 1)`, one to the row and one to the column, and
`6 = 1 · 1 + 2 · 2 + 1 · 1`. The Littlewood--Richardson tableaux of this shape and content `(2, 1)`
have the reading words `0 0 1` and `0 1 0`. Their standardizations have the Knuth reading words
`2 0 1` and `0 2 1`, and these are the two standard tableaux of that shape rectifying to the tableau
with rows `0 1` and `2`.

No symmetric functions are used.

## Main results

* `TauCeti.SkewSemistandardYoungTableau.rectify_eq_highestWeight_iff`: the Littlewood--Richardson
  tableaux are the tableaux that rectify to a highest-weight tableau.
* `TauCeti.SkewSemistandardYoungTableau.natCard_rectify_eq_natCard_lrTableau`,
  `TauCeti.SkewStandardYoungTableau.natCard_rectify_eq_natCard_lrTableau`: the
  Littlewood--Richardson coefficient counts the semistandard, or standard, tableaux with a given
  rectification.
* `TauCeti.SkewStandardYoungTableau.natCard_robinsonSchensted_fst_eq_natCard_lrTableau`: the same
  count, with the rectification computed by Schensted insertion.
* `YoungDiagram.card_skewStandardYoungTableau_eq_sum_natCard_lrTableau_mul_standardCount`:
  the number of standard tableaux of a skew shape in terms of those of straight shapes.
* `TauCeti.SkewSemistandardYoungTableau.rectify_standardize_eq_iff_isLatticeWord`: a tableau of
  content `ν` is a Littlewood--Richardson tableau exactly when its standardization rectifies to
  `P_ν`.
* `TauCeti.LRTableau.rowKnuthReadingWord_highestWeight`: row `i` of the highest-weight tableau
  reads `ν_i` letters `i`.
* `TauCeti.LRTableau.standardizeEquiv`: standardization as a bijection.

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Sections 5.1 and 5.2.
* M. A. A. van Leeuwen, *The Littlewood--Richardson rule, and related combinatorics*, in:
  Interaction of Combinatorics and Representation Theory, MSJ Memoirs 11 (2001), 95--145,
  Theorem 1.4.4 and Corollary 2.5.3.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  Appendix 1, Theorems A1.3.1 and A1.3.3.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. The statements correspond to
  `EnumerativeCombinatorics.lrCoeff_eq_card_jdtEquiv` in
  `EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/JeuDeTaquinRule.lean`, to
  `EnumerativeCombinatorics.lrCoeff_eq_card_insertWord_readingWord` in
  `EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/InverseReadingWords.lean`, and to
  `EnumerativeCombinatorics.exists_isLRTableau_standardization_iff_jdtEquiv` in
  `EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/LRTableauCount.lean`. There the
  target is standard and the Littlewood--Richardson tableaux are recognized by their
  standardizations; here the lattice condition is compared directly with that of the rectification,
  and the bijection with the standard tableaux rectifying to `P_ν` is proved separately.
-/

public section

namespace TauCeti

open List

variable {inner outer ν : YoungDiagram}

namespace SkewSemistandardYoungTableau

/-- **The Littlewood--Richardson tableaux are the skew tableaux that rectify to a highest-weight
tableau**: a skew tableau rectifies to the highest-weight tableau of shape `ν` exactly when it has
content `ν` and its reading word is a lattice word. -/
theorem rectify_eq_highestWeight_iff {T : SkewSemistandardYoungTableau inner outer} :
    T.rectify = ⟨ν, (LRTableau.highestWeight ν).val⟩ ↔
      ⇑T.content = ν.rowLen ∧ T.readingWord.IsLatticeWord := by
  rw [← content_rectify, ← isLatticeWord_readingWord_rectify_iff]
  generalize T.rectify = U
  constructor
  · rintro rfl
    exact (LRTableau.highestWeight ν).property
  · intro h
    obtain ⟨κ, U⟩ := U
    obtain rfl : κ = ν := LRTableau.outer_eq_content ⟨U, h⟩
    exact congrArg (Sigma.mk κ) <| congrArg Subtype.val <|
      Subsingleton.elim (⟨U, h⟩ : LRTableau ⊥ κ κ) (LRTableau.highestWeight κ)

/-- **The rectification count**: for every semistandard tableau `U` of straight shape `ν`, the
Littlewood--Richardson coefficient `Nat.card (LRTableau inner outer ν)` is the number of
semistandard tableaux of shape `outer / inner` with rectification `U`. -/
theorem natCard_rectify_eq_natCard_lrTableau (U : SkewSemistandardYoungTableau ⊥ ν) :
    Nat.card {T : SkewSemistandardYoungTableau inner outer // T.rectify = ⟨ν, U⟩} =
      Nat.card (LRTableau inner outer ν) :=
  (natCard_rectify_eq_natCard_rectify U (LRTableau.highestWeight ν).val).trans <|
    Nat.card_congr <| Equiv.subtypeEquivRight fun _ => rectify_eq_highestWeight_iff

end SkewSemistandardYoungTableau

namespace SkewStandardYoungTableau

open SkewSemistandardYoungTableau

/-- **The rectification count for standard tableaux**: for every standard Young tableau `U` of shape
`ν`, the Littlewood--Richardson coefficient `Nat.card (LRTableau inner outer ν)` is the number of
standard tableaux of shape `outer / inner` with rectification `U`. -/
theorem natCard_rectify_eq_natCard_lrTableau (U : StandardYoungTableau ν) :
    Nat.card {T : SkewStandardYoungTableau inner outer //
        T.toSemistandard.rectify = ⟨ν, ((botEquiv ν).symm U).toSemistandard⟩} =
      Nat.card (LRTableau inner outer ν) := by
  rw [← SkewSemistandardYoungTableau.natCard_rectify_eq_natCard_lrTableau
    ((botEquiv ν).symm U).toSemistandard]
  refine Nat.card_congr <| ((toSemistandardEquiv inner outer).subtypeEquiv fun T => by
    rw [coe_toSemistandardEquiv_apply]).trans (Equiv.subtypeSubtypeEquivSubtype fun {T} h => ?_)
  have hcard := T.card_rectify_fst
  rw [h] at hcard
  ext k
  rw [← content_rectify, h, content_toSemistandard, ← hcard]
  simp [YoungDiagram.card]

/-- **The rectification count in terms of Schensted insertion**: for every standard Young tableau
`U` of shape `ν`, the Littlewood--Richardson coefficient `Nat.card (LRTableau inner outer ν)` is the
number of standard tableaux of shape `outer / inner` whose Knuth reading word has insertion tableau
`U`. -/
theorem natCard_robinsonSchensted_fst_eq_natCard_lrTableau (U : StandardYoungTableau ν) :
    Nat.card {T : SkewStandardYoungTableau inner outer //
        (robinsonSchensted T.toSemistandard.knuthReadingWord).1 =
          U.toRows.map (List.map Fin.val)} =
      Nat.card (LRTableau inner outer ν) := by
  simp only [← rectify_toSemistandard_eq_iff_robinsonSchensted_fst_eq,
    natCard_rectify_eq_natCard_lrTableau]

end SkewStandardYoungTableau

/-! ### Highest-weight and row-superstandard tableaux -/

/-- **A Littlewood--Richardson tableau of content `ν` rectifies to the highest-weight tableau** of
shape `ν`. -/
@[simp]
theorem LRTableau.rectify_eq (T : LRTableau inner outer ν) :
    T.val.rectify = ⟨ν, (highestWeight ν).val⟩ :=
  SkewSemistandardYoungTableau.rectify_eq_highestWeight_iff.mpr T.property

/-- **The highest-weight tableau standardizes to the row-superstandard tableau**, which numbers the
cells of `ν` row by row. -/
@[simp]
theorem LRTableau.standardize_highestWeight :
    (highestWeight ν).val.standardize =
      (SkewStandardYoungTableau.botEquiv ν).symm (StandardYoungTableau.rowSuperstandard ν) := by
  refine SkewSemistandardYoungTableau.standardize_eq_iff.mpr fun a b hab => ?_
  have ha := (Finset.mem_sdiff.mp a.property).1
  have hb := (Finset.mem_sdiff.mp b.property).1
  rw [YoungDiagram.mem_cells] at ha hb
  rw [Fin.lt_def, SkewStandardYoungTableau.botEquiv_symm_apply_val,
    SkewStandardYoungTableau.botEquiv_symm_apply_val,
    StandardYoungTableau.rowSuperstandard_apply_val,
    StandardYoungTableau.rowSuperstandard_apply_val] at hab
  simp only [highestWeight_apply, ha, hb, ↓reduceIte]
  rcases lt_trichotomy a.val.1 b.val.1 with h | h | h
  · exact .inl h
  · refine .inr ⟨h, ?_⟩
    simp only [YoungDiagram.readingIndex_def, h] at hab
    omega
  · exact absurd hab (YoungDiagram.readingIndex_lt_readingIndex_of_fst_lt hb h).not_gt

/-- **Row `i` of the highest-weight tableau of shape `ν` reads `ν_i` letters `i`.** -/
@[simp]
theorem LRTableau.rowKnuthReadingWord_highestWeight (i : ℕ) :
    (highestWeight ν).val.rowKnuthReadingWord i = replicate (ν.rowLen i) i := by
  refine eq_replicate_iff.mpr ⟨by simp, fun k hk => ?_⟩
  obtain ⟨j, -, hj, rfl⟩ := (SkewSemistandardYoungTableau.mem_rowKnuthReadingWord _).mp hk
  simp [hj]

/-! ### Standardization of Littlewood--Richardson tableaux -/

namespace SkewSemistandardYoungTableau

/-- **A tableau of content `ν` is a Littlewood--Richardson tableau exactly when its standardization
rectifies to the row-superstandard tableau** of shape `ν`, which numbers the cells of `ν` row by
row. -/
theorem rectify_standardize_eq_iff_isLatticeWord {T : SkewSemistandardYoungTableau inner outer}
    (hT : ⇑T.content = ν.rowLen) :
    T.standardize.toSemistandard.rectify = ⟨ν, ((SkewStandardYoungTableau.botEquiv ν).symm
      (StandardYoungTableau.rowSuperstandard ν)).toSemistandard⟩ ↔
      T.readingWord.IsLatticeWord := by
  rw [← and_iff_right (b := T.readingWord.IsLatticeWord) hT, ← rectify_eq_highestWeight_iff,
    ← LRTableau.standardize_highestWeight, ← jdtEquiv_bot_iff_rectify_eq,
    ← jdtEquiv_bot_iff_rectify_eq]
  exact jdtEquiv_standardize_iff
    (DFunLike.coe_injective (hT.trans (LRTableau.highestWeight ν).property.1.symm))

end SkewSemistandardYoungTableau

namespace SkewStandardYoungTableau

/-- **A standard skew tableau rectifying to the row-superstandard tableau of shape `ν` is the
standardization of a Littlewood--Richardson tableau of content `ν`.** -/
theorem exists_lrTableau_standardize_eq (T : SkewStandardYoungTableau inner outer)
    (h : T.toSemistandard.rectify = ⟨ν, ((botEquiv ν).symm
      (StandardYoungTableau.rowSuperstandard ν)).toSemistandard⟩) :
    ∃ L : LRTableau inner outer ν, L.val.standardize = T := by
  have hk := h
  rw [← SkewSemistandardYoungTableau.jdtEquiv_bot_iff_rectify_eq,
    SkewSemistandardYoungTableau.jdtEquiv_iff_knuthEquiv] at hk
  dsimp only at hk
  have hcard : outer.card - inner.card = ν.card := by
    rw [← T.toSemistandard.card_rectify_fst, h]
  obtain ⟨L, hL, rfl⟩ := (T.exists_content_eq_standardize_eq_iff_knuthEquiv
    (S := (LRTableau.highestWeight ν).val) (by simpa [YoungDiagram.card] using hcard.le)).mpr
      fun k => LRTableau.standardize_highestWeight ▸ hk.filter_mem Set.ordConnected_Ico
  have hL : ⇑L.content = ν.rowLen := hL ▸ (LRTableau.highestWeight ν).property.1
  exact ⟨⟨L, hL, (SkewSemistandardYoungTableau.rectify_standardize_eq_iff_isLatticeWord hL).mp h⟩,
    rfl⟩

end SkewStandardYoungTableau

namespace LRTableau

/-- **The standardization of a Littlewood--Richardson tableau of content `ν` rectifies to the
row-superstandard tableau** of shape `ν`. -/
@[simp]
theorem rectify_standardize (L : LRTableau inner outer ν) :
    L.val.standardize.toSemistandard.rectify = ⟨ν, ((SkewStandardYoungTableau.botEquiv ν).symm
      (StandardYoungTableau.rowSuperstandard ν)).toSemistandard⟩ :=
  (SkewSemistandardYoungTableau.rectify_standardize_eq_iff_isLatticeWord L.property.1).mpr
    L.property.2

/-- **Standardization of Littlewood--Richardson tableaux**: standardization is a bijection from the
Littlewood--Richardson tableaux of shape `outer / inner` and content `ν` onto the standard tableaux
of shape `outer / inner` that rectify to the row-superstandard tableau of shape `ν`. -/
noncomputable def standardizeEquiv (inner outer ν : YoungDiagram) :
    LRTableau inner outer ν ≃ {T : SkewStandardYoungTableau inner outer //
      T.toSemistandard.rectify = ⟨ν, ((SkewStandardYoungTableau.botEquiv ν).symm
        (StandardYoungTableau.rowSuperstandard ν)).toSemistandard⟩} :=
  Equiv.ofBijective
    (fun L => ⟨L.val.standardize, L.rectify_standardize⟩)
    ⟨fun L L' h => Subtype.ext <| SkewSemistandardYoungTableau.eq_of_standardize_eq_of_content_eq
        (congrArg Subtype.val h) (DFunLike.coe_injective (L.property.1.trans L'.property.1.symm)),
      fun T => (T.val.exists_lrTableau_standardize_eq T.property).imp fun _ h => Subtype.ext h⟩

/-- The bijection `TauCeti.LRTableau.standardizeEquiv` is standardization. -/
@[simp]
theorem coe_standardizeEquiv_apply (L : LRTableau inner outer ν) :
    (standardizeEquiv inner outer ν L : SkewStandardYoungTableau inner outer) =
      L.val.standardize :=
  (rfl)

/-- The Littlewood--Richardson tableau that `TauCeti.LRTableau.standardizeEquiv` recovers from a
standard tableau `T` has standardization `T`. -/
@[simp]
theorem standardize_standardizeEquiv_symm (T : {T : SkewStandardYoungTableau inner outer //
      T.toSemistandard.rectify = ⟨ν, ((SkewStandardYoungTableau.botEquiv ν).symm
        (StandardYoungTableau.rowSuperstandard ν)).toSemistandard⟩}) :
    ((standardizeEquiv inner outer ν).symm T).val.standardize = T.val := by
  rw [← coe_standardizeEquiv_apply, Equiv.apply_symm_apply]

end LRTableau

end TauCeti

namespace YoungDiagram

open TauCeti SkewStandardYoungTableau

/-- **Counting standard skew tableaux by the shape of their rectifications**:
`f^(λ/μ) = ∑_ν c^λ_(μν) f^ν`, where `ν` runs over the partitions of `|λ| - |μ|`. Both sides vanish
unless `μ ≤ λ`. -/
theorem card_skewStandardYoungTableau_eq_sum_natCard_lrTableau_mul_standardCount
    (inner outer : YoungDiagram) :
    Fintype.card (SkewStandardYoungTableau inner outer) =
      ∑ ν : (outer.card - inner.card).Partition,
        Nat.card (LRTableau inner outer (.ofPartition ν)) * standardCount (.ofPartition ν) := by
  -- Every standard skew tableau has exactly one rectification, and that is a standard tableau.
  let R : (Σ ν : (outer.card - inner.card).Partition, StandardYoungTableau (.ofPartition ν)) →
      Σ κ, SkewSemistandardYoungTableau ⊥ κ :=
    Sigma.map ofPartition fun _ U => ((botEquiv _).symm U).toSemistandard
  have hR : Function.Injective R := ofPartition_injective.sigma_map fun _ =>
    toSemistandard_injective.comp (botEquiv _).symm.injective
  have hex (T : SkewStandardYoungTableau inner outer) : ∃ U, R U = T.toSemistandard.rectify := by
    obtain ⟨U, hU⟩ := T.exists_rectify_toSemistandard_eq
    have hcard := T.toSemistandard.card_rectify_fst
    generalize T.toSemistandard.rectify = V at U hU hcard
    obtain ⟨κ, V⟩ := V
    obtain ⟨ν, rfl⟩ : ∃ ν : (outer.card - inner.card).Partition, .ofPartition ν = κ :=
      ⟨_, ofPartition_toPartition hcard⟩
    exact ⟨⟨ν, U⟩, hU.symm⟩
  choose r hr using hex
  rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (Equiv.sigmaFiberEquiv r), Nat.card_sigma,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have h (U : StandardYoungTableau (.ofPartition ν)) :
      Nat.card {T : SkewStandardYoungTableau inner outer // r T = ⟨ν, U⟩} =
        Nat.card (LRTableau inner outer (.ofPartition ν)) := by
    rw [← natCard_rectify_eq_natCard_lrTableau U]
    exact Nat.card_congr <| Equiv.subtypeEquivRight fun T => by
      rw [← hR.eq_iff, hr]
      simp only [R, Sigma.map]
  simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul, standardCount_def, mul_comm]

end YoungDiagram
