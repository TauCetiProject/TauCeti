/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.SkewTableau.Slide.LocalRule
public import TauCeti.Combinatorics.Young.StandardTableau.Skew.Chain
public import TauCeti.Combinatorics.Young.StandardTableau.Skew.Slide

/-!
# Growth diagrams of jeu de taquin slides

Let `T` be a semistandard tableau of skew shape `outer / inner`. To rectify it one slides into all
cells of `inner`, one corner at a time. A standard tableau `R` of shape `inner` prescribes the
order: the first slide goes into the cell with the largest label of `R`, the next one into the cell
with the second largest label, and so on. Let `T₀ = T, T₁, T₂, …` be the tableaux obtained in this
way (`TauCeti.SkewSemistandardYoungTableau.slideSeq`). With `M = inner.card`, the tableau `T_M` is
the rectification of `T`, whatever `R` is.

The **growth diagram** of `T` and `R` is the array of Young diagrams `G(k, j)`, where `G(k, j)`
consists of the inner diagram of `T_k` and the cells of `T_k` with entry below `j`
(`TauCeti.SkewSemistandardYoungTableau.slideGrowth`). If `T` is standard with `N` cells, then:

* `G(0, ·)` is the chain of diagrams of `T`, `G(M, ·)` is that of the rectification of `T`, and
  `G(·, 0)` is that of `R` read backwards;
* for `k < M` the diagram `G(k, j)` has one cell more than `G(k + 1, j)`, and for `j < N` the
  diagram `G(k, j + 1)` has one cell more than `G(k, j)`;
* for `k < M` and `j < N` the **local rule** holds: the diagrams strictly between `G(k + 1, j)` and
  `G(k, j + 1)` in Young's lattice are exactly `G(k, j)` and `G(k + 1, j + 1)`, which may coincide.

So the two chains `G(0, ·)` and `G(·, 0)` determine the whole diagram, and so do `G(M, ·)` and
`G(·, N)`, because the local rule does not change when the two middle diagrams are exchanged. For a
semistandard tableau the two statements about `j` hold for each letter `j` that occurs once.

For example, let `T` have the rows `· 1` and `0 2`, and let `R` be the tableau with one cell. The
rows of the growth diagram, given by row lengths, are `(1), (1,1), (2,1), (2,2)` for `k = 0` and
`∅, (1), (2), (2,1)` for `k = 1`; the second one is the chain of the rectification `0 1 / 2`.

## Main definitions

* `TauCeti.SkewSemistandardYoungTableau.slideSeq`: the tableaux obtained by sliding in the order
  given by a standard tableau.
* `TauCeti.SkewSemistandardYoungTableau.slideGrowth`,
  `TauCeti.SkewStandardYoungTableau.slideGrowth`: the growth diagram of a semistandard and of a
  standard skew tableau.

## Main results

* `TauCeti.SkewSemistandardYoungTableau.exists_slideSeq_succ_eq_slide`: for
  `k < inner.card` the tableau at `k + 1` is a slide of the one at `k`.
* `TauCeti.SkewSemistandardYoungTableau.slideSeq_of_card_le`: the sequence ends in the
  rectification.
* `TauCeti.SkewStandardYoungTableau.slideGrowth_zero_left`,
  `TauCeti.SkewStandardYoungTableau.slideGrowth_zero_right`,
  `TauCeti.SkewStandardYoungTableau.slideGrowth_of_card_le`,
  `TauCeti.SkewStandardYoungTableau.slideGrowth_eq_outer`: the four sides of the growth diagram.
* `TauCeti.SkewStandardYoungTableau.covBy_and_covBy_slideGrowth_iff`: the local rule.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999),
  Appendix 1 (by S. Fomin), Section A1.2, pp. 422--425, with the local rule in
  Proposition A1.2.7.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. The sequence of slides and the growth
  diagram are `EnumerativeCombinatorics.slideSeq` and `EnumerativeCombinatorics.jdtGrowth` in
  `EnumerativeCombinatorics/Definitions.lean`, with the order of the slides given there by a list of
  cells. In `EnumerativeCombinatorics/YoungTableau/JeuDeTaquin/`,
  `EnumerativeCombinatorics.slideSeq_length_eq_rectify` in `SlideSequence.lean` corresponds to
  `TauCeti.SkewSemistandardYoungTableau.slideSeq_of_card_le`,
  `EnumerativeCombinatorics.jdtGrowth_cover` in `GrowthDiagramShape.lean` to the two statements on
  neighbouring diagrams, and `EnumerativeCombinatorics.jdtGrowth_localRule` in
  `GrowthLocalRule.lean` to
  `TauCeti.SkewStandardYoungTableau.covBy_and_covBy_slideGrowth_iff`. As there, the
  statements on neighbouring diagrams and the local rule are deduced from the corresponding ones for
  a single slide. There the tableaux are standard.
-/

public section

namespace TauCeti

open YoungDiagram Relation

namespace SkewSemistandardYoungTableau

variable {inner outer : YoungDiagram} {j k : ℕ}

/-! ### The slides of a tableau in the order of a standard tableau -/

/-- **The slides of a skew tableau `T` in the order given by a standard tableau `R`** of the shape
of its inner diagram. The term at `k` is obtained from `T` by `k` inward slides, into the cells of
the inner diagram with the `k` largest labels of `R`, in decreasing order of the labels. For
`inner.card ≤ k` the term is the last tableau reached, of straight shape. -/
noncomputable def slideSeq {inner outer : YoungDiagram}
    (T : SkewSemistandardYoungTableau inner outer) (R : StandardYoungTableau inner) :
    ℕ → Σ inner outer, SkewSemistandardYoungTableau inner outer
  | 0 => ⟨_, _, T⟩
  | k + 1 =>
    if h : 0 < inner.card then
      (T.slide (R.isCorner_maxCell h)).slideSeq
        (R.restrict (R.isCorner_maxCell h) (R.apply_maxCell h)) k
    else ⟨_, _, T⟩

variable (T : SkewSemistandardYoungTableau inner outer) (R : StandardYoungTableau inner)

/-- The sequence of slides starts with the tableau itself. -/
@[simp]
theorem slideSeq_zero : T.slideSeq R 0 = ⟨_, _, T⟩ := by
  rw [slideSeq]

/-- The tableau reached by `k + 1` slides in the order of `R` is reached by `k` slides from the
slide of `T` into the cell with the largest label of `R`, in the order of `R` without this cell. -/
theorem slideSeq_succ (h : 0 < inner.card) (k : ℕ) :
    T.slideSeq R (k + 1) = (T.slide (R.isCorner_maxCell h)).slideSeq
      (R.restrict (R.isCorner_maxCell h) (R.apply_maxCell h)) k := by
  rw [slideSeq, dite_eq_left h]

/-- **For `k < inner.card` the tableau at `k + 1` is a slide of the one at `k`.** The slide goes
into the cell `c` of the inner diagram whose label in `R` is the largest one apart from the `k`
labels already used. -/
theorem exists_slideSeq_succ_eq_slide {c : ℕ × ℕ} (hc : c ∈ inner)
    (hk : (R ⟨c, hc⟩ : ℕ) + k + 1 = inner.card) :
    ∃ hb : (T.slideSeq R k).1.IsCorner c,
      T.slideSeq R (k + 1) = ⟨_, _, (T.slideSeq R k).2.2.slide hb⟩ := by
  have h : 0 < inner.card := by omega
  induction k generalizing inner outer with
  | zero =>
    obtain rfl := (R.maxCell_eq_iff h hc).mpr hk
    simp only [T.slideSeq_succ R h, slideSeq_zero]
    exact ⟨R.isCorner_maxCell h, rfl⟩
  | succ k ih =>
    have hb := R.isCorner_maxCell h
    have hcard := hb.card_erase
    have hcb : c ≠ R.maxCell h := fun he => by
      have := (R.maxCell_eq_iff h hc).mp he.symm
      omega
    rw [T.slideSeq_succ R h (k + 1), T.slideSeq_succ R h k]
    refine ih _ _ (hb.mem_erase_iff.mpr ⟨hc, hcb⟩) ?_ (by omega)
    rw [StandardYoungTableau.restrict_apply_val]
    dsimp only
    omega

/-- Inward slides lead from a skew tableau to each tableau of the sequence. -/
theorem reflTransGen_inwardSlide_slideSeq (k : ℕ) :
    ReflTransGen InwardSlide ⟨_, _, T⟩ (T.slideSeq R k) := by
  induction k generalizing inner outer with
  | zero => rw [slideSeq_zero]
  | succ k ih =>
    by_cases h : 0 < inner.card
    · rw [T.slideSeq_succ R h]
      exact .head (.slide T _) (ih _ _)
    · rw [slideSeq, dite_eq_right h]

/-- All tableaux of the sequence have the same rectification. -/
@[simp]
theorem rectify_slideSeq (k : ℕ) : (T.slideSeq R k).2.2.rectify = T.rectify :=
  (jdtEquiv_iff_rectify_eq.mp (T.reflTransGen_inwardSlide_slideSeq R k).jdtEquiv).symm

/-- All tableaux of the sequence have the same content. -/
@[simp]
theorem content_slideSeq (k : ℕ) : (T.slideSeq R k).2.2.content = T.content :=
  (T.reflTransGen_inwardSlide_slideSeq R k).jdtEquiv.content_eq.symm

/-- **The inner diagrams of the sequence** are the diagrams of the chain of `R`, read backwards:
after `k` slides the cells with the `k` largest labels of `R` have been removed. -/
@[simp]
theorem slideSeq_fst (k : ℕ) : (T.slideSeq R k).1 =
    ((SkewStandardYoungTableau.botEquiv inner).symm R).initialDiagram (inner.card - k) := by
  induction k generalizing inner outer with
  | zero => simp
  | succ k ih =>
    by_cases h : 0 < inner.card
    · have hb := R.isCorner_maxCell h
      have hcard := hb.card_erase
      rw [T.slideSeq_succ R h, ih]
      ext c
      have hmax (hc : c ∈ inner) := R.maxCell_eq_iff h hc
      simp only [mem_cells, SkewStandardYoungTableau.mem_initialDiagram_botEquiv_symm,
        StandardYoungTableau.restrict_apply_val, hb.mem_erase_iff]
      grind
    · rw [slideSeq, dite_eq_right h, SkewStandardYoungTableau.initialDiagram_eq_outer _ (by omega)]

/-- **The sequence of slides ends in the rectification**, whatever the order of the slides. -/
@[simp]
theorem slideSeq_of_card_le (h : inner.card ≤ k) : T.slideSeq R k = ⟨⊥, T.rectify⟩ := by
  have hfst := T.slideSeq_fst R k
  have hT := T.reflTransGen_inwardSlide_slideSeq R k
  rw [Nat.sub_eq_zero_of_le h, SkewStandardYoungTableau.initialDiagram_zero] at hfst
  generalize T.slideSeq R k = S at *
  obtain ⟨μ, S⟩ := S
  obtain rfl : μ = ⊥ := hfst
  rw [reflTransGen_inwardSlide_bot_iff_rectify_eq.mp hT]

/-! ### The growth diagram -/

/-- **The growth diagram of jeu de taquin** of a skew tableau `T` and a slide order `R`: the diagram
at `(k, j)` consists of the inner diagram and the cells with entry below `j` of the tableau obtained
from `T` by the first `k` slides in the order of `R`. -/
noncomputable def slideGrowth (k j : ℕ) : YoungDiagram :=
  (T.slideSeq R k).2.2.splitShape j

/-- The defining equation of the growth diagram. -/
theorem slideGrowth_def (k j : ℕ) : T.slideGrowth R k j = (T.slideSeq R k).2.2.splitShape j :=
  (rfl)

/-- The first row of the growth diagram consists of the split shapes of the tableau. -/
@[simp]
theorem slideGrowth_zero_left (j : ℕ) : T.slideGrowth R 0 j = T.splitShape j := by
  rw [slideGrowth_def, slideSeq_zero]

/-- The first column of the growth diagram is the chain of the slide order, read backwards. -/
@[simp]
theorem slideGrowth_zero_right (k : ℕ) : T.slideGrowth R k 0 =
    ((SkewStandardYoungTableau.botEquiv inner).symm R).initialDiagram (inner.card - k) := by
  rw [slideGrowth_def, splitShape_zero, slideSeq_fst]

/-- After all slides, the rows of the growth diagram consist of the split shapes of the
rectification. -/
@[simp]
theorem slideGrowth_of_card_le (h : inner.card ≤ k) (j : ℕ) :
    T.slideGrowth R k j = T.rectify.2.splitShape j := by
  rw [slideGrowth_def, slideSeq_of_card_le T R h]

/-- When all letters of the tableau are below `j`, the diagrams in column `j` of the growth diagram
are the outer diagrams of the sequence of slides. -/
theorem slideGrowth_eq_outer (k : ℕ) (h : ∀ i ∈ T.content.support, i < j) :
    T.slideGrowth R k j = (T.slideSeq R k).2.1 := by
  refine splitShape_eq_outer _ fun c hc => h _ ?_
  rw [← T.content_slideSeq R k, Finsupp.mem_support_iff]
  exact ((T.slideSeq R k).2.2.content_apply_pos hc).ne'

/-- The diagram at `(k, j)` has one cell for each cell of the inner diagram that is not among the
first `k` in the slide order, and one for each occurrence of a letter below `j`. -/
@[simp]
theorem card_slideGrowth (k j : ℕ) : (T.slideGrowth R k j).card =
    inner.card - k + ∑ i ∈ Finset.range j, T.content i := by
  induction j with
  | zero => simp [YoungDiagram.card]
  | succ j ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, slideGrowth_def, slideGrowth_def,
      card_splitShape_succ, content_slideSeq]

/-- A step to the right in the growth diagram is a cover in Young's lattice exactly when the letter
occurs once. -/
@[simp]
theorem slideGrowth_covBy_succ_right_iff :
    T.slideGrowth R k j ⋖ T.slideGrowth R k (j + 1) ↔ T.content j = 1 := by
  rw [slideGrowth_def, slideGrowth_def, splitShape_covBy_succ_iff, content_slideSeq]

/-- For `k < inner.card` the rows `k` and `k + 1` of the growth diagram consist of the split shapes
of a tableau with the content of `T` and of a slide of this tableau. -/
private theorem exists_slideGrowth_eq (hk : k < inner.card) :
    ∃ (inner' outer' : YoungDiagram) (S : SkewSemistandardYoungTableau inner' outer') (b : ℕ × ℕ)
      (hb : inner'.IsCorner b), S.content = T.content ∧
      (∀ j, T.slideGrowth R k j = S.splitShape j) ∧
        ∀ j, T.slideGrowth R (k + 1) j = (S.slide hb).splitShape j := by
  obtain ⟨⟨c, hc⟩, hRc⟩ := R.toTableau.surjective ⟨inner.card - 1 - k, by omega⟩
  obtain ⟨hb, h⟩ := T.exists_slideSeq_succ_eq_slide R (k := k) hc (by
    rw [← StandardYoungTableau.toTableau_apply, hRc]
    dsimp only
    omega)
  exact ⟨_, _, _, _, hb, T.content_slideSeq R k, T.slideGrowth_def R k,
    fun j => by rw [slideGrowth_def, h]⟩

/-- **Each slide removes one cell** from every diagram of the growth diagram: for `k < inner.card`
the diagram at `(k, j)` covers the one at `(k + 1, j)` in Young's lattice. -/
theorem slideGrowth_succ_left_covBy (hk : k < inner.card) (j : ℕ) :
    T.slideGrowth R (k + 1) j ⋖ T.slideGrowth R k j := by
  obtain ⟨_, _, S, b, hb, -, h, h'⟩ := T.exists_slideGrowth_eq R hk
  rw [h, h']
  exact S.splitShape_slide_covBy hb j

/-- **The local rule for a letter that occurs once** in a semistandard skew tableau: for
`k < inner.card` and a letter `j` that occurs once, the diagrams strictly between those at
`(k + 1, j)` and `(k, j + 1)` in the growth diagram are exactly the diagrams at `(k, j)` and
`(k + 1, j + 1)`, which may coincide. -/
theorem covBy_and_covBy_slideGrowth_iff (hk : k < inner.card) (hj : T.content j = 1)
    (κ : YoungDiagram) :
    T.slideGrowth R (k + 1) j ⋖ κ ∧ κ ⋖ T.slideGrowth R k (j + 1) ↔
      κ = T.slideGrowth R k j ∨ κ = T.slideGrowth R (k + 1) (j + 1) := by
  obtain ⟨_, _, S, b, hb, hS, h, h'⟩ := T.exists_slideGrowth_eq R hk
  simp only [h, h']
  exact S.covBy_and_covBy_splitShape_slide_iff hb (hS ▸ hj) κ

end SkewSemistandardYoungTableau

/-! ### The growth diagram of a standard tableau -/

namespace SkewStandardYoungTableau

variable {inner outer : YoungDiagram} (T : SkewStandardYoungTableau inner outer)
  (R : StandardYoungTableau inner) {j k : ℕ}

/-- **The growth diagram of jeu de taquin** of a standard skew tableau `T` and a slide order `R`:
the diagram at `(k, j)` consists of the inner diagram and the cells labelled below `j` of the
tableau obtained from `T` by the first `k` slides in the order of `R`. -/
noncomputable def slideGrowth (k j : ℕ) : YoungDiagram :=
  T.toSemistandard.slideGrowth R k j

/-- The growth diagram of a standard skew tableau is that of the underlying semistandard tableau. -/
theorem slideGrowth_def (k j : ℕ) : T.slideGrowth R k j = T.toSemistandard.slideGrowth R k j :=
  (rfl)

/-- **The first row of the growth diagram** is the chain of the tableau. -/
@[simp]
theorem slideGrowth_zero_left (j : ℕ) : T.slideGrowth R 0 j = T.initialDiagram j := by
  rw [slideGrowth_def, SkewSemistandardYoungTableau.slideGrowth_zero_left, initialDiagram_def]

/-- **The first column of the growth diagram** is the chain of the slide order, read backwards. -/
@[simp]
theorem slideGrowth_zero_right (k : ℕ) :
    T.slideGrowth R k 0 = ((botEquiv inner).symm R).initialDiagram (inner.card - k) :=
  T.toSemistandard.slideGrowth_zero_right R k

/-- **The last row of the growth diagram**, at `k = inner.card`, is the chain of the rectification.
So are all rows after it. -/
@[simp]
theorem slideGrowth_of_card_le (h : inner.card ≤ k) (j : ℕ) :
    T.slideGrowth R k j = ((botEquiv _).symm T.rectify.2).initialDiagram j := by
  rw [slideGrowth_def, SkewSemistandardYoungTableau.slideGrowth_of_card_le _ _ h,
    ← toSemistandard_rectify, initialDiagram_def]

/-- **The last column of the growth diagram**, for `j` the number of labels or larger, consists of
the outer diagrams of the sequence of slides. -/
theorem slideGrowth_eq_outer (k : ℕ) (hj : outer.card - inner.card ≤ j) :
    T.slideGrowth R k j = (T.toSemistandard.slideSeq R k).2.1 :=
  T.toSemistandard.slideGrowth_eq_outer R k fun i hi => by
    grind [content_toSemistandard]

/-- The diagram at `(k, j)` has one cell for each cell of the inner diagram that is not among the
first `k` in the slide order, and one for each label below `j`. -/
@[simp]
theorem card_slideGrowth (k j : ℕ) : (T.slideGrowth R k j).card =
    inner.card - k + min j (outer.card - inner.card) := by
  have hfilter : {i ∈ Finset.range j | i < outer.card - inner.card} =
      Finset.range (min j (outer.card - inner.card)) := by
    ext
    simp
  simp [slideGrowth_def, hfilter]

/-- **Each slide removes one cell** from every diagram of the growth diagram: for `k < inner.card`
the diagram at `(k, j)` covers the one at `(k + 1, j)` in Young's lattice. -/
theorem slideGrowth_succ_left_covBy (hk : k < inner.card) (j : ℕ) :
    T.slideGrowth R (k + 1) j ⋖ T.slideGrowth R k j :=
  T.toSemistandard.slideGrowth_succ_left_covBy R hk j

/-- **Each label adds one cell** to the diagrams of a row of the growth diagram. -/
theorem slideGrowth_covBy_succ_right (k : ℕ) (hj : j < outer.card - inner.card) :
    T.slideGrowth R k j ⋖ T.slideGrowth R k (j + 1) :=
  (T.toSemistandard.slideGrowth_covBy_succ_right_iff R).mpr (by simp [hj])

/-- **The local rule of the growth diagrams of jeu de taquin**: for `k < inner.card` and a label
`j`, the diagrams strictly between those at `(k + 1, j)` and `(k, j + 1)` are exactly the diagrams
at `(k, j)` and `(k + 1, j + 1)`, which may coincide. -/
theorem covBy_and_covBy_slideGrowth_iff (hk : k < inner.card) (hj : j < outer.card - inner.card)
    (κ : YoungDiagram) :
    T.slideGrowth R (k + 1) j ⋖ κ ∧ κ ⋖ T.slideGrowth R k (j + 1) ↔
      κ = T.slideGrowth R k j ∨ κ = T.slideGrowth R (k + 1) (j + 1) :=
  T.toSemistandard.covBy_and_covBy_slideGrowth_iff R hk (by simp [hj]) κ

end SkewStandardYoungTableau

end TauCeti
