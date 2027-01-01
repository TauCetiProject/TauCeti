/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Covers
public import TauCeti.Combinatorics.Young.SkewTableau.Slide.Restrict

import TauCeti.Order.Grade

/-!
# The local rule of jeu de taquin

Let `T` be a semistandard skew tableau. Its split shape at a cutoff `k`,
`TauCeti.SkewSemistandardYoungTableau.splitShape`, consists of the inner diagram and the cells with
entry below `k`. An inward slide removes one cell from every split shape
(`TauCeti.SkewSemistandardYoungTableau.splitShape_slide_covBy`), and a letter that occurs once adds
one cell to it (`TauCeti.SkewSemistandardYoungTableau.splitShape_covBy_succ_iff`).

Let the letter `j` occur once in `T`, and let `T'` be a slide of `T`. The split shapes of `T` and
`T'` at `j` and `j + 1` form a square in Young's lattice:

* the split shape of `T'` at `j` is the lowest, and that of `T` at `j + 1` the highest;
* the split shape of `T` at `j` and that of `T'` at `j + 1` lie between them.

The **local rule** says that there is no other diagram strictly between the lowest and the highest
one (`TauCeti.SkewSemistandardYoungTableau.covBy_and_covBy_splitShape_slide_iff`). The two middle
diagrams may coincide. So the lowest and the highest diagram, together with one of the two middle
ones, determine the other middle one, and the rule does not change when the two middle diagrams are
exchanged.

For example, let `T` have the rows `· 1` and `0 2`, and slide it into `(0, 0)`, with result
`0 1 / 2`. At `j = 1` the lowest diagram has one cell, the highest has the rows of lengths `2` and
`1`, and the two middle ones are a column and a row with two cells. At `j = 0` the lowest diagram is
empty, the highest is a column with two cells, and both middle ones have one cell.

## Main results

* `TauCeti.SkewSemistandardYoungTableau.splitShape_slide_covBy`: a slide removes one cell from every
  split shape.
* `TauCeti.SkewSemistandardYoungTableau.splitShape_covBy_succ_iff`: the letters that add one cell to
  the split shapes are those that occur once.
* `TauCeti.SkewSemistandardYoungTableau.covBy_and_covBy_splitShape_slide_iff`: the local rule.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999),
  Appendix 1 (by S. Fomin), Proposition A1.2.7, pp. 424--425.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0.
  `TauCeti.SkewSemistandardYoungTableau.covBy_and_covBy_splitShape_slide_iff` corresponds to
  `EnumerativeCombinatorics.localRule_of_slide` in
  `EnumerativeCombinatorics/YoungTableau/JeuDeTaquin/GrowthLocalRule.lean`, and the proof follows
  its plan: the last position of the hole among the entries below `j + 1` is either the one among
  the entries below `j` or the cell of `j`. There the entries are distinct.
-/

public section

namespace TauCeti.SkewSemistandardYoungTableau

open YoungDiagram

variable {inner outer : YoungDiagram} (T : SkewSemistandardYoungTableau inner outer)
  {b : ℕ × ℕ} {j : ℕ}

/-- The split shape at `j + 1` covers the split shape at `j` in Young's lattice exactly when the
letter `j` occurs once. -/
@[simp]
theorem splitShape_covBy_succ_iff : T.splitShape j ⋖ T.splitShape (j + 1) ↔ T.content j = 1 := by
  rw [(T.monotone_splitShape (Nat.le_add_right j 1)).covBy_iff_grade_eq_add_one, grade_eq_card,
    grade_eq_card, card_splitShape_succ, Nat.add_left_cancel_iff]

/-- **A slide removes one cell from every split shape**: the split shape of a skew tableau covers
that of its slide at the same cutoff. -/
theorem splitShape_slide_covBy (hb : inner.IsCorner b) (k : ℕ) :
    (T.slide hb).splitShape k ⋖ T.splitShape k := by
  rw [splitShape_slide]
  exact (T.isCorner_slideHoleBelow (T.le_splitShape k hb.mem)).erase_covBy

/-- **The local rule of jeu de taquin**: if the letter `j` occurs once in a skew tableau, the
diagrams strictly between the split shape at `j` of a slide of the tableau and the split shape at
`j + 1` of the tableau itself are exactly the split shape of the tableau at `j` and that of the
slide at `j + 1`, which may coincide. -/
theorem covBy_and_covBy_splitShape_slide_iff (hb : inner.IsCorner b) (hj : T.content j = 1)
    (κ : YoungDiagram) :
    (T.slide hb).splitShape j ⋖ κ ∧ κ ⋖ T.splitShape (j + 1) ↔
      κ = T.splitShape j ∨ κ = (T.slide hb).splitShape (j + 1) := by
  rw [splitShape_slide, splitShape_slide]
  exact (T.isCorner_slideHoleBelow (T.le_splitShape j hb.mem)).covBy_and_covBy_erase_iff
    (T.splitShape_covBy_succ_iff.mpr hj)
    (T.isCorner_slideHoleBelow (T.le_splitShape (j + 1) hb.mem))
    (T.monotone_slideHoleBelow (fun _ => hb.notMem_of_lt) j.le_succ) κ

end TauCeti.SkewSemistandardYoungTableau
