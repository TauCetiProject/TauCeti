/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.LittlewoodRichardson.Basic
public import TauCeti.Combinatorics.Young.StandardTableau.Reading
public import TauCeti.Combinatorics.Young.StandardTableau.Skew.Standardize

/-!
# The standardization of the highest-weight tableau

The highest-weight tableau of shape `μ`, whose row `i` consists of the letter `i`, is the only
Littlewood–Richardson tableau of straight shape and content `μ`. Its standardization is the
row-superstandard tableau, whose rows are filled in turn
(`TauCeti.LRTableau.standardize_highestWeight`). For example, for `μ = (2, 1)` the tableau with rows
`0 0` and `1` has the standardization with rows `0 1` and `2`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999),
  Appendix 1 (by S. Fomin), the proof of Lemma A1.3.7, p. 434.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. The statement is
  `EnumerativeCombinatorics.ofSkewSSYT_standardization_eq_rowFilling`, in
  `EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/StraightLRTableau.lean`.
-/

public section

namespace TauCeti.LRTableau

open SkewSemistandardYoungTableau

/-- **The standardization of the highest-weight tableau is the row-superstandard tableau.** -/
@[simp]
theorem standardize_highestWeight (μ : YoungDiagram) :
    (highestWeight μ).val.standardize =
      (SkewStandardYoungTableau.botEquiv μ).symm (StandardYoungTableau.rowSuperstandard μ) := by
  refine standardize_eq_iff.mpr fun a b hab => ?_
  have ha := (YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp a.property).1
  have hb := (YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp b.property).1
  simp only [Fin.lt_def, SkewStandardYoungTableau.botEquiv_symm_apply_val,
    StandardYoungTableau.rowSuperstandard_apply_val] at hab
  simpa only [highestWeight_apply, ite_eq_left ha, ite_eq_left hb] using
    (YoungDiagram.readingIndex_lt_readingIndex_iff ha hb).mp hab

end TauCeti.LRTableau
