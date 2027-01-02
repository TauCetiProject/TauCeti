/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Braiding.Basic
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.FusionBasis
public import TauCeti.CategoryTheory.Monoidal.FSymbols.RSymbols.Extraction

/-!
# R-symbols of the braided F-symbol model

Let `Q` be R-symbols for F-symbols `P`. The model of `P`, braided by `Q`, has a standard fusion
basis (`TauCeti.FSymbols.standardFusionBasis`). Extracting R-symbols from it returns the matrices of
`Q`.

## Main results

* `TauCeti.RSymbols.standardFusionBasis_rSymbols_R`: the round trip. It combines the expansion of
  the standard fusion vectors in the braided ones
  (`TauCeti.PreRSymbols.simpleTensorBasis_eq_sum_braiding`) with the uniqueness of extracted
  R-symbols. `TauCeti.RSymbols.standardFusionBasis_rSymbols_Rinv` is the same for the inverse
  matrices.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.3, for the R-matrix in a fusion basis, and §E.7.5, for the braiding of the model.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe u v

open FSymbols

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommRing R] {N : FusionRules ι}
  {P : FSymbols R N}

/-- **Round trip for R-symbols.** Extracting R-symbols from the model of `P`, braided by `Q`, in its
standard fusion basis returns the matrices of `Q`. The statement compares the matrices, because the
extracted R-symbols are R-symbols for the extracted F-symbols; these are equal to `P` by
`TauCeti.FSymbols.standardFusionBasis_fSymbols`, but not by definition. By
`TauCeti.RSymbols.cast_eq_of_R_eq` the extracted R-symbols are `Q` after transport along that
equality. -/
@[simp]
theorem RSymbols.standardFusionBasis_rSymbols_R (Q : RSymbols P) :
    letI := Q.braidedCategory
    (P.standardFusionBasis.rSymbols
      (Model.isSplitSimpleFamily_simple (P := P.toPreFSymbols))).R = Q.R := by
  let := Q.braidedCategory
  funext a b c
  refine (P.standardFusionBasis.eq_rSymbols_R_of_basis_eq _ fun i ↦ ?_).symm
  simp only [standardFusionBasis_basis, RSymbols.braidedCategory_braiding]
  exact Q.toPreRSymbols.simpleTensorBasis_eq_sum_braiding a b c i

/-- The inverse matrices of the R-symbols extracted from the model of `P`, braided by `Q`, in its
standard fusion basis are those of `Q`. -/
@[simp]
theorem RSymbols.standardFusionBasis_rSymbols_Rinv (Q : RSymbols P) :
    letI := Q.braidedCategory
    (P.standardFusionBasis.rSymbols
      (Model.isSplitSimpleFamily_simple (P := P.toPreFSymbols))).Rinv = Q.Rinv := by
  let := Q.braidedCategory
  funext a b c
  refine PreRSymbols.Rinv_eq_of_mul_eq_one _ ?_
  rw [Q.standardFusionBasis_rSymbols_R, Q.Rinv_mul_R]

end TauCeti
