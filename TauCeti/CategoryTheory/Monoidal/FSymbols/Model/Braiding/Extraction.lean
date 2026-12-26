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

* `TauCeti.PreRSymbols.simpleTensorBasis_eq_sum_braiding`: the R-matrices expand a standard fusion
  vector in the braided ones, for pre-R-symbols and without any hexagon.
* `TauCeti.RSymbols.standardFusionBasis_rSymbols_R`: the round trip.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.3, for the R-matrix in a fusion basis, and §E.7.5, for the braiding of the model.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe u v

open FSymbols FSymbols.Model

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommRing R] {N : FusionRules ι}
  {P : FSymbols R N}

/-- In the model, the standard fusion vector `i` of `a ⊗ b → c` is the combination of the braided
standard fusion vectors of `b ⊗ a → c` with coefficients the row `i` of `R^{ab}_c`. -/
theorem PreRSymbols.simpleTensorBasis_eq_sum_braiding (X : PreRSymbols P) (a b c : ι)
    (i : Fin (N.N a b c)) :
    simpleTensorBasis (P := P.toPreFSymbols) a b c i =
      ∑ j, X.R a b c i j •
        ((X.braiding (simple _ a) (simple _ b)).hom ≫ simpleTensorBasis b a c j) := by
  simp only [← Linear.comp_smul, ← Preadditive.comp_sum]
  rw [← Iso.inv_comp_eq]
  apply (homSimpleEquiv _ c).injective
  rw [homSimpleEquiv_comp, homSimpleEquiv_simpleTensorBasis, map_sum]
  ext ⟨b', a', y, x, j⟩
  obtain rfl := eq_of_simple_basis x
  obtain rfl := eq_of_simple_basis y
  obtain rfl : x = default := Subsingleton.elim _ _
  obtain rfl : y = default := Subsingleton.elim _ _
  rw [Matrix.mulVec_single_one, Matrix.col_apply, simpleTensorIndexEquiv_apply,
    PreRSymbols.braiding_inv_entry, Finset.sum_apply]
  simp [simpleTensorBasis_apply_default]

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

end TauCeti
