/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import TauCeti.Algebra.Category.ModuleCat.AB
public import TauCeti.AlgebraicTopology.Singular.Cech.NerveTheorem
public import TauCeti.Topology.Sheaves.Cech.LocallyConstant

/-!
# Čech cohomology of the locally constant sheaf and singular cohomology

Let `U : ι → Opens X` be an open cover of a topological space `X` and `R` a ring. When every tuple
intersection of `U` is preconnected, the Čech complex of the sheaf
`TopCat.locallyConstantAddCommGrpSheaf X R` of locally constant `R`-valued functions is the
complex of simplicial cochains of the nerve `TauCeti.TopCat.openCoverNerve U`
(`TauCeti.TopCat.cechComplexLocallyConstantIsoNerveCochains`).

If moreover every nonempty intersection of finitely many members of `U` is contractible, as for a
good cover of a manifold, the nerve theorem
(`TauCeti.TopCat.singularCohomologyIsoOpenCoverNerveCohomology`) identifies the cohomology of the
nerve cochains with the singular cohomology of `X`. So the Čech cohomology of `U` with coefficients
in the locally constant sheaf `R_X` is the singular cohomology `Hⁿ(X; R)`
(`TauCeti.TopCat.cechHomologyLocallyConstantIsoSingularCohomology`). This is the comparison through
which classes constructed in Čech cohomology, such as the transition class of a circle bundle in
`H²(U; ℤ_X)`, become singular cohomology classes.

## Main definitions and results

* `TauCeti.TopCat.cechHomologyLocallyConstantIsoSingularCohomology`: for an open cover with
  contractible nonempty finite intersections, the Čech cohomology with coefficients in `R_X` is the
  singular cohomology with coefficients in `R`.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, §15 (Čech and singular cohomology of a good cover).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.G, Corollary 4G.3
  (the nerve theorem).
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace TauCeti.CategoryTheory

namespace TauCeti.TopCat

variable {X : _root_.TopCat.{0}} {ι : Type} {U : ι → Opens X} (R : Type) [Ring R]

/-- If every nonempty tuple intersection is contractible, every tuple intersection is
preconnected. -/
theorem isPreconnected_piObj_of_contractibleSpace
    (hU : ∀ (p : ℕ) (a : Fin (p + 1) → ι), (openCoverTupleIntersection U a).Nonempty →
      ContractibleSpace (openCoverTupleIntersection U a)) (n : ℕ) (a : Fin (n + 1) → ι) :
    IsPreconnected ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X) := by
  rw [coe_piObj_eq_openCoverTupleIntersection]
  rcases (openCoverTupleIntersection U a).eq_empty_or_nonempty with h | h
  · exact h ▸ isPreconnected_empty
  · have := hU n a h
    exact isPreconnected_iff_preconnectedSpace.mpr inferInstance

/-- **Čech cohomology with locally constant coefficients is singular cohomology.** Let `U` be an
open cover of `X` such that every nonempty intersection of finitely many of its members is
contractible, such as a good cover of a manifold. Then the Čech cohomology of `U` with
coefficients in the sheaf `R_X` of locally constant `R`-valued functions is the singular
cohomology `Hⁿ(X; R)`. It is the composite of the identification of the Čech complex with the
cochains of the nerve and of the nerve theorem. -/
def cechHomologyLocallyConstantIsoSingularCohomology (hX : ⋃ i, (U i : Set X) = Set.univ)
    (hU : ∀ (p : ℕ) (a : Fin (p + 1) → ι), (openCoverTupleIntersection U a).Nonempty →
      ContractibleSpace (openCoverTupleIntersection U a)) (n : ℕ) :
    ((cechComplexFunctor U).obj (X.locallyConstantAddCommGrpSheaf R).obj).homology n ≅
      (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).obj
        (_root_.TopCat.singularCohomology.{0} (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R) X n) :=
  have : Projective (ModuleCat.of ℤ ℤ) :=
    ModuleCat.projective_of_free (Module.Basis.singleton Unit ℤ)
  HomologicalComplex.homologyMapIso (cechComplexLocallyConstantIsoNerveCochains R
      (isPreconnected_piObj_of_contractibleSpace hU)) n ≪≫
    ((((openCoverNerve U).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObj ℤ
      (ModuleCat.of ℤ R)).sc n).mapHomologyIso (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}) ≪≫
    (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).mapIso
      (singularCohomologyIsoOpenCoverNerveCohomology U (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)
        hX hU n).symm


/-- `TauCeti.TopCat.cechHomologyLocallyConstantIsoSingularCohomology` is the composite of the
homology isomorphism induced by `TauCeti.TopCat.cechComplexLocallyConstantIsoNerveCochains`, the
comparison of homology with `forget₂ (ModuleCat ℤ) AddCommGrpCat`, and the inverse of the nerve
theorem `TauCeti.TopCat.singularCohomologyIsoOpenCoverNerveCohomology`. -/
theorem cechHomologyLocallyConstantIsoSingularCohomology_def (hX : ⋃ i, (U i : Set X) = Set.univ)
    (hU : ∀ (p : ℕ) (a : Fin (p + 1) → ι), (openCoverTupleIntersection U a).Nonempty →
      ContractibleSpace (openCoverTupleIntersection U a)) (n : ℕ) :
    letI : Projective (ModuleCat.of ℤ ℤ) :=
      ModuleCat.projective_of_free (Module.Basis.singleton Unit ℤ)
    cechHomologyLocallyConstantIsoSingularCohomology R hX hU n =
      HomologicalComplex.homologyMapIso (cechComplexLocallyConstantIsoNerveCochains R
          (isPreconnected_piObj_of_contractibleSpace hU)) n ≪≫
        ((((openCoverNerve U).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObj ℤ
          (ModuleCat.of ℤ R)).sc n).mapHomologyIso (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}) ≪≫
        (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).mapIso
          (singularCohomologyIsoOpenCoverNerveCohomology U (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)
            hX hU n).symm :=
  (rfl)

end TauCeti.TopCat
