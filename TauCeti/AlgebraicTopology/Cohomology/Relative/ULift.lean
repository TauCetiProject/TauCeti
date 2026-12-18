/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.AlgebraicTopology.Singular.Coefficients.ULift
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Relative singular cohomology with coefficients `ULift ℤ` read in `ℤ`

Relative classes such as Thom classes are built with chain and value coefficients `ULift ℤ`, while
integral constructions use the coefficients `ℤ`. For a topological pair `P`,
`TopPair.uliftIntCoeffMap` changes both the chain coefficients and the values of `Hⁿ(P; ULift ℤ)`
to `ℤ` along the isomorphism `ULift ℤ ≅ ℤ` (`TauCeti.uliftIntIso`). It is an isomorphism and
commutes with the maps induced by maps of pairs
(`TopPair.singularCohomologyMap_comp_uliftIntCoeffMap`). Forgetting a relative class to `X` and
evaluating it on a class `x ∈ Hₙ(X; ULift ℤ)` gives the same integer before and after the change
of coefficients, with `x` read in `Hₙ(X; ℤ)` through `TauCeti.uliftIntHomologyIso`
(`TopPair.singularKronecker_singularCohomologyπ_uliftIntCoeffMap`).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

namespace TopPair

open TauCeti

section Coefficients

variable (P : TopPair.{0}) (n : ℕ)

/-- **Integral coefficients for a relative class.** The map `Hⁿ(P; ULift ℤ) ⟶ Hⁿ(P; ℤ)` changing
both the chain coefficients and the values of relative singular cohomology along the isomorphism
`ULift ℤ ≅ ℤ` (`TauCeti.uliftIntIso`). It is an isomorphism. -/
def uliftIntCoeffMap :
    P.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n ⟶
      P.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n :=
  P.singularCohomologyChainCoefficientMap ℤ _ uliftIntIso.inv n ≫
    HomologicalComplex.homologyMap
      ((P.singularChainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObjMap ℤ uliftIntIso.hom) n

/-- `TopPair.uliftIntCoeffMap` changes the chain coefficients along `ℤ ≅ ULift ℤ`, then the values
along `ULift ℤ ≅ ℤ`. -/
theorem uliftIntCoeffMap_def :
    P.uliftIntCoeffMap n = P.singularCohomologyChainCoefficientMap ℤ _ uliftIntIso.inv n ≫
      HomologicalComplex.homologyMap
        ((P.singularChainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObjMap ℤ uliftIntIso.hom) n :=
  (rfl)

variable {P n} in
/-- The change to integral coefficients commutes with the maps induced by maps of pairs. -/
@[reassoc]
theorem singularCohomologyMap_comp_uliftIntCoeffMap {P' : TopPair.{0}} (g : P ⟶ P') :
    TopPair.singularCohomologyMap g n ≫ P.uliftIntCoeffMap n =
      P'.uliftIntCoeffMap n ≫ TopPair.singularCohomologyMap g n := by
  simp only [TopPair.uliftIntCoeffMap]
  rw [TopPair.singularCohomologyChainCoefficientMap_naturality_assoc,
    TopPair.singularCohomologyMap_comp_homologyMap_linearYonedaObjMap, Category.assoc]
  -- The two sides differ only in writing the coefficients `ℤ` of the last map as
  -- `𝟙_ (ModuleCat ℤ)` or as `ModuleCat.of ℤ ℤ`, which are equal by definition.
  rfl

/-- The change to integral coefficients is an isomorphism, with inverse the change back along
`ℤ ≅ ULift ℤ`. -/
instance : IsIso (P.uliftIntCoeffMap n) := by
  refine ⟨⟨HomologicalComplex.homologyMap
      ((P.singularChainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObjMap ℤ uliftIntIso.inv) n ≫
      P.singularCohomologyChainCoefficientMap ℤ _ uliftIntIso.hom n, ?_, ?_⟩⟩
  · simp only [TopPair.uliftIntCoeffMap, Category.assoc]
    rw [← HomologicalComplex.homologyMap_comp_assoc, ← ChainComplex.linearYonedaObjMap_comp,
      Iso.hom_inv_id, ChainComplex.linearYonedaObjMap_id, HomologicalComplex.homologyMap_id,
      Category.id_comp, ← TopPair.singularCohomologyChainCoefficientMap_comp, Iso.hom_inv_id,
      TopPair.singularCohomologyChainCoefficientMap_id]
  · simp only [TopPair.uliftIntCoeffMap, Category.assoc]
    rw [← TopPair.singularCohomologyChainCoefficientMap_comp_assoc, Iso.inv_hom_id,
      TopPair.singularCohomologyChainCoefficientMap_id, Category.id_comp,
      ← HomologicalComplex.homologyMap_comp, ← ChainComplex.linearYonedaObjMap_comp,
      Iso.inv_hom_id, ChainComplex.linearYonedaObjMap_id, HomologicalComplex.homologyMap_id]
    -- Both sides are the identity of `Hⁿ(P; ℤ)`, with `ℤ` written as `ModuleCat.of ℤ ℤ` on the
    -- left and as `𝟙_ (ModuleCat ℤ)` on the right; the two are equal by definition.
    rfl

/-- **Evaluation after the change to integral coefficients.** For a relative class
`w ∈ Hⁿ(X, A; ULift ℤ)` and a class `x ∈ Hₙ(X; ULift ℤ)`, the image of `TopPair.uliftIntCoeffMap w`
in `Hⁿ(X; ℤ)` evaluates on the class `x` read in `Hₙ(X; ℤ)` to the evaluation of the image of `w`
on `x`. -/
theorem singularKronecker_singularCohomologyπ_uliftIntCoeffMap
    (w : P.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n)
    (x : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj P.fst) :
    (P.fst.singularKronecker ℤ n
        (P.singularCohomologyπ (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n
          (P.uliftIntCoeffMap n w))).hom
        ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
          uliftIntIso.hom).app P.fst).hom x) =
      ((P.fst.singularKronecker ℤ n
        (P.singularCohomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n
          w)).hom x).down := by
  -- The image of `uliftIntCoeffMap w` in `Hⁿ(X; ℤ)` changes the chain coefficients of the image
  -- of `w` along `uliftIntIso.inv` and its values along `uliftIntIso.hom`.
  have h₁ := ConcreteCategory.congr_hom
    (P.singularCohomologyπ_comp_singularCohomologyChainCoefficientMap ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) uliftIntIso.inv n) w
  have h₂ := ConcreteCategory.congr_hom
    (P.singularCohomologyπ_comp_homologyMap_linearYonedaObjMap (R := ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) uliftIntIso.hom n)
    (P.singularCohomologyChainCoefficientMap ℤ _ uliftIntIso.inv n w)
  simp only [ConcreteCategory.comp_apply] at h₁ h₂
  have hπ : P.singularCohomologyπ (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n
      (P.uliftIntCoeffMap n w) =
      HomologicalComplex.homologyMap
        (((TopCat.toSSet.obj P.fst).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObjMap ℤ
          uliftIntIso.hom) n
        (P.fst.singularCohomologyChainCoefficientMap ℤ _ uliftIntIso.inv n
          (P.singularCohomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
            (ModuleCat.of ℤ (ULift.{0} ℤ)) n w)) :=
    h₂.symm.trans (congrArg _ h₁.symm)
  -- On homology, the change of chain coefficients along `uliftIntIso.inv` undoes the one along
  -- `uliftIntIso.hom`, and the change of values is `ULift.down`.
  have h : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
      uliftIntIso.hom).app P.fst ≫ P.fst.singularKronecker ℤ n
        (HomologicalComplex.homologyMap
          (((TopCat.toSSet.obj P.fst).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObjMap ℤ
            uliftIntIso.hom) n
          (P.fst.singularCohomologyChainCoefficientMap ℤ _ uliftIntIso.inv n
            (P.singularCohomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
              (ModuleCat.of ℤ (ULift.{0} ℤ)) n w))) =
      P.fst.singularKronecker ℤ n (P.singularCohomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) n w) ≫ uliftIntIso.hom := by
    rw [TopCat.singularKronecker_coefficient_naturality,
      TopCat.singularKronecker_singularCohomologyChainCoefficientMap, ← Category.assoc,
      ← Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  rw [hπ]
  exact (ConcreteCategory.congr_hom h x).trans (uliftIntIso_hom_apply _)

end Coefficients

end TopPair
