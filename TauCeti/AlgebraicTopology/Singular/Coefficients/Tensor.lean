/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients

/-!
# Tensoring singular chains with a coefficient module

The identification of singular chains tensored with a module with singular chains in that
module is natural both in the space and in the coefficient module.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology

universe u

namespace TauCeti

variable (R : Type u) [CommRing R] (N : ModuleCat.{u} R)

/-- Singular chains over `R` tensored with `N` identify with singular chains over `N`. -/
def singularTensorIso :
    (singularChainComplexFunctor.{u} (ModuleCat.{u} R)).obj (𝟙_ _) ⋙
      (tensorRight N).mapHomologicalComplex (.down ℕ) ≅
    (singularChainComplexFunctor.{u} (ModuleCat.{u} R)).obj N :=
  (tensorRight N).singularChainComplexFunctorObjCompMapIso (𝟙_ (ModuleCat.{u} R)) ≪≫
    (singularChainComplexFunctor.{u} (ModuleCat.{u} R)).mapIso (λ_ N)

/-- The forward map changes coefficients and then applies the left unitor. -/
lemma singularTensorIso_hom_app (X : TopCat.{u}) :
    (singularTensorIso R N).hom.app X =
      ((tensorRight N).singularChainComplexFunctorObjCompMapIso
        (𝟙_ (ModuleCat.{u} R))).hom.app X ≫
        ((singularChainComplexFunctor.{u} (ModuleCat.{u} R)).map (λ_ N).hom).app X := (rfl)

/-- The inverse applies the inverse unitor before undoing the change of coefficients. -/
lemma singularTensorIso_inv_app (X : TopCat.{u}) :
    (singularTensorIso R N).inv.app X =
      ((singularChainComplexFunctor.{u} (ModuleCat.{u} R)).map (λ_ N).inv).app X ≫
        ((tensorRight N).singularChainComplexFunctorObjCompMapIso
          (𝟙_ (ModuleCat.{u} R))).inv.app X := (rfl)

variable {R N} {N' : ModuleCat.{u} R}

/-- The identification is natural in the coefficient module. -/
@[reassoc]
theorem singularTensorIso_naturality (ψ : N ⟶ N') (X : TopCat.{u}) :
    (singularTensorIso R N).hom.app X ≫
        ((singularChainComplexFunctor.{u} (ModuleCat.{u} R)).map ψ).app X =
      (NatTrans.mapHomologicalComplex ((curriedTensor _).flip.map ψ) (.down ℕ)).app
          (((singularChainComplexFunctor.{u} (ModuleCat.{u} R)).obj (𝟙_ _)).obj X) ≫
        (singularTensorIso R N').hom.app X := by
  rw [singularTensorIso_hom_app, singularTensorIso_hom_app, Category.assoc,
    ← NatTrans.comp_app, ← Functor.map_comp, ← leftUnitor_naturality, Functor.map_comp,
    NatTrans.comp_app]
  exact NatTrans.singularChainComplexFunctorObjCompMapIso_naturality_assoc
    (𝟙_ (ModuleCat.{u} R)) ((curriedTensor _).flip.map ψ) X _

end TauCeti
