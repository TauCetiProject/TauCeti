/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Preadditive
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Pairing
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients

/-!
# Tensoring singular chains with a coefficient object

The identification of singular chains tensored with an object with singular chains in that
object is natural both in the space and in the coefficient object.
-/

public section

noncomputable section

open CategoryTheory Limits Simplicial MonoidalCategory AlgebraicTopology

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  [MonoidalCategory C] [MonoidalPreadditive C] (N : C)
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (tensorRight N)]

/-- Tensoring singular chains over the tensor unit with `N` gives chains over `N`. -/
def singularTensorIso :
    (singularChainComplexFunctor.{w} C).obj (𝟙_ _) ⋙
      (tensorRight N).mapHomologicalComplex (.down ℕ) ≅
    (singularChainComplexFunctor.{w} C).obj N :=
  (tensorRight N).singularChainComplexFunctorObjCompMapIso (𝟙_ C) ≪≫
    (singularChainComplexFunctor.{w} C).mapIso (λ_ N)

/-- The forward map changes coefficients and then applies the left unitor. -/
lemma singularTensorIso_hom_app (X : TopCat.{w}) :
    (singularTensorIso N).hom.app X =
      ((tensorRight N).singularChainComplexFunctorObjCompMapIso
        (𝟙_ C)).hom.app X ≫
        ((singularChainComplexFunctor.{w} C).map (λ_ N).hom).app X := (rfl)

/-- The inverse applies the inverse unitor before undoing the change of coefficients. -/
lemma singularTensorIso_inv_app (X : TopCat.{w}) :
    (singularTensorIso N).inv.app X =
      ((singularChainComplexFunctor.{w} C).map (λ_ N).inv).app X ≫
        ((tensorRight N).singularChainComplexFunctorObjCompMapIso
          (𝟙_ C)).inv.app X := (rfl)

/-- On each singular simplex the forward comparison applies the left unitor. -/
@[simp]
lemma ιChainComplex_whiskerRight_singularTensorIso_hom_app_f (X : TopCat.{w}) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    ((TopCat.toSSet.obj X).ιChainComplex σ ▷ N) ≫ ((singularTensorIso N).hom.app X).f n =
      (λ_ N).hom ≫ (TopCat.toSSet.obj X).ιChainComplex σ := by
  have summand := SSet.map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f_assoc
    (TopCat.toSSet.obj X) (tensorRight N) σ
    (((SSet.chainComplexFunctor C).map (λ_ N).hom).app (TopCat.toSSet.obj X) |>.f n)
  dsimp at summand
  -- Singular chains are simplicial chains on the singular simplicial set.
  rw [singularTensorIso_hom_app, Functor.singularChainComplexFunctorObjCompMapIso_hom_app]
  exact summand.trans (SSet.ιChainComplex_chainComplexFunctor_map_app_f ..)

/-- The simplex formula followed by a morphism out of the chain group. -/
@[simp]
lemma ιChainComplex_whiskerRight_singularTensorIso_hom_app_f_assoc (X : TopCat.{w}) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) {Z : C}
    (h : ((TopCat.toSSet.obj X).chainComplex N).X n ⟶ Z) :
    ((TopCat.toSSet.obj X).ιChainComplex σ ▷ N) ≫ ((singularTensorIso N).hom.app X).f n ≫ h =
      (λ_ N).hom ≫ (TopCat.toSSet.obj X).ιChainComplex σ ≫ h := by
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ h) (ιChainComplex_whiskerRight_singularTensorIso_hom_app_f N X σ)).trans
      (Category.assoc _ _ _))

/-- On each singular simplex the inverse comparison applies the inverse left unitor. -/
@[simp]
lemma ιChainComplex_singularTensorIso_inv_app_f (X : TopCat.{w}) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ ((singularTensorIso N).inv.app X).f n =
      (λ_ N).inv ≫ ((TopCat.toSSet.obj X).ιChainComplex σ ▷ N) := by
  -- Evaluate the inverse unitor first, then the simplicial coefficient comparison.
  rw [singularTensorIso_inv_app, Functor.singularChainComplexFunctorObjCompMapIso_inv_app]
  exact (SSet.ιChainComplex_chainComplexFunctor_map_app_f_assoc
    (λ_ N).inv σ _).trans
      (congrArg ((λ_ N).inv ≫ ·) (SSet.ιChainComplex_chainComplexFunctorObjCompMapIso_inv_app_f
        (TopCat.toSSet.obj X) (tensorRight N) (𝟙_ C) σ))

/-- The simplex formula followed by a morphism out of the chain group. -/
@[simp]
lemma ιChainComplex_singularTensorIso_inv_app_f_assoc (X : TopCat.{w}) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) {Z : C}
    (h : ((TopCat.toSSet.obj X).chainComplex (𝟙_ C)).X n ⊗ N ⟶ Z) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ ((singularTensorIso N).inv.app X).f n ≫ h =
      (λ_ N).inv ≫ ((TopCat.toSSet.obj X).ιChainComplex σ ▷ N) ≫ h := by
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ h) (ιChainComplex_singularTensorIso_inv_app_f N X σ)).trans
      (Category.assoc _ _ _))

variable {N} {N' : C}
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (tensorRight N')]

/-- The identification is natural in the coefficient object. -/
@[reassoc]
theorem singularTensorIso_naturality_coefficient (ψ : N ⟶ N') (X : TopCat.{w}) :
    (singularTensorIso N).hom.app X ≫
        ((singularChainComplexFunctor.{w} C).map ψ).app X =
      (NatTrans.mapHomologicalComplex ((curriedTensor _).flip.map ψ) (.down ℕ)).app
          (((singularChainComplexFunctor.{w} C).obj (𝟙_ _)).obj X) ≫
        (singularTensorIso N').hom.app X := by
  rw [singularTensorIso_hom_app, singularTensorIso_hom_app, Category.assoc,
    ← NatTrans.comp_app, ← Functor.map_comp, ← leftUnitor_naturality, Functor.map_comp,
    NatTrans.comp_app]
  exact NatTrans.singularChainComplexFunctorObjCompMapIso_naturality_assoc
    (𝟙_ C) ((curriedTensor _).flip.map ψ) X _

end TauCeti
