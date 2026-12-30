/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Homology.Monoidal.KFlat.DerivedTor.Basic
public import TauCeti.Algebra.Homology.Monoidal.KFlat.MapDerivedTensor.Basic

/-!
# Exact functors and `Tor`

Let `F : C ⥤ D` be an exact functor between abelian monoidal categories, and let
`F(X) ⊗ᴸ F(Y) ≅ F(X ⊗ᴸ Y)` be a natural isomorphism on the derived categories, for instance the
canonical comparison `CategoryTheory.Functor.mapDerivedTensorComparison` of a monoidal functor that
preserves enough flat objects. Since `F` commutes with homology, this gives natural isomorphisms
`Tor_n(F(X), F(Y)) ≅ F(Tor_n(X, Y))`.

## Main declarations

* `CategoryTheory.Functor.mapDerivedTorIso`: the isomorphism `Tor_n(F(X), F(Y)) ≅ F(Tor_n(X, Y))`,
  natural in `X` and `Y`.
-/

public section

noncomputable section

universe w₁ w₂

open CategoryTheory Limits DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory C]
  [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w₁} C]

variable {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
  [∀ (X₁ X₂ : GradedObject ℤ D), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} D) ((MonoidalCategory.curriedTensor D).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} D) ((MonoidalCategory.curriedTensor D).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ D), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory D]
  [(CochainComplex.KFlat.localizerMorphism D).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w₂} D]

namespace CategoryTheory.Functor

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (e : F.derivedTensorOfMap ≅ F.mapDerivedTensor)

/-- An exact functor `F` with an isomorphism `F(X) ⊗ᴸ F(Y) ≅ F(X ⊗ᴸ Y)` on derived categories
commutes with `Tor`: there are isomorphisms `Tor_n(F(X), F(Y)) ≅ F(Tor_n(X, Y))`, natural in `X` and
`Y`. -/
def mapDerivedTorIso (n : ℕ) :
    (((whiskeringLeft₂ _).obj F).obj F).obj (TauCeti.derivedTor D n) ≅
      TauCeti.derivedTor C n ⋙ (whiskeringRight _ _ _).obj F :=
  let s := (F.mapDerivedCategorySingleFunctor 0).symm
  isoWhiskerRight
      ((((whiskeringLeft₂ _).mapIso s).app _ ≪≫ ((whiskeringLeft₂ _).obj _).mapIso s).app
          (TauCeti.derivedTensor D) ≪≫
        (((whiskeringLeft₂ _).obj (singleFunctor C 0)).obj (singleFunctor C 0)).mapIso e)
      ((whiskeringRight _ _ _).obj (homologyFunctor D (-n))) ≪≫
    isoWhiskerLeft ((((whiskeringLeft₂ _).obj (singleFunctor C 0)).obj (singleFunctor C 0)).obj
        (TauCeti.derivedTensor C))
      ((whiskeringRight _ _ _).mapIso (F.mapDerivedCategoryCompHomologyFunctorIso (-n)))

/-- The isomorphism `Tor_n(F(X), F(Y)) ≅ F(Tor_n(X, Y))` is induced by the comparison
`F(X) ⊗ᴸ F(Y) ≅ F(X ⊗ᴸ Y)`. -/
lemma mapDerivedTorIso_hom_app_app (n : ℕ) (X Y : C) :
    ((F.mapDerivedTorIso e n).hom.app X).app Y =
      (homologyFunctor D (-n)).map
          (((TauCeti.derivedTensor D).map ((F.mapDerivedCategorySingleFunctor 0).inv.app X)).app _ ≫
            ((TauCeti.derivedTensor D).obj _).map
              ((F.mapDerivedCategorySingleFunctor 0).inv.app Y) ≫
            (e.hom.app ((singleFunctor C 0).obj X)).app ((singleFunctor C 0).obj Y)) ≫
        (F.mapDerivedCategoryCompHomologyFunctorIso (-n)).hom.app _ := by
  rw [← Category.assoc (((TauCeti.derivedTensor D).map _).app _)]
  -- both sides are now the components of the whiskered isomorphisms defining `mapDerivedTorIso`
  rfl

end CategoryTheory.Functor
