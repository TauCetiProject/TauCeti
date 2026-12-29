/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution

/-!
# K-injective models for the derived images of exact functors

Applying an exact functor termwise and then taking a K-injective replacement gives a model
for the image of a complex under the induced functor on derived categories.
-/

public noncomputable section

open CategoryTheory Limits DerivedCategory TauCeti

namespace CategoryTheory.Functor

universe v w w'

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory.{v} C] [HasDerivedCategory.{w} D] [IsGrothendieckAbelian.{w'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- A K-injective replacement of the termwise image represents the image under the functor
induced on derived categories by an exact functor. -/
def mapDerivedCategoryObjIsoInjectiveReplacement (K : CochainComplex C ℤ) :
    F.mapDerivedCategory.obj (Q.obj K) ≅
      Q.obj ((injectiveReplacement D).obj ((F.mapHomologicalComplex (.up ℤ)).obj K)) :=
  F.mapDerivedCategoryFactors.app K ≪≫ asIso (Q.map ((ιInjectiveReplacement D).app _))

/-- The comparison is the factorization through the termwise image followed by the replacement
map in the derived category. -/
theorem mapDerivedCategoryObjIsoInjectiveReplacement_hom (K : CochainComplex C ℤ) :
    (F.mapDerivedCategoryObjIsoInjectiveReplacement K).hom =
      F.mapDerivedCategoryFactors.hom.app K ≫ Q.map ((ιInjectiveReplacement D).app _) := by
  rfl

/-- The comparison with the K-injective model is natural in the input complex. -/
@[reassoc]
theorem mapDerivedCategoryObjIsoInjectiveReplacement_hom_naturality
    {K L : CochainComplex C ℤ} (a : K ⟶ L) :
    F.mapDerivedCategory.map (Q.map a) ≫ (F.mapDerivedCategoryObjIsoInjectiveReplacement L).hom =
      (F.mapDerivedCategoryObjIsoInjectiveReplacement K).hom ≫
        Q.map ((injectiveReplacement D).map ((F.mapHomologicalComplex (.up ℤ)).map a)) := by
  simp only [mapDerivedCategoryObjIsoInjectiveReplacement_hom, Category.assoc,
    mapDerivedCategoryFactors_hom_naturality_assoc, ← Q.map_comp]
  exact congrArg (fun k ↦ F.mapDerivedCategoryFactors.hom.app K ≫ Q.map k)
    ((ιInjectiveReplacement D).naturality ((F.mapHomologicalComplex (.up ℤ)).map a))

end CategoryTheory.Functor
