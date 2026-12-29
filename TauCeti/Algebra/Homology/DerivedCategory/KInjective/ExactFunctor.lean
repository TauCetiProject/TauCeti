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

open CategoryTheory Limits DerivedCategory

namespace TauCeti

/-- A natural transformation of cochain-complex-valued functors with quasi-isomorphic
components becomes a natural isomorphism after passing to the derived category. -/
def localizedQuasiIso {A D : Type*} [Category* A] [Category* D] [Abelian D]
    [HasDerivedCategory D] {P P' : A ⥤ CochainComplex D ℤ} (η : P ⟶ P')
    [∀ K, QuasiIso (η.app K)] : P ⋙ Q ≅ P' ⋙ Q :=
  haveI (K : A) : IsIso ((Functor.whiskerRight η Q).app K) := by
    change IsIso (Q.map (η.app K))
    infer_instance
  haveI := NatIso.isIso_of_isIso_app (Functor.whiskerRight η Q)
  asIso (Functor.whiskerRight η Q)

/-- The components of the localized comparison are the images of the original components. -/
@[simp]
theorem localizedQuasiIso_hom_app {A D : Type*} [Category* A] [Category* D] [Abelian D]
    [HasDerivedCategory D] {P P' : A ⥤ CochainComplex D ℤ} (η : P ⟶ P')
    [∀ K, QuasiIso (η.app K)] (K : A) :
    (localizedQuasiIso η).hom.app K = Q.map (η.app K) := by rfl

end TauCeti

namespace CategoryTheory.Functor

open TauCeti

universe v w

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory.{v} C] [HasDerivedCategory.{w} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- A functorial resolution of the termwise image represents the functor induced on
derived categories by an exact functor. -/
def mapDerivedCategoryIsoResolution {P : CochainComplex C ℤ ⥤ CochainComplex D ℤ}
    (η : F.mapHomologicalComplex (.up ℤ) ⟶ P) [∀ K, QuasiIso (η.app K)] :
    Q ⋙ F.mapDerivedCategory ≅ P ⋙ Q :=
  F.mapDerivedCategoryFactors ≪≫ localizedQuasiIso η

/-- On each complex, the comparison with the resolution is the factorization through the
termwise image followed by the localized resolution map. -/
theorem mapDerivedCategoryIsoResolution_hom_app {P : CochainComplex C ℤ ⥤ CochainComplex D ℤ}
    (η : F.mapHomologicalComplex (.up ℤ) ⟶ P) [∀ K, QuasiIso (η.app K)]
    (K : CochainComplex C ℤ) :
    (F.mapDerivedCategoryIsoResolution η).hom.app K =
      F.mapDerivedCategoryFactors.hom.app K ≫ Q.map (η.app K) := by rfl

end CategoryTheory.Functor
