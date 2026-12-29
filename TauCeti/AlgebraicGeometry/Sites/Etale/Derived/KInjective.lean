/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Abelian
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback
public import TauCeti.Algebra.Homology.HomotopyCategory.KInjective

/-!
# K-injective complexes on small étale sites

Termwise direct image preserves K-injectivity when inverse image is exact.
-/

public noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme} (f : X ⟶ Y) {A : Type*} [Category* A] [Abelian A]
  [HasSheafify X.smallEtaleTopology A] [HasSheafify Y.smallEtaleTopology A]
  [(f.smallEtalePushforward A).IsRightAdjoint] [PreservesFiniteLimits (f.smallEtalePullback A)]

/-- Termwise direct image preserves K-injectivity on the small étale site. Its image
under `DerivedCategory.Q` represents total direct image by
`CategoryTheory.Functor.rightDerivedFunctorObjIso`. -/
instance isKInjective_smallEtalePushforward_mapHomologicalComplex_obj
    (I : CochainComplex (Sheaf X.smallEtaleTopology A) ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective
      (((f.smallEtalePushforward A).mapHomologicalComplex (.up ℤ)).obj I) :=
  CochainComplex.isKInjective_map_of_adjunction (f.smallEtaleAdjunction A) I

end AlgebraicGeometry.Scheme.Hom
