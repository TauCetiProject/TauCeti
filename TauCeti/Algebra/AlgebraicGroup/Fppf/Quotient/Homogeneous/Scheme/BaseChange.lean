/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.RestrictScalars

/-!
# Base change of represented homogeneous quotients

When a scheme represents the fppf quotient of an affine group by a closed subgroup, its base
change represents the quotient of the base-changed groups.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace CommHopfAlgCat

open TauCeti TauCeti.CommHopfAlgCat

universe u

variable {R : Type u} [CommRing R] (K : Type u) [CommRing K] [Algebra R K]
  (H : CommHopfAlgCat.{u} R) (I : HopfIdeal R H)

/-- If `X` represents `G/P` on the affine fppf site, then its base change represents `G_K/P_K`. -/
noncomputable def fppfHomogeneousQuotientIsoPointsSheafBaseChange
    {X : Over (Spec (CommRingCat.of R))}
    (e : fppfHomogeneousQuotient H I ≅ TauCeti.CommAlgCat.pointsSheaf X) :
    fppfHomogeneousQuotient (baseChange (K := K) H) (baseChangeHopfIdeal (K := K) I) ≅
      TauCeti.CommAlgCat.pointsSheaf
        ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj X) :=
  (fppfHomogeneousQuotientRestrictScalarsIso K H I).symm ≪≫
    ((CommAlgCat.restrictScalars.{u} (algebraMap R K)).op.sheafPushforwardContinuous
      _ _ _).mapIso e ≪≫ TauCeti.CommAlgCat.pointsSheafBaseChangeIso R K X

/-- The base-changed representing isomorphism sends a quotient class to the pullback point
corresponding to the original representing isomorphism on the class of the restricted point. -/
@[simp]
theorem fppfHomogeneousQuotientIsoPointsSheafBaseChange_hom_app_projection
    {X : Over (Spec (CommRingCat.of R))}
    (e : fppfHomogeneousQuotient H I ≅ TauCeti.CommAlgCat.pointsSheaf X)
    (A : (CommAlgCat.{u} K)ᵒᵖᵒᵖ)
    (g : HopfAlgebra.points (R := K) (H := baseChange (K := K) H) A.unop.unop) :
    dsimp% (fppfHomogeneousQuotientIsoPointsSheafBaseChange K H I e).hom.hom.app A
        ((fppfHomogeneousQuotientProjection (baseChange (K := K) H)
          (baseChangeHopfIdeal I)).app A (ULift.up g)) =
      (TauCeti.CommAlgCat.pointsSheafBaseChangeIso R K X).hom.hom.app A
        (e.hom.hom.app ((CommAlgCat.restrictScalars (algebraMap R K)).op.op.obj A)
          ((fppfHomogeneousQuotientProjection H I).app
            ((CommAlgCat.restrictScalars (algebraMap R K)).op.op.obj A)
            (ULift.up (baseChangePointsMulEquiv (K := K) A.unop.unop H g)))) :=
  congrArg (fun x ↦ (TauCeti.CommAlgCat.pointsSheafBaseChangeIso R K X).hom.hom.app A
    (e.hom.hom.app ((CommAlgCat.restrictScalars (algebraMap R K)).op.op.obj A) x))
    (fppfHomogeneousQuotientRestrictScalarsIso_inv_app_projection K H I A g)

end CommHopfAlgCat
