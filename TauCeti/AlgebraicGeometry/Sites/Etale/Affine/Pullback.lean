/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Affine.SourceTopology
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback

/-!
# Restricting étale sheaf pullback to affine sources

Affine base change commutes with the inclusion of the affine subsite. The dense-subsite
comparison equivalences therefore identify inverse image on affine étale objects with the
restriction of inverse image on the small étale site.

## References

* The Stacks Project, [Section 59.34](https://stacks.math.columbia.edu/tag/04I0), for small étale
  inverse image, and [Theorem 59.51.3](https://stacks.math.columbia.edu/tag/09YQ), for the use of
  affine étale sites in cohomological continuity.
-/

public section

open CategoryTheory Limits Opposite
open AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]
variable (A : Type*) [Category* A] [HasLimitsOfSize.{u, u + 1} A]
variable [HasColimitsOfSize.{u, u + 1} A] [HasWeakSheafify X.affineEtaleSourceTopology A]
variable [(f.smallEtalePushforward A).IsRightAdjoint]

/-- The square of small étale and affine-source sheaf inverse images commutes up to
a natural isomorphism for an affine morphism. -/
noncomputable def affineEtaleSourceRestrictPullbackIso :
    Y.affineEtaleSource.ι.sheafPushforwardContinuous A Y.affineEtaleSourceTopology
      Y.smallEtaleTopology ⋙
        f.affineEtaleSourceBaseChange.sheafPullback A Y.affineEtaleSourceTopology
          X.affineEtaleSourceTopology ≅
    f.smallEtalePullback A ⋙ X.affineEtaleSource.ι.sheafPushforwardContinuous A
      X.affineEtaleSourceTopology X.smallEtaleTopology := by
  let EX := Functor.IsDenseSubsite.sheafEquiv X.affineEtaleSourceTopology
    X.smallEtaleTopology X.affineEtaleSource.ι A
  let EY := Functor.IsDenseSubsite.sheafEquiv Y.affineEtaleSourceTopology
    Y.smallEtaleTopology Y.affineEtaleSource.ι A
  let p := f.smallEtalePushforward A
  let q := f.affineEtaleSourceBaseChange.sheafPushforwardContinuous A
    Y.affineEtaleSourceTopology X.affineEtaleSourceTopology
  letI := Functor.isContinuous_comp f.affineEtaleSourceBaseChange X.affineEtaleSource.ι
    Y.affineEtaleSourceTopology X.affineEtaleSourceTopology X.smallEtaleTopology
  have h : p ⋙ EY.inverse ≅ EX.inverse ⋙ q :=
    Functor.sheafPushforwardContinuousComp' f.affineEtaleSourceBaseChangeCompιIso.symm
      A Y.affineEtaleSourceTopology Y.smallEtaleTopology X.smallEtaleTopology ≪≫
      (Functor.sheafPushforwardContinuousComp _ _ A Y.affineEtaleSourceTopology
        X.affineEtaleSourceTopology X.smallEtaleTopology).symm
  let r : q ⋙ EY.functor ≅ EX.functor ⋙ p :=
    (Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight EX.unitIso _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft EX.functor ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight h.symm _ ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft p EY.counitIso ≪≫ Functor.rightUnitor _)
  exact ((EY.symm.toAdjunction.comp
      (f.affineEtaleSourceBaseChange.sheafAdjunctionContinuous A _ _)).ofNatIsoRight r)
    |>.leftAdjointUniq
    ((f.smallEtaleAdjunction A).comp EX.symm.toAdjunction)

end AlgebraicGeometry.Scheme.Hom
