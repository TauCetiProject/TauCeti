/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Affine.SourceTopology
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback
public import TauCeti.CategoryTheory.Sites.Pullback.Restriction

/-!
# Restricting étale sheaf pullback to affine sources

Affine base change commutes with the inclusion of the affine subsite. The comparison
`CategoryTheory.Iso.restrictPullbackIso` for this square therefore identifies
inverse image on affine étale objects with the restriction of inverse image on the small étale
site.

## References

* The Stacks Project, [Section 59.34](https://stacks.math.columbia.edu/tag/04I0), for small étale
  inverse image, and [Theorem 59.51.3](https://stacks.math.columbia.edu/tag/09YQ), for the use of
  affine étale sites in cohomological continuity.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]
variable (A : Type*) [Category* A]
variable [(X.affineEtaleSource.ι.sheafPushforwardContinuous A X.affineEtaleSourceTopology
  X.smallEtaleTopology).IsEquivalence]
variable [(Y.affineEtaleSource.ι.sheafPushforwardContinuous A Y.affineEtaleSourceTopology
  Y.smallEtaleTopology).IsRightAdjoint]
variable [(f.smallEtalePushforward A).IsRightAdjoint]

/-- The square of small étale and affine-source sheaf inverse images commutes up to
a natural isomorphism for an affine morphism. This is
`CategoryTheory.Iso.restrictPullbackIso` at the commuting square
`affineEtaleSourceBaseChangeCompιIso`, so its section lemmas
`CategoryTheory.Iso.restrictPullbackIso_hom_app` and `_inv_app` apply. -/
noncomputable abbrev affineEtaleSourceRestrictPullbackIso :
    haveI := f.affineEtaleSourceBaseChangeCompιIso.isRightAdjoint_sheafPushforwardContinuous A
      Y.affineEtaleSourceTopology Y.smallEtaleTopology X.affineEtaleSourceTopology
      X.smallEtaleTopology
    Y.affineEtaleSource.ι.sheafPushforwardContinuous A Y.affineEtaleSourceTopology
      Y.smallEtaleTopology ⋙
        f.affineEtaleSourceBaseChange.sheafPullback A Y.affineEtaleSourceTopology
          X.affineEtaleSourceTopology ≅
    f.smallEtalePullback A ⋙ X.affineEtaleSource.ι.sheafPushforwardContinuous A
      X.affineEtaleSourceTopology X.smallEtaleTopology :=
  f.affineEtaleSourceBaseChangeCompιIso.restrictPullbackIso A Y.affineEtaleSourceTopology
    Y.smallEtaleTopology X.affineEtaleSourceTopology X.smallEtaleTopology

end AlgebraicGeometry.Scheme.Hom
