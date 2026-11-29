/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import TauCeti.CategoryTheory.Sites.ULift

/-!
# Lifting the universe of abelian group coefficients on the small étale site

For a scheme `X`, the universe lift `AddCommGrpCat.uliftFunctor : AddCommGrpCat.{u} ⥤
AddCommGrpCat.{max u w}` preserves sheafification on the small affine étale site, which is
essentially small
(`Scheme.AffineEtale.preservesSheafification_topology_addCommGrpCat_uliftFunctor`), and hence
on the small étale site, of which the small affine étale site is a dense subsite
(`Scheme.preservesSheafification_smallEtaleTopology_addCommGrpCat_uliftFunctor`). Both follow
from the small-site case
`CategoryTheory.GrothendieckTopology.preservesSheafification_addCommGrpCat_uliftFunctor` through
Mathlib's `CategoryTheory.GrothendieckTopology.PreservesSheafification.transport`.
-/

public section

open CategoryTheory

universe w u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})

/-- The universe lift of abelian groups preserves sheafification on the small affine étale site,
which is essentially small. -/
instance AffineEtale.preservesSheafification_topology_addCommGrpCat_uliftFunctor :
    (AffineEtale.topology X).PreservesSheafification AddCommGrpCat.uliftFunctor.{w, u} := by
  have := GrothendieckTopology.preservesSheafification_addCommGrpCat_uliftFunctor.{w}
    ((equivSmallModel.{u} X.AffineEtale).inverse.inducedTopology (AffineEtale.topology X))
  infer_instance

/-- The universe lift of abelian groups preserves sheafification on the small étale site, of
which the small affine étale site is a dense subsite. -/
instance preservesSheafification_smallEtaleTopology_addCommGrpCat_uliftFunctor :
    (smallEtaleTopology X).PreservesSheafification AddCommGrpCat.uliftFunctor.{w, u} :=
  have : ((AffineEtale.Spec X).sheafPushforwardContinuous AddCommGrpCat.{max u w}
      (AffineEtale.topology X) (smallEtaleTopology X)).IsEquivalence :=
    Functor.isEquivalence_of_isOneHypercoverDense.{u} _ _ _ _
  GrothendieckTopology.PreservesSheafification.transport (A := AddCommGrpCat.{u})
    (smallEtaleTopology X) (AffineEtale.topology X) (AffineEtale.Spec X)
    AddCommGrpCat.{max u w} _

end AlgebraicGeometry.Scheme
