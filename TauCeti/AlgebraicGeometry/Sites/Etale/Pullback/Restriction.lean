/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback

import TauCeti.AlgebraicGeometry.Sites.Etale.BaseChange

/-!
# Inverse image along étale morphisms and restriction

For an étale morphism `j : X ⟶ Y`, the inverse image `j^*` of sheaves on the small étale site is
restriction along `j.smallEtaleMap : X.Etale ⥤ Y.Etale`, through
`j.smallEtalePullbackIsoMapPushforward`. The functors `smallEtaleMap` compose strictly on
underlying schemes, and so do the restrictions along them. This file shows that the comparisons
`(𝟙 X)^* ≅ 𝟭` and `(j ≫ k)^* ≅ k^* ⋙ j^*` of inverse images correspond to these comparisons of
restrictions. Both are cases of statements about adjunctions of continuous functors between
arbitrary sites, `CategoryTheory.Adjunction.sheafPullbackId'_hom_eq` and
`CategoryTheory.Adjunction.sheafPullbackComp'_inv_comp_sheafPullbackIso_hom`.

## Main results

* `smallEtalePullbackId_hom_eq`: the comparison for `𝟙 X`.
* `smallEtalePullbackComp_hom_comp_smallEtalePullbackIsoMapPushforward`: the comparison for a
  composite.
-/

public section

universe u

open CategoryTheory Functor Limits

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y Z : Scheme.{u}} (A : Type*) [Category* A]

/-- The comparison `(𝟙 X)^* ≅ 𝟭` of inverse images is the identification of `(𝟙 X)^*` with
restriction along `(𝟙 X).smallEtaleMap`, followed by the comparison of the latter with `𝟭`. -/
theorem smallEtalePullbackId_hom_eq (X : Scheme.{u}) :
    (smallEtalePullbackId X A).hom =
      ((𝟙 X : X ⟶ X).smallEtalePullbackIsoMapPushforward A).hom ≫
        (sheafPushforwardContinuousId' (smallEtaleMapId X) A (smallEtaleTopology X)).hom :=
  (𝟙 X : X ⟶ X).smallEtaleMapBaseChangeAdj.sheafPullbackId'_hom_eq A _ _ _
    (conjugateEquiv_smallEtaleMapId_inv X)

/-- For étale `j` and `k`, the comparison `(j ≫ k)^* ≅ k^* ⋙ j^*` of inverse images becomes the
comparison of the restrictions along `smallEtaleMapComp j k`, once the three inverse images are
identified with restrictions. -/
@[reassoc]
theorem smallEtalePullbackComp_hom_comp_smallEtalePullbackIsoMapPushforward (j : X ⟶ Y)
    (k : Y ⟶ Z) [Etale j] [Etale k] :
    (j.smallEtalePullbackComp k A).hom ≫
        whiskerRight (k.smallEtalePullbackIsoMapPushforward A).hom (j.smallEtalePullback A) ≫
          whiskerLeft _ (j.smallEtalePullbackIsoMapPushforward A).hom ≫
            (sheafPushforwardContinuousComp' (smallEtaleMapComp j k).symm A (smallEtaleTopology X)
              (smallEtaleTopology Y) (smallEtaleTopology Z)).hom =
      ((j ≫ k).smallEtalePullbackIsoMapPushforward A).hom :=
  Adjunction.sheafPullbackComp'_inv_comp_sheafPullbackIso_hom A _ _ _
    j.smallEtaleMapBaseChangeAdj k.smallEtaleMapBaseChangeAdj (j ≫ k).smallEtaleMapBaseChangeAdj
    (smallEtaleMapComp j k).symm (smallEtaleBaseChangeComp j k).symm
    (conjugateEquiv_smallEtaleMapComp_hom j k)

end AlgebraicGeometry.Scheme.Hom
