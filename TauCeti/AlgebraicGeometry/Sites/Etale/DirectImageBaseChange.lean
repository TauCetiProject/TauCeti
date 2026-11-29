/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback

import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# The base-change map for direct image on the small étale site

For a commutative square of schemes, the two composites of inverse images agree.
Taking the mate with respect to the two direct-image adjunctions gives the
natural base-change map on sheaves.

See [Stacks Project, Section 7.45](https://stacks.math.columbia.edu/tag/06UM).
-/

public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X X' Y Y' : Scheme.{u}}
variable (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
variable (A : Type*) [Category* A]
variable [(f.smallEtalePushforward A).IsRightAdjoint] [(f'.smallEtalePushforward A).IsRightAdjoint]
variable [(g.smallEtalePushforward A).IsRightAdjoint] [(g'.smallEtalePushforward A).IsRightAdjoint]

/-- The two inverse-image composites of a commutative square identify via the
composition isomorphisms of small étale inverse image. -/
def smallEtalePullbackSquareIso (h : f' ≫ g = g' ≫ f) :
    g.smallEtalePullback A ⋙ f'.smallEtalePullback A ≅
      f.smallEtalePullback A ⋙ g'.smallEtalePullback A := by
  have := f'.isRightAdjoint_smallEtalePushforward_comp g A
  have := g'.isRightAdjoint_smallEtalePushforward_comp f A
  exact (f'.smallEtalePullbackComp g A).symm ≪≫
    smallEtalePullbackCongr h A ≪≫ g'.smallEtalePullbackComp f A

/-- The base-change map from inverse image after direct image to direct image
after inverse image on the small étale sites. -/
def smallEtalePushforwardBaseChangeMap (h : f' ≫ g = g' ≫ f) :
    f.smallEtalePushforward A ⋙ g.smallEtalePullback A ⟶
      g'.smallEtalePullback A ⋙ f'.smallEtalePushforward A :=
  mateEquiv (f.smallEtaleAdjunction A) (f'.smallEtaleAdjunction A)
    (f.smallEtalePullbackSquareIso g f' g' A h).hom

/-- Under the lower adjunction, the base-change map is the pullback square
comparison followed by the inverse image of the upper counit. -/
@[reassoc]
theorem smallEtalePushforwardBaseChangeMap_counit_app (h : f' ≫ g = g' ≫ f)
    (F : Sheaf (smallEtaleTopology X) A) :
    (f'.smallEtalePullback A).map ((f.smallEtalePushforwardBaseChangeMap g f' g' A h).app F) ≫
      (f'.smallEtaleAdjunction A).counit.app ((g'.smallEtalePullback A).obj F) =
        (f.smallEtalePullbackSquareIso g f' g' A h).hom.app
          ((f.smallEtalePushforward A).obj F) ≫
            (g'.smallEtalePullback A).map ((f.smallEtaleAdjunction A).counit.app F) :=
  mateEquiv_counit (f.smallEtaleAdjunction A) (f'.smallEtaleAdjunction A) _ F

end AlgebraicGeometry.Scheme.Hom
