/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import TauCeti.AlgebraicGeometry.Sites.Fppf.EtaleComparison

import Mathlib.Algebra.Category.Grp.AB

/-!
# `a_X^{-1}` of the constant sheaf `ℤ/2`

For a scheme `X`, the inverse image of the morphism of topoi `a_X : (Sch/X)_fppf → X_ét` sends the
constant étale sheaf `ℤ/2` to the constant big fppf sheaf `ℤ/2`. With coefficients in
`AddCommGrpCat.{u + 1}`, both inverse image and fppf sheafification exist, and the inverse
image is exact, without assumptions on `X`.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace TauCeti.Examples.FppfConstantSheaf

variable (X : Scheme.{u})

example : PreservesFiniteLimits (aXPullback X AddCommGrpCat.{u + 1}) := inferInstance

example : PreservesFiniteColimits (aXPullback X AddCommGrpCat.{u + 1}) := inferInstance

/-- **`a_X^{-1}(ℤ/2) = ℤ/2`.** The inverse image of `a_X` sends the constant étale sheaf with value
`ℤ/2` to the constant big fppf sheaf with value `ℤ/2`. -/
noncomputable def aXPullbackZModTwoIso :
    (aXPullback X AddCommGrpCat.{u + 1}).obj
        ((constantSheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}).obj
          (.of (ULift.{u + 1} (ZMod 2)))) ≅
      (constantSheaf (fppfTopology.over X) AddCommGrpCat.{u + 1}).obj
        (.of (ULift.{u + 1} (ZMod 2))) :=
  aXPullbackConstantSheafIso X _ _

end TauCeti.Examples.FppfConstantSheaf
