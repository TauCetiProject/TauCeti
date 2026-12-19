/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import TauCeti.AlgebraicGeometry.Sites.Fppf.EtaleComparison

/-!
# `a_X^{-1}` of the constant sheaf `ℤ/2`

For a scheme `X`, the inverse image of the morphism of topoi `a_X : (Sch/X)_fppf → X_ét` sends the
constant étale sheaf `ℤ/2` to the constant big fppf sheaf `ℤ/2`. The inverse image and fppf
sheafification on the large site `Over X` are hypotheses, as in
`AlgebraicGeometry.Scheme.aXPullback`.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace TauCeti.Examples.FppfConstantSheaf

variable (X : Scheme.{u}) [(aXPushforward X AddCommGrpCat.{u}).IsRightAdjoint]
  [HasWeakSheafify (fppfTopology.over X) AddCommGrpCat.{u}]

/-- **`a_X^{-1}(ℤ/2) = ℤ/2`.** The inverse image of `a_X` sends the constant étale sheaf with value
`ℤ/2` to the constant big fppf sheaf with value `ℤ/2`. -/
noncomputable def aXPullbackZModTwoIso :
    (aXPullback X AddCommGrpCat.{u}).obj
        ((constantSheaf (smallEtaleTopology X) AddCommGrpCat.{u}).obj
          (.of (ULift.{u} (ZMod 2)))) ≅
      (constantSheaf (fppfTopology.over X) AddCommGrpCat.{u}).obj (.of (ULift.{u} (ZMod 2))) :=
  aXPullbackConstantSheafIso X _ _

end TauCeti.Examples.FppfConstantSheaf
