/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# Power maps on group schemes

The power map of a group scheme proper over its base is proper.
-/

public section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj CategoryTheory.MonObj

universe u

namespace TauCeti.GroupScheme

/-- The power map of a group scheme proper over its base is proper. -/
instance isProper_zpow_left {S : Scheme.{u}} (G : Over S) [GrpObj G] [IsProper G.hom]
    (n : ℤ) : IsProper (𝟙 G ^ n).left := by
  have : IsProper ((𝟙 G ^ n).left ≫ G.hom) := by
    rw [Over.w]
    infer_instance
  exact IsProper.of_comp _ G.hom

end TauCeti.GroupScheme
