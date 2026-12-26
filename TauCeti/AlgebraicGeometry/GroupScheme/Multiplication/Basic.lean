/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Proper.Basic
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
instance isProper_zpow_id_left {S : Scheme.{u}} (G : Over S) [GrpObj G] [IsProper G.hom]
    (n : ℤ) : IsProper (𝟙 G ^ n).left :=
  (𝟙 G ^ n).isProper_left

end TauCeti.GroupScheme
