/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Pullback.StructureSheaf
import TauCeti.AlgebraicGeometry.Cohomology.Affine

/-!
# Pullback through affine schemes

Positive-degree structure sheaf cohomology classes pull back to zero along a morphism
that factors through an affine scheme.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- Pullback in positive degree along a morphism factoring through an affine scheme vanishes. -/
theorem cohomologyPullbackUnit_comp_eq_zero_of_isAffine {X Y T : Scheme.{u}} [IsAffine T]
    (g : Y ⟶ T) (f : T ⟶ X) (n : ℕ) :
    (g ≫ f).cohomologyPullbackUnit (n + 1) = 0 := by
  rw [cohomologyPullbackUnit_comp]
  ext x
  have := Scheme.Modules.subsingleton_cohomology_succ_of_isAffine (𝟙_ T.Modules) n
  have h : f.cohomologyPullbackUnit (n + 1) x = 0 := Subsingleton.elim _ _
  simp [h]

end AlgebraicGeometry.Scheme.Hom
