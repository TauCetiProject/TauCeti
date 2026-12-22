/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Basic

/-!
# Right anodyne faces of low dimension

The inclusion of the last vertex into `Δ[1]` and the inclusion of the long edge `02` into `Δ[2]`
are right anodyne. The second is the opposite of the left anodyne extension
`SSet.leftAnodyneExtensions.δ_two_one`.
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet.rightAnodyneExtensions

/-- The inclusion of the last vertex into the standard interval is right anodyne. -/
lemma δ_zero : rightAnodyneExtensions (stdSimplex.{u}.δ (0 : Fin 2)) := by
  rw [← horn.ι_ι 1 0 (by decide)]
  have := horn.isIso_ι_one 1 0 (by decide)
  exact rightAnodyneExtensions.comp_mem _ _ (rightAnodyneExtensions.of_isIso _)
    (rightAnodyneExtensions.horn_ι (by decide))

/-- The inclusion of the long edge `02` into the standard triangle is right anodyne. -/
lemma δ_two_one : rightAnodyneExtensions (stdSimplex.{u}.δ (1 : Fin 3)) := by
  have h : stdSimplex.{u}.δ (1 : Fin 3) ≫ (stdSimplex.opIso ⦋2⦌).inv =
      (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.δ (Fin.rev 1)) := by
    simpa only [CosimplicialObject.δ, SimplexCategory.rev_map_δ] using
      stdSimplex.map_comp_opIso_inv.{u} (SimplexCategory.δ (1 : Fin 3))
  have hr : (Fin.rev 1 : Fin 3) = 1 := by decide
  rw [← rightAnodyneExtensions.cancel_right_of_respectsIso _ (stdSimplex.opIso ⦋2⦌).inv, h,
    rightAnodyneExtensions.cancel_left_of_respectsIso, rightAnodyneExtensions_opFunctor_map_iff, hr]
  exact leftAnodyneExtensions.δ_two_one

end SSet.rightAnodyneExtensions
