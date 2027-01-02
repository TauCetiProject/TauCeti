/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.AffineLine
public import TauCeti.Examples.Geometry.Manifold.Multivector.Bivector
public import TauCeti.Geometry.Manifold.Multivector.LiePoisson.Basic

/-!
# Example: the Lie–Poisson structure of the affine Lie algebra

The dual of the two-dimensional nonabelian Lie algebra `TauCeti.LieAlgebra.AffineLine ℝ`, with basis
the dilation `x` and the translation `y` and bracket `⁅x, y⁆ = y`, is the plane with the dual
coordinates. Its positive Lie–Poisson structure has `{x, y} = y`
(`TauCeti.MultivectorField.liePoisson_affineLine_poissonBracket`).
-/

public section

noncomputable section

open Manifold Module
open scoped ContDiff

namespace TauCeti.MultivectorField

open TauCeti.LieAlgebra

/-- The dual of the affine Lie algebra, in the coordinates dual to the basis of the dilation and
the translation. -/
def affineLineDualEquiv : (ℝ × ℝ) ≃ₗ[ℝ] Dual ℝ (AffineLine ℝ) :=
  ((LinearMap.ringLmapEquivSelf ℝ ℝ ℝ).symm.prodCongr (LinearMap.ringLmapEquivSelf ℝ ℝ ℝ).symm) ≪≫ₗ
    LinearMap.coprodEquiv ℝ ≪≫ₗ AffineLine.toProdl.dualMap

@[simp]
theorem affineLineDualEquiv_apply (p : ℝ × ℝ) (ξ : AffineLine ℝ) :
    affineLineDualEquiv p ξ = p.1 * ξ.fst + p.2 * ξ.snd := by
  simp [affineLineDualEquiv, mul_comm]

/-- The linear function of the dilation is the first coordinate `x`. -/
theorem coordinate_affineLineDualEquiv_dilation :
    affineLineDualEquiv.coordinate (AffineLine.dilation ℝ) = planeX := by
  ext p
  simp

/-- The linear function of the translation is the second coordinate `y`. -/
theorem coordinate_affineLineDualEquiv_translation :
    affineLineDualEquiv.coordinate (AffineLine.translation ℝ) = planeP := by
  ext p
  simp

/-- The positive Lie–Poisson structure of the affine Lie algebra has `{x, y} = y`. -/
theorem liePoisson_affineLine_poissonBracket :
    (liePoisson affineLineDualEquiv).poissonBracket planeX planeP = planeP := by
  rw [← coordinate_affineLineDualEquiv_dilation, ← coordinate_affineLineDualEquiv_translation,
    liePoisson_poissonBracket_coordinate, AffineLine.lie_dilation_translation]

end TauCeti.MultivectorField
