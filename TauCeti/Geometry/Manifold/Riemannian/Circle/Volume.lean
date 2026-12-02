/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Circle.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.MeasureTheory.Group.Circle
import TauCeti.Geometry.Manifold.Instances.AddCircle.Circle
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.OneDimensional

/-!
# Riemannian volume of the round circle

`TauCeti.riemannianVolume_circle_eq_circleArcLength` rewrites round-circle volume integrals
as arclength integrals, so the existing arclength API applies directly.
`TauCeti.riemannianVolume_circle_univ` gives the total mass `2 * π`.

The comparison uses `Diffeomorph.map_withDensity_enorm_curveVelocity_addCircle` for Riemannian
volume and `TauCeti.measurePreserving_circleExp_restrict_Ioc` for arclength. The latter uses
Mathlib's `AddCircle.measurePreserving_mk` to push Lebesgue measure from one period onto the
additive circle.
-/

public section

open MeasureTheory Real Set
open scoped Bundle ENNReal Manifold TauCeti.RoundCircle

namespace TauCeti

/-- The Riemannian volume measure of the round circle is its unnormalized arclength measure. -/
theorem riemannianVolume_circle_eq_circleArcLength :
    riemannianVolume (𝓡 1) Circle = circleArcLength := by
  have : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  let e := AddCircle.diffeomorphCircle (2 * π) 1
  have he : (fun t : ℝ ↦ e t) = Circle.exp := by
    funext t
    simp only [e, AddCircle.diffeomorphCircle_apply_mk, div_self two_pi_pos.ne', one_mul]
  -- Transport the speed function together with its tangent fibers before rewriting the measure.
  have hspeed : (fun t ↦ ‖Manifold.curveVelocity (𝓡 1) (fun r : ℝ ↦ e r) t‖ₑ) = 1 :=
    (congrArg (fun γ : ℝ → Circle ↦ fun t ↦ ‖Manifold.curveVelocity (𝓡 1) γ t‖ₑ) he).trans
      (funext fun t ↦ by
        simp only [← ofReal_norm, norm_curveVelocity_circleExp, ENNReal.ofReal_one, Pi.one_apply])
  have hvol := e.map_withDensity_enorm_curveVelocity_addCircle one_ne_zero 0
  rw [hspeed, withDensity_one, he] at hvol
  exact hvol.symm.trans (measurePreserving_circleExp_restrict_Ioc 0).map_eq

/-- The Riemannian volume measure of the round unit circle has total mass `2 * π`. -/
@[simp]
theorem riemannianVolume_circle_univ :
    riemannianVolume (𝓡 1) Circle univ = ENNReal.ofReal (2 * π) := by
  rw [riemannianVolume_circle_eq_circleArcLength, circleArcLength_univ]

end TauCeti
