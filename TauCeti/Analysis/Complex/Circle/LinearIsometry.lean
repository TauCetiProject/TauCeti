/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Geometry.Sphere.LinearIsometry

/-!
# The action of linear isometries of the plane on the circle

A real linear isometry of `ℂ` maps unit complex numbers to unit complex numbers. This file records
its restriction to Mathlib's `Circle` as a homeomorphism, `LinearIsometryEquiv.circleHomeomorph`. It
is the restriction to unit spheres, `LinearIsometryEquiv.unitSphereIsometryEquiv`, read through the
identification `Circle.homeomorphSphere` of `Circle` with the unit sphere of `ℂ`.
-/

public section

namespace LinearIsometryEquiv

/-- The homeomorphism of `Circle` given by the restriction of a real linear isometry of `ℂ` to the
unit complex numbers. -/
noncomputable def circleHomeomorph (f : ℂ ≃ₗᵢ[ℝ] ℂ) : Circle ≃ₜ Circle :=
  (Circle.homeomorphSphere.trans f.unitSphereIsometryEquiv.toHomeomorph).trans
    Circle.homeomorphSphere.symm

@[simp]
theorem coe_circleHomeomorph_apply (f : ℂ ≃ₗᵢ[ℝ] ℂ) (v : Circle) :
    (f.circleHomeomorph v : ℂ) = f v := by
  rw [circleHomeomorph, Homeomorph.trans_apply, Homeomorph.trans_apply,
    Circle.coe_homeomorphSphere_symm_apply, IsometryEquiv.coe_toHomeomorph,
    coe_unitSphereIsometryEquiv_apply, Circle.coe_homeomorphSphere_apply]

@[simp]
theorem circleHomeomorph_refl : (refl ℝ ℂ).circleHomeomorph = Homeomorph.refl Circle :=
  Homeomorph.ext fun _ => Circle.ext (by simp)

@[simp]
theorem circleHomeomorph_symm (f : ℂ ≃ₗᵢ[ℝ] ℂ) :
    f.circleHomeomorph.symm = f.symm.circleHomeomorph :=
  Homeomorph.ext fun v => f.circleHomeomorph.symm_apply_eq.2 (Circle.ext (by simp))

@[simp]
theorem circleHomeomorph_trans (f g : ℂ ≃ₗᵢ[ℝ] ℂ) :
    (f.trans g).circleHomeomorph = f.circleHomeomorph.trans g.circleHomeomorph :=
  Homeomorph.ext fun _ => Circle.ext (by simp)

end LinearIsometryEquiv
