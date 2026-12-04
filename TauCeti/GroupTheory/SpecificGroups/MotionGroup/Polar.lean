/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.MotionGroup.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.FinTwo.RealRotation

/-!
# Polar product law for plane motions

`TauCeti.MotionGroup.planePolar` gives a motion with translation in polar coordinates
and rotation given by `Matrix.SpecialOrthogonalGroup.planeRotation`.
The product coordinates are `TauCeti.MotionGroup.planePolar_mul_planePolar_left_toAdd`
and `TauCeti.MotionGroup.planePolar_mul_planePolar_right`, using the `SemidirectProduct` convention.

See Vilenkin and Klimyk, *Representation of Lie Groups and Special Functions*, vol. 1,
§4.1.1 (4), p. 165.
-/

public section

namespace TauCeti.MotionGroup

open Matrix.SpecialOrthogonalGroup

/-- The plane motion translating by `r • planePoint φ` after counterclockwise rotation
by `α`. The real parameter `r` may be signed. -/
noncomputable def planePolar (r φ α : ℝ) : MotionGroup 2 :=
  ⟨Multiplicative.ofAdd (r • planePoint φ), planeRotation α⟩

/-- The translation coordinate of a polar motion. -/
@[simp]
theorem planePolar_left_toAdd (r φ α : ℝ) : (planePolar r φ α).left.toAdd = r • planePoint φ := by
  rfl

/-- The rotation coordinate of a polar motion. -/
@[simp]
theorem planePolar_right (r φ α : ℝ) : (planePolar r φ α).right = planeRotation α := by
  rfl

/-- In a product of polar motions, the first rotation shifts the direction of the
second translation before it is added to the first translation. -/
theorem planePolar_mul_planePolar_left_toAdd (r₁ φ₁ α₁ r₂ φ₂ α₂ : ℝ) :
    (planePolar r₁ φ₁ α₁ * planePolar r₂ φ₂ α₂).left.toAdd =
      r₁ • planePoint φ₁ + r₂ • planePoint (φ₂ + α₁) := by
  simp only [mul_left_toAdd, planePolar_left_toAdd, planePolar_right, map_smul,
    planeRotation_toEuclideanLin_planePoint]

/-- The rotation of a product of polar motions adds their two rotation angles. -/
@[simp↓]
theorem planePolar_mul_planePolar_right (r₁ φ₁ α₁ r₂ φ₂ α₂ : ℝ) :
    (planePolar r₁ φ₁ α₁ * planePolar r₂ φ₂ α₂).right = planeRotation (α₁ + α₂) := by
  simp only [SemidirectProduct.mul_right, planePolar_right, planeRotation_add]

end TauCeti.MotionGroup
