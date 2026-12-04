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
The two coordinates of its product law are `TauCeti.MotionGroup.planePolar_mul_left`
and `TauCeti.MotionGroup.planePolar_mul_right`, using the `SemidirectProduct` convention.

See Vilenkin and Klimyk, *Representation of Lie Groups and Special Functions*, vol. 1,
§4.1.1 (4), p. 165.
-/

public section

namespace TauCeti.MotionGroup

open Matrix.SpecialOrthogonalGroup

/-- The plane motion translating by `r • ![cos φ, sin φ]` after counterclockwise rotation
by `α`. The real parameter `r` may be signed. -/
noncomputable def planePolar (r φ α : ℝ) : MotionGroup 2 :=
  ⟨Multiplicative.ofAdd (r • WithLp.toLp 2 ![Real.cos φ, Real.sin φ]), planeRotation α⟩

/-- The translation coordinate of a polar motion. -/
@[simp]
theorem planePolar_left_toAdd (r φ α : ℝ) :
    (planePolar r φ α).left.toAdd = r • WithLp.toLp 2 ![Real.cos φ, Real.sin φ] := by
  rfl

/-- The rotation coordinate of a polar motion. -/
@[simp]
theorem planePolar_right (r φ α : ℝ) : (planePolar r φ α).right = planeRotation α := by
  rfl

/-- In a product of polar motions, the first rotation shifts the direction of the
second translation before it is added to the first translation. -/
@[simp↓ high]
theorem planePolar_mul_left (r₁ φ₁ α₁ r₂ φ₂ α₂ : ℝ) :
    (planePolar r₁ φ₁ α₁ * planePolar r₂ φ₂ α₂).left.toAdd =
      r₁ • WithLp.toLp 2 ![Real.cos φ₁, Real.sin φ₁] +
      r₂ • WithLp.toLp 2 ![Real.cos (φ₂ + α₁), Real.sin (φ₂ + α₁)] := by
  have h_rotate :
      (planeRotation α₁ : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin
          (WithLp.toLp 2 ![Real.cos φ₂, Real.sin φ₂]) =
        WithLp.toLp 2 ![Real.cos (φ₂ + α₁), Real.sin (φ₂ + α₁)] := by
    exact planeRotation_toEuclideanLin_polar α₁ φ₂
  calc
    _ = r₁ • WithLp.toLp 2 ![Real.cos φ₁, Real.sin φ₁] +
          (planeRotation α₁ : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin
            (r₂ • WithLp.toLp 2 ![Real.cos φ₂, Real.sin φ₂]) :=
      mul_left_toAdd (planePolar r₁ φ₁ α₁) (planePolar r₂ φ₂ α₂)
    _ = _ := by rw [map_smul, h_rotate]

/-- The rotation of a product of polar motions adds their two rotation angles. -/
@[simp↓]
theorem planePolar_mul_right (r₁ φ₁ α₁ r₂ φ₂ α₂ : ℝ) :
    (planePolar r₁ φ₁ α₁ * planePolar r₂ φ₂ α₂).right = planeRotation (α₁ + α₂) := by
  rw [SemidirectProduct.mul_right]
  exact (planeRotation_add α₁ α₂).symm

end TauCeti.MotionGroup
