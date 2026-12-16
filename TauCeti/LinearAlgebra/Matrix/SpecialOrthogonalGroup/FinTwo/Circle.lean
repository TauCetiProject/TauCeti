/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Geometry.Euclidean.Circle
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.FinTwo.Angle

/-!
# Plane rotations in angular coordinates on the unit circle

The homeomorphism `TauCeti.circleSphereHomeomorph` sends addition of the angle of a
rotation to its matrix action. This identifies the directions in the plane motion
group's circle model with the unit vectors used in polar coordinates.
-/

public section

open scoped Real

local notation "𝕋" => AddCircle (2 * π)
local notation "E" => EuclideanSpace ℝ (Fin 2)

namespace TauCeti

/-- At a real angle the unit direction is the one used in polar coordinates. -/
theorem circleSphereHomeomorph_coe_eq_planePoint (θ : ℝ) :
    (circleSphereHomeomorph θ : E) = planePoint θ := by
  rw [circleSphereHomeomorph_coe]
  ext i
  fin_cases i <;> simp

/-- Adding half a turn to the angle gives the antipodal unit vector. -/
@[simp]
theorem circleSphereHomeomorph_add_pi (ψ : 𝕋) :
    (circleSphereHomeomorph (ψ + (π : 𝕋)) : E) = -(circleSphereHomeomorph ψ : E) := by
  induction ψ using QuotientAddGroup.induction_on with | H ψ =>
  rw [← AddCircle.coe_add, circleSphereHomeomorph_coe, circleSphereHomeomorph_coe]
  ext i
  fin_cases i <;> simp

end TauCeti

namespace Matrix.SpecialOrthogonalGroup

open TauCeti

/-- Rotation of a unit vector adds the rotation angle to its circle parameter. -/
theorem toEuclideanLin_circleSphereHomeomorph (k : specialOrthogonalGroup (Fin 2) ℝ)
    (ψ : 𝕋) :
    (k : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (circleSphereHomeomorph ψ) =
      (circleSphereHomeomorph (ψ + (rotAngleHom k).toAdd) : E) := by
  obtain ⟨θ, rfl⟩ := planeRotation_surjective k
  induction ψ using QuotientAddGroup.induction_on with | H ψ =>
  rw [rotAngleHom_planeRotation, toAdd_ofAdd, ← AddCircle.coe_add,
    circleSphereHomeomorph_coe_eq_planePoint, circleSphereHomeomorph_coe_eq_planePoint]
  exact planeRotation_toEuclideanLin_planePoint θ ψ

end Matrix.SpecialOrthogonalGroup
