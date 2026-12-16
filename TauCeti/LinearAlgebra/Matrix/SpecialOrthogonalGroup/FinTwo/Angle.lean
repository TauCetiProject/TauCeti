/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.FinTwo.RealRotation
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.FinTwo

/-!
# The angle of a plane rotation

The first column of a matrix in `SO(2)` determines its counterclockwise rotation angle
`Matrix.SpecialOrthogonalGroup.rotAngle` modulo `2π`. Its principal representative
reconstructs the matrix via `Matrix.SpecialOrthogonalGroup.planeRotation`. Composition of
rotations therefore acts by addition on angular coordinates.

See Vilenkin and Klimyk, *Representation of Lie Groups and Special Functions*, vol. 1,
§4.1.1, p. 165. For a prior formalization see B. Braams, *lean-SFVK*,
`SFVK/MotionGroups/Polar.lean`.
-/

public section

namespace Matrix.SpecialOrthogonalGroup

/-- The counterclockwise angle of a plane rotation, modulo `2π`. -/
noncomputable def rotAngle (k : specialOrthogonalGroup (Fin 2) ℝ) : Real.Angle :=
  (Complex.arg ⟨k.val 0 0, k.val 1 0⟩ : Real.Angle)

/-- The rotation angle is the argument of the complex first column. -/
theorem rotAngle_def (k : specialOrthogonalGroup (Fin 2) ℝ) :
    rotAngle k = (Complex.arg ⟨k.val 0 0, k.val 1 0⟩ : Real.Angle) :=
  (rfl)

/-- Reading the angle of a rotation recovers its parameter modulo `2π`. -/
@[simp]
theorem rotAngle_planeRotation (θ : ℝ) : rotAngle (planeRotation θ) = θ := by
  simpa [rotAngle_def, coe_planeRotation, Complex.mk_eq_add_mul_I] using
    Complex.arg_cos_add_sin_mul_I_coe_angle (θ : Real.Angle)

/-- The principal representative of the angle reconstructs the original rotation. -/
@[simp]
theorem planeRotation_toReal_rotAngle (k : specialOrthogonalGroup (Fin 2) ℝ) :
    planeRotation (rotAngle k).toReal = k := by
  let z : ℂ := ⟨k.val 0 0, k.val 1 0⟩
  obtain ⟨hk, hdet⟩ := mem_specialOrthogonalGroup_iff.mp k.property
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, sq_add_sq_of_mem_orthogonalGroup_fin_two hk, Real.sqrt_one]
  have hz₀ : z ≠ 0 := norm_pos_iff.mp (hz ▸ zero_lt_one)
  apply Subtype.ext
  rw [coe_planeRotation, rotAngle_def, Complex.arg_coe_angle_toReal_eq_arg,
    Complex.cos_arg hz₀, Complex.sin_arg z, hz, div_one, div_one]
  exact (eq_of_mem_orthogonalGroup_fin_two_of_det_eq_one hk hdet).symm

/-- Every real special orthogonal matrix of size two is a counterclockwise rotation. -/
theorem planeRotation_surjective : Function.Surjective planeRotation :=
  fun k ↦ ⟨(rotAngle k).toReal, planeRotation_toReal_rotAngle k⟩

/-- The angle modulo `2π` determines a plane rotation uniquely. -/
theorem rotAngle_injective : Function.Injective rotAngle :=
  Function.LeftInverse.injective (g := fun θ : Real.Angle ↦ planeRotation θ.toReal)
    planeRotation_toReal_rotAngle

/-- Two plane rotations have the same angle exactly when they are equal. -/
@[simp]
theorem rotAngle_inj {k l : specialOrthogonalGroup (Fin 2) ℝ} :
    rotAngle k = rotAngle l ↔ k = l :=
  rotAngle_injective.eq_iff

/-- Two real parameters give the same rotation exactly when they agree modulo `2π`. -/
theorem planeRotation_eq_planeRotation_iff {θ φ : ℝ} :
    planeRotation θ = planeRotation φ ↔ (θ : Real.Angle) = φ := by
  rw [← rotAngle_inj, rotAngle_planeRotation, rotAngle_planeRotation]

/-- The cosine of the rotation angle is the top entry of the first column. -/
@[simp]
theorem cos_rotAngle (k : specialOrthogonalGroup (Fin 2) ℝ) :
    (rotAngle k).cos = k.val 0 0 := by
  obtain ⟨θ, rfl⟩ := planeRotation_surjective k
  simp

/-- The sine of the rotation angle is the bottom entry of the first column. -/
@[simp]
theorem sin_rotAngle (k : specialOrthogonalGroup (Fin 2) ℝ) :
    (rotAngle k).sin = k.val 1 0 := by
  obtain ⟨θ, rfl⟩ := planeRotation_surjective k
  simp

/-- The angle varies continuously with the rotation when read modulo `2π`. -/
@[fun_prop]
theorem continuous_rotAngle : Continuous rotAngle := by
  let z : specialOrthogonalGroup (Fin 2) ℝ → ℂ := fun k ↦ ⟨k.val 0 0, k.val 1 0⟩
  have hz : Continuous z := by
    simp only [z, Complex.mk_eq_add_mul_I]
    exact (continuous_subtypeVal.matrix_elem 0 0).ofReal.add
      ((continuous_subtypeVal.matrix_elem 1 0).ofReal.mul continuous_const)
  refine continuous_iff_continuousAt.mpr fun k ↦ ?_
  have hne : z k ≠ 0 := by
    obtain ⟨θ, rfl⟩ := planeRotation_surjective k
    simpa [z, Complex.mk_eq_add_mul_I, Complex.exp_ofReal_mul_I] using
      Complex.exp_ne_zero (θ * Complex.I)
  rw [funext rotAngle_def]
  exact (Complex.continuousAt_arg_coe_angle hne).comp hz.continuousAt

/-- The angle of a product is the sum of the angles modulo `2π`. -/
@[simp]
theorem rotAngle_mul (k l : specialOrthogonalGroup (Fin 2) ℝ) :
    rotAngle (k * l) = rotAngle k + rotAngle l := by
  obtain ⟨θ, rfl⟩ := planeRotation_surjective k
  obtain ⟨φ, rfl⟩ := planeRotation_surjective l
  simp only [← planeRotation_add, rotAngle_planeRotation, Real.Angle.coe_add]

/-- The identity rotation has angle zero. -/
@[simp]
theorem rotAngle_one : rotAngle 1 = 0 := by
  rw [← planeRotation_zero, rotAngle_planeRotation, Real.Angle.coe_zero]

/-- Inverting a rotation negates its angle. -/
@[simp]
theorem rotAngle_inv (k : specialOrthogonalGroup (Fin 2) ℝ) :
    rotAngle k⁻¹ = -rotAngle k := by
  obtain ⟨θ, rfl⟩ := planeRotation_surjective k
  simp only [← planeRotation_neg, rotAngle_planeRotation, Real.Angle.coe_neg]

open scoped Real

/-- Rotation angle as a homomorphism into the additive circle, tagged multiplicatively
so that actions on the circle can be pulled back along it. -/
noncomputable def rotAngleHom :
    specialOrthogonalGroup (Fin 2) ℝ →* Multiplicative (AddCircle (2 * π)) where
  toFun k := Multiplicative.ofAdd (rotAngle k)
  map_one' := congrArg Multiplicative.ofAdd rotAngle_one
  map_mul' k l := congrArg Multiplicative.ofAdd (rotAngle_mul k l)

/-- The underlying angle of the circle homomorphism, viewed in `Real.Angle`. -/
theorem rotAngleHom_apply (k : specialOrthogonalGroup (Fin 2) ℝ) :
    (rotAngleHom k).toAdd = rotAngle k := (rfl)

/-- A rotation through a real angle maps to its class in the additive circle. -/
@[simp]
theorem rotAngleHom_planeRotation (θ : ℝ) :
    rotAngleHom (planeRotation θ) = Multiplicative.ofAdd (θ : AddCircle (2 * π)) :=
  congrArg Multiplicative.ofAdd (rotAngle_planeRotation θ)

end Matrix.SpecialOrthogonalGroup
