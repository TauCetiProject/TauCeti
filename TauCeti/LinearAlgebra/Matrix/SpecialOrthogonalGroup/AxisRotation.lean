/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.LinearCombination

/-!
# Coordinate-axis rotations of `ℝ³`

Counterclockwise three-dimensional rotations about the second and third coordinate axes,
`TauCeti.Matrix.SpecialOrthogonalGroup.rotationY` and
`TauCeti.Matrix.SpecialOrthogonalGroup.rotationZ`, form one-parameter subgroups of `SO(3)` of
period `2π`. On the third axis, `TauCeti.SU2.rotationTorusHom (Circle.exp α)` in
`TauCeti/RepresentationTheory/SU2/RotationTorus.lean` agrees with `rotationZ (-α)`.

## Main definitions

* `TauCeti.Matrix.SpecialOrthogonalGroup.rotationZ`: counterclockwise `3 × 3` rotation matrix
  about the third coordinate axis.
* `TauCeti.Matrix.SpecialOrthogonalGroup.rotationY`: counterclockwise `3 × 3` rotation matrix
  about the second coordinate axis.

## Main results

* `TauCeti.Matrix.SpecialOrthogonalGroup.rotationZ_zero`,
  `TauCeti.Matrix.SpecialOrthogonalGroup.rotationZ_add`,
  `TauCeti.Matrix.SpecialOrthogonalGroup.rotationZ_add_two_pi`,
  `TauCeti.Matrix.SpecialOrthogonalGroup.rotationZ_sub_two_pi`,
  `TauCeti.Matrix.SpecialOrthogonalGroup.rotationZ_transpose`,
  `TauCeti.Matrix.SpecialOrthogonalGroup.rotationZ_neg_mul_self`,
  `TauCeti.Matrix.SpecialOrthogonalGroup.rotationZ_mul_neg_self`,
  `TauCeti.Matrix.SpecialOrthogonalGroup.rotationZ_mem_specialOrthogonalGroup`: group,
  periodicity, transpose/inverse, and `SO(3)` membership properties of `rotationZ`.
* `TauCeti.Matrix.SpecialOrthogonalGroup.rotationY_zero`,
  `TauCeti.Matrix.SpecialOrthogonalGroup.rotationY_add`,
  `TauCeti.Matrix.SpecialOrthogonalGroup.rotationY_add_two_pi`,
  `TauCeti.Matrix.SpecialOrthogonalGroup.rotationY_sub_two_pi`,
  `TauCeti.Matrix.SpecialOrthogonalGroup.rotationY_transpose`,
  `TauCeti.Matrix.SpecialOrthogonalGroup.rotationY_neg_mul_self`,
  `TauCeti.Matrix.SpecialOrthogonalGroup.rotationY_mul_neg_self`,
  `TauCeti.Matrix.SpecialOrthogonalGroup.rotationY_mem_specialOrthogonalGroup`: group,
  periodicity, transpose/inverse, and `SO(3)` membership properties of `rotationY`.
-/

public section

open Matrix

namespace TauCeti.Matrix.SpecialOrthogonalGroup

attribute [local instance] starRingOfComm

/-! ### Third-axis rotations `rotationZ` -/

/-- Counterclockwise rotation of `ℝ³` about the third axis by angle `α`. -/
noncomputable def rotationZ (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos α, -Real.sin α, 0; Real.sin α, Real.cos α, 0; 0, 0, 1]

/-- Unfolding lemma for `TauCeti.Matrix.SpecialOrthogonalGroup.rotationZ`. -/
theorem rotationZ_def (α : ℝ) :
    rotationZ α = !![Real.cos α, -Real.sin α, 0; Real.sin α, Real.cos α, 0; 0, 0, 1] :=
  (rfl)

/-- Rotating about the third axis by `0` is the identity. -/
@[simp]
theorem rotationZ_zero : rotationZ 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotationZ]

/-- Rotations about the third axis add under matrix multiplication. -/
theorem rotationZ_add (a b : ℝ) : rotationZ (a + b) = rotationZ a * rotationZ b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationZ, Real.cos_add, Real.sin_add, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Shifting the third-axis rotation angle by `2π` leaves the matrix unchanged. -/
theorem rotationZ_add_two_pi (α : ℝ) : rotationZ (α + 2 * Real.pi) = rotationZ α := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotationZ]

/-- Shifting the third-axis rotation angle by `-2π` leaves the matrix unchanged. -/
theorem rotationZ_sub_two_pi (α : ℝ) : rotationZ (α - 2 * Real.pi) = rotationZ α := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotationZ]

/-- Transposing a third-axis rotation negates its angle. -/
@[simp]
theorem rotationZ_transpose (α : ℝ) : (rotationZ α)ᵀ = rotationZ (-α) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotationZ]

/-- Left-multiplying `rotationZ α` by `rotationZ (-α)` gives the identity. -/
@[simp]
theorem rotationZ_neg_mul_self (α : ℝ) : rotationZ (-α) * rotationZ α = 1 := by
  rw [← rotationZ_add, neg_add_cancel, rotationZ_zero]

/-- Right-multiplying `rotationZ α` by `rotationZ (-α)` gives the identity. -/
@[simp]
theorem rotationZ_mul_neg_self (α : ℝ) : rotationZ α * rotationZ (-α) = 1 := by
  rw [← rotationZ_add, add_neg_cancel, rotationZ_zero]

/-- Every third-axis rotation lies in `SO(3)`. -/
theorem rotationZ_mem_specialOrthogonalGroup (α : ℝ) :
    rotationZ α ∈ _root_.Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [_root_.Matrix.mem_specialOrthogonalGroup_iff, _root_.Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [rotationZ_transpose, rotationZ_mul_neg_self]
  · rw [_root_.Matrix.det_fin_three]
    simp only [rotationZ_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_one, mul_zero, zero_mul, add_zero, sub_zero, neg_mul, sub_neg_eq_add]
    linear_combination Real.cos_sq_add_sin_sq α

/-! ### Second-axis rotations `rotationY` -/

/-- Counterclockwise rotation of `ℝ³` about the second axis by angle `β`. -/
noncomputable def rotationY (β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos β, 0, Real.sin β; 0, 1, 0; -Real.sin β, 0, Real.cos β]

/-- Unfolding lemma for `TauCeti.Matrix.SpecialOrthogonalGroup.rotationY`. -/
theorem rotationY_def (β : ℝ) :
    rotationY β = !![Real.cos β, 0, Real.sin β; 0, 1, 0; -Real.sin β, 0, Real.cos β] :=
  (rfl)

/-- Rotating about the second axis by `0` is the identity. -/
@[simp]
theorem rotationY_zero : rotationY 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotationY]

/-- Rotations about the second axis add under matrix multiplication. -/
theorem rotationY_add (a b : ℝ) : rotationY (a + b) = rotationY a * rotationY b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationY, Real.cos_add, Real.sin_add, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Shifting the second-axis rotation angle by `2π` leaves the matrix unchanged. -/
theorem rotationY_add_two_pi (β : ℝ) : rotationY (β + 2 * Real.pi) = rotationY β := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotationY]

/-- Shifting the second-axis rotation angle by `-2π` leaves the matrix unchanged. -/
theorem rotationY_sub_two_pi (β : ℝ) : rotationY (β - 2 * Real.pi) = rotationY β := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotationY]

/-- Transposing a second-axis rotation negates its angle. -/
@[simp]
theorem rotationY_transpose (β : ℝ) : (rotationY β)ᵀ = rotationY (-β) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotationY]

/-- Left-multiplying `rotationY β` by `rotationY (-β)` gives the identity. -/
@[simp]
theorem rotationY_neg_mul_self (β : ℝ) : rotationY (-β) * rotationY β = 1 := by
  rw [← rotationY_add, neg_add_cancel, rotationY_zero]

/-- Right-multiplying `rotationY β` by `rotationY (-β)` gives the identity. -/
@[simp]
theorem rotationY_mul_neg_self (β : ℝ) : rotationY β * rotationY (-β) = 1 := by
  rw [← rotationY_add, add_neg_cancel, rotationY_zero]

/-- Every second-axis rotation lies in `SO(3)`. -/
theorem rotationY_mem_specialOrthogonalGroup (β : ℝ) :
    rotationY β ∈ _root_.Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [_root_.Matrix.mem_specialOrthogonalGroup_iff, _root_.Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [rotationY_transpose, rotationY_mul_neg_self]
  · rw [_root_.Matrix.det_fin_three]
    simp only [rotationY_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_one, mul_zero, zero_mul, add_zero, sub_zero, mul_neg, sub_neg_eq_add]
    linear_combination Real.cos_sq_add_sin_sq β

end TauCeti.Matrix.SpecialOrthogonalGroup
