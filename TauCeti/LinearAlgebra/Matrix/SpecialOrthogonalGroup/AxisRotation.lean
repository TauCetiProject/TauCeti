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
period `2π`.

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
  `TauCeti.Matrix.SpecialOrthogonalGroup.rotationZ_mem_specialOrthogonalGroup`: group,
  periodicity, and `SO(3)` membership properties of `rotationZ`.
* `TauCeti.Matrix.SpecialOrthogonalGroup.rotationY_zero`,
  `TauCeti.Matrix.SpecialOrthogonalGroup.rotationY_add`,
  `TauCeti.Matrix.SpecialOrthogonalGroup.rotationY_add_two_pi`,
  `TauCeti.Matrix.SpecialOrthogonalGroup.rotationY_sub_two_pi`,
  `TauCeti.Matrix.SpecialOrthogonalGroup.rotationY_mem_specialOrthogonalGroup`: group,
  periodicity, and `SO(3)` membership properties of `rotationY`.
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

/-- Every third-axis rotation lies in `SO(3)`. -/
theorem rotationZ_mem_specialOrthogonalGroup (α : ℝ) :
    rotationZ α ∈ _root_.Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [_root_.Matrix.mem_specialOrthogonalGroup_iff, _root_.Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · have hT : (rotationZ α)ᵀ = rotationZ (-α) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [rotationZ]
    rw [hT, ← rotationZ_add, add_neg_cancel, rotationZ_zero]
  · rw [_root_.Matrix.det_fin_three]
    simp [rotationZ]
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

/-- Every second-axis rotation lies in `SO(3)`. -/
theorem rotationY_mem_specialOrthogonalGroup (β : ℝ) :
    rotationY β ∈ _root_.Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [_root_.Matrix.mem_specialOrthogonalGroup_iff, _root_.Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · have hT : (rotationY β)ᵀ = rotationY (-β) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [rotationY]
    rw [hT, ← rotationY_add, add_neg_cancel, rotationY_zero]
  · rw [_root_.Matrix.det_fin_three]
    simp [rotationY]
    linear_combination Real.cos_sq_add_sin_sq β

end TauCeti.Matrix.SpecialOrthogonalGroup
