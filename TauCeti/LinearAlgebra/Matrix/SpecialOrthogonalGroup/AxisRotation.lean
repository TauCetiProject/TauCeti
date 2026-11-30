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
# Second-axis rotations of `ℝ³`

Counterclockwise three-dimensional rotations about the second coordinate axis,
`TauCeti.Matrix.SpecialOrthogonalGroup.rotationY`, form a one-parameter subgroup of `SO(3)` of
period `2π`. Third-axis rotations are already provided as a circle homomorphism by
`TauCeti.SU2.rotationTorusHom` in `TauCeti/RepresentationTheory/SU2/RotationTorus.lean`.

## Main definitions

* `TauCeti.Matrix.SpecialOrthogonalGroup.rotationY`: counterclockwise `3 × 3` rotation matrix
  about the second coordinate axis.

## Main results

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
    simp [rotationY]
    linear_combination Real.cos_sq_add_sin_sq β

end TauCeti.Matrix.SpecialOrthogonalGroup
