/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.SymmetricSpace

/-!
# Checks for the symmetric space `GL(2, ℝ) ⧸ ℝ^× · O(2) ≃ₜ ℍ`

The reflection `diag(-1, 1)` and the scalar `2 · 1` lie in the stabilizer `ℝ^× · O(2)` of the
model `GL(2, ℝ)`, while the dilation `diag(2, 1)` does not: its class in the symmetric space is
the point `2i`, not the base point `i`.
-/

public section

open UpperHalfPlane Matrix TauCeti TauCeti.FiniteCartanMatrixModel

namespace TauCeti.UpperHalfPlaneSymmetricSpaceExamples

/-- The reflection `diag(-1, 1)`. -/
noncomputable def reflectionGL : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![-1, 0; 0, 1] (by norm_num [det_fin_two])

/-- The scalar matrix `2 · 1`. -/
noncomputable def scalarGL : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![2, 0; 0, 2] (by norm_num [det_fin_two])

/-- The dilation `diag(2, 1)`. -/
noncomputable def dilationGL : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![2, 0; 0, 1] (by norm_num [det_fin_two])

/-- `diag(-1, 1)` is orthogonal, so it lies in `ℝ^× · O(2)`. -/
theorem reflectionGL_mem : reflectionGL ∈ (generalLinear 2).conformalCompactSubgroup := by
  rw [mem_generalLinear_conformalCompactSubgroup_iff]
  refine ⟨1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reflectionGL, Matrix.mul_apply, Fin.sum_univ_two]

-- `2 · 1` is a scalar, so it lies in `ℝ^× · O(2)` (with `gᵀ g = 4 · 1`).
example : scalarGL ∈ (generalLinear 2).conformalCompactSubgroup := by
  rw [mem_generalLinear_conformalCompactSubgroup_iff]
  refine ⟨Units.mk0 4 four_ne_zero, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [scalarGL, Matrix.mul_apply, Fin.sum_univ_two]

-- `diag(2, 1)` does not lie in `ℝ^× · O(2)`: `gᵀ g = diag(4, 1)` is not scalar.
example : dilationGL ∉ (generalLinear 2).conformalCompactSubgroup := by
  rw [mem_generalLinear_conformalCompactSubgroup_iff]
  rintro ⟨u, hu⟩
  have h₀₀ := congrFun₂ hu 0 0
  have h₁₁ := congrFun₂ hu 1 1
  simp [dilationGL, Matrix.mul_apply, Fin.sum_univ_two] at h₀₀ h₁₁
  linarith

-- The point `2i` of `ℍ`.
example : (UpperHalfPlane.symmetricSpaceHomeomorph (QuotientGroup.mk dilationGL) : ℂ) =
    2 * Complex.I := by
  rw [UpperHalfPlane.symmetricSpaceHomeomorph_mk,
    coe_smul_of_det_pos (by simp [dilationGL, det_fin_two])]
  simp [num, denom, dilationGL]

-- The orientation-reversing reflection `diag(-1, 1)`, acting by `z ↦ -conj z`, fixes `i`.
example : reflectionGL • UpperHalfPlane.I = UpperHalfPlane.I := by
  rw [← MulAction.mem_stabilizer_iff, UpperHalfPlane.stabilizer_I_eq_conformalCompactSubgroup]
  exact reflectionGL_mem

end TauCeti.UpperHalfPlaneSymmetricSpaceExamples
