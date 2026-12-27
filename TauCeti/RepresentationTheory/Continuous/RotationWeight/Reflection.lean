/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import TauCeti.RepresentationTheory.Continuous.RotationWeight.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-!
# The reflection of the rotation weights of a representation of `GL(2, ℝ)`

The matrix `J = diag(-1, 1)` satisfies `J⁻¹ k_θ J = k_{-θ}` for the rotations `k_θ`. So in every
continuous complex representation `π` of `GL(2, ℝ)` the operator `π(J)` exchanges the weight spaces
of `ℓ` and `-ℓ` under the rotations (`ContRepresentation.apply_J_mem_rotationWeightSpace_iff`).
-/

public section

open Matrix.SpecialLinearGroup (rotation mapGL)
open UpperHalfPlane (J)

namespace ContRepresentation

variable {V : Type*} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module ℂ V]

/-- **The reflection `J = diag(-1, 1)` exchanges the weights `ℓ` and `-ℓ`** of a representation of
`GL(2, ℝ)` under the rotations. -/
theorem apply_J_mem_rotationWeightSpace_iff (π : ContRepresentation ℂ (GL (Fin 2) ℝ) V) {ℓ : ℤ}
    {v : V} :
    π J v ∈ (π.restrict (mapGL ℝ)).rotationWeightSpace ℓ ↔
      v ∈ (π.restrict (mapGL ℝ)).rotationWeightSpace (-ℓ) := by
  have hinj : Function.Injective (π J) := (π.toRepresentation.apply_bijective J).injective
  have hJ (θ : ℝ) : π (mapGL ℝ (rotation θ)) (π J v) = π J (π (mapGL ℝ (rotation (-θ))) v) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
      ← Matrix.SpecialLinearGroup.conjJ_rotation,
      ← Matrix.SpecialLinearGroup.inv_J_mul_mapGL_mul_J]
    group
  simp only [mem_rotationWeightSpace, restrict_apply, hJ, ← map_smul, hinj.eq_iff]
  rw [(Equiv.neg ℝ).forall_congr_left]
  simp

end ContRepresentation
