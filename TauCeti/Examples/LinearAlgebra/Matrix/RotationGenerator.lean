/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo

/-!
# The generator of the plane rotations

The real matrix `!![0, 1; -1, 0]` (`TauCeti.Examples.rotationGenerator`) generates the rotations of
the plane: `exp (θ • !![0, 1; -1, 0])` is a rotation by
`Matrix.SpecialLinearGroup.exp_smul_eq_coe_rotation`. Its complex eigenvalues are `±i`
(`TauCeti.Examples.spectrum_rotationGenerator`), on the imaginary axis, and it has no real
eigenvalue (`TauCeti.Examples.spectrum_real_rotationGenerator`). It is not symmetric
(`TauCeti.Examples.not_isSymm_rotationGenerator`), and its quadratic form vanishes
(`TauCeti.Examples.dotProduct_rotationGenerator_mulVec`). Examples in several files use it to show
that a hypothesis on symmetry or on the real parts of the eigenvalues is needed.
-/

public section

open Matrix Complex

namespace TauCeti.Examples

/-- The generator `!![0, 1; -1, 0]` of the rotations of the plane. The sign is that of
`Matrix.SpecialLinearGroup.rotation θ = !![cos θ, sin θ; -sin θ, cos θ]`; the negative
`!![0, -1; 1, 0]` generates the same rotations with the angle reversed. -/
abbrev rotationGenerator : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- The complex eigenvalues of the rotation generator `!![0, 1; -1, 0]` are `± i`. -/
theorem spectrum_rotationGenerator :
    spectrum ℂ (rotationGenerator.map (algebraMap ℝ ℂ)) = {I, -I} :=
  spectrum_eq_pair_fin_two (by simp [trace_fin_two]) (by simp [det_fin_two])

/-- The rotation generator has no real eigenvalue. -/
theorem spectrum_real_rotationGenerator : spectrum ℝ rotationGenerator = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z hz ↦ ?_
  rw [mem_spectrum_iff_fin_two] at hz
  simp [trace_fin_two, det_fin_two] at hz
  nlinarith [sq_nonneg z]

/-- The rotation generator is not symmetric. -/
theorem not_isSymm_rotationGenerator : ¬ rotationGenerator.IsSymm := fun h ↦ by
  have := h.apply 1 0
  norm_num [rotationGenerator] at this

/-- The quadratic form of the rotation generator vanishes: `ξ ⬝ᵥ A *ᵥ ξ = 0`. -/
theorem dotProduct_rotationGenerator_mulVec (ξ : Fin 2 → ℝ) :
    ξ ⬝ᵥ (rotationGenerator *ᵥ ξ) = 0 := by
  simp [rotationGenerator, dotProduct, Fin.sum_univ_two, mulVec]
  ring

end TauCeti.Examples
