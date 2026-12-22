/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Lie.Subgroup.Unitary.LieAlgebra
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.FinTwo

/-!
# The one-parameter group of rotations of `O(2)`

The rotations `θ ↦ r_θ = exp(θJ)` form a smooth curve in the Lie group
`O(2) = unitary (Matrix (Fin 2) (Fin 2) ℝ)`. Its tangent vector at `θ = 0` is an element of the Lie
algebra of `O(2)`, and differentiating a function on `O(2)` at `1` along it is differentiating its
restriction to the rotations at `θ = 0`.

## Main definitions

* `TauCeti.orthogonalRotationTangent`: the tangent vector at `1` of the rotations.

## Main results

* `TauCeti.contMDiff_orthogonalRotation`: `θ ↦ r_θ` is a smooth map `ℝ → O(2)`.
* `TauCeti.hasDerivAt_comp_orthogonalRotation`: the differential at `1` of a function `φ` on `O(2)`,
  applied to `TauCeti.orthogonalRotationTangent`, is the derivative of `θ ↦ φ r_θ` at `θ = 0`.
-/

public section

noncomputable section

open Manifold Matrix
open scoped ContDiff Matrix.Norms.Operator

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

namespace TauCeti

/-- The one-parameter group of rotations is smooth. -/
theorem contMDiff_orthogonalRotation :
    ContMDiff 𝓘(ℝ, ℝ) (Unitary.model (Matrix (Fin 2) (Fin 2) ℝ)) ∞ orthogonalRotation := by
  rw [Unitary.contMDiff_iff]
  refine ContDiff.contMDiff ?_
  have h : (fun θ : ℝ ↦ (orthogonalRotation θ : Matrix (Fin 2) (Fin 2) ℝ)) = fun θ ↦
      Real.cos θ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin θ • !![0, 1; -1, 0] := by
    funext θ
    rw [coe_orthogonalRotation]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [h]
  exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

/-- The tangent vector at `1` of the one-parameter group of rotations. -/
def orthogonalRotationTangent :
    GroupLieAlgebra (Unitary.model (Matrix (Fin 2) (Fin 2) ℝ)) (orthogonalGroup (Fin 2) ℝ) :=
  mfderiv 𝓘(ℝ, ℝ) (Unitary.model (Matrix (Fin 2) (Fin 2) ℝ)) orthogonalRotation 0 (1 : ℝ)

/-- The differential at `1` along the rotations is the derivative at `θ = 0`. -/
theorem hasDerivAt_comp_orthogonalRotation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : orthogonalGroup (Fin 2) ℝ → E}
    (hφ : MDifferentiableAt (Unitary.model (Matrix (Fin 2) (Fin 2) ℝ)) 𝓘(ℝ, E) φ 1) :
    HasDerivAt (fun θ ↦ φ (orthogonalRotation θ))
      (mfderiv (Unitary.model (Matrix (Fin 2) (Fin 2) ℝ)) 𝓘(ℝ, E) φ 1
        orthogonalRotationTangent) 0 := by
  have hr := (contMDiff_orthogonalRotation.mdifferentiable (by simp) 0).hasMFDerivAt
  rw [← orthogonalRotation_zero] at hφ ⊢
  exact (hasFDerivAt_iff_hasDerivAt (𝕜 := ℝ) (F := E)).1
    (hasMFDerivAt_iff_hasFDerivAt.1 (hφ.hasMFDerivAt.comp 0 hr))

end TauCeti
