/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic
public import TauCeti.Geometry.Lie.Exponential.Units.Basic
public import TauCeti.RepresentationTheory.Continuous.Basic
public import TauCeti.RepresentationTheory.WeightSpace

/-!
# Weight spaces of representations of `SL(2, ℝ)` under the rotations

Let `k_θ = rotation θ = !![cos θ, sin θ; -sin θ, cos θ]`. For a continuous complex representation
`π` of `SL(2, ℝ)` and an integer `m`, `ContRepresentation.rotationWeightSpace π m` is the space of
the vectors `v` with `π(k_θ) v = e^{imθ} v` for all real `θ`. It is the weight space
`Representation.weightSpace` of the restriction of `π` to the rotations, for the character
`θ ↦ e^{imθ}`.

## Main declarations

* `ContRepresentation.rotationWeightSpace`: the weight space.
* `ContRepresentation.rotationWeightSpace_def`: it is a weight space in the sense of
  `Representation.weightSpace`.
* `ContRepresentation.mem_rotationWeightSpace`: its defining property.
-/

public section

open Complex (exp I)
open Matrix.SpecialLinearGroup (rotation rotationHom rotationHom_ofAdd)
open scoped MatrixGroups

namespace ContRepresentation

variable {V : Type*} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module ℂ V]

/-- The weight space of weight `m` of a continuous representation `π` of `SL(2, ℝ)` under the
rotations: the vectors `v` with `π(k_θ) v = e^{imθ} v` for all real `θ`. -/
noncomputable def rotationWeightSpace (π : ContRepresentation ℂ SL(2, ℝ) V) (m : ℤ) :
    Submodule ℂ V :=
  (π.restrict rotationHom).toRepresentation.weightSpace
    ((Units.coeHom ℂ).comp (TauCeti.expUnitHom (m * I : ℂ)).toMonoidHom)

/-- The weight space of weight `m` is the weight space `Representation.weightSpace` of the
restriction of `π` to the rotations, for the character `θ ↦ e^{imθ}`. -/
theorem rotationWeightSpace_def (π : ContRepresentation ℂ SL(2, ℝ) V) (m : ℤ) :
    π.rotationWeightSpace m = (π.restrict rotationHom).toRepresentation.weightSpace
      ((Units.coeHom ℂ).comp (TauCeti.expUnitHom (m * I : ℂ)).toMonoidHom) :=
  (rfl)

/-- A vector `v` has weight `m` when `π(k_θ) v = e^{imθ} v` for all real `θ`. -/
@[simp]
theorem mem_rotationWeightSpace {π : ContRepresentation ℂ SL(2, ℝ) V} {m : ℤ} {v : V} :
    v ∈ π.rotationWeightSpace m ↔ ∀ θ : ℝ, π (rotation θ) v = exp (m * θ * I) • v := by
  have hexp (θ : ℝ) : (TauCeti.expUnitHom (m * I : ℂ) (.ofAdd θ) : ℂ) = exp (m * θ * I) := by
    rw [TauCeti.coe_expUnitHom_complex]
    ring_nf
  simp [rotationWeightSpace_def, Multiplicative.forall, ← hexp]

end ContRepresentation
