/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Projections of Euclidean space onto some of its coordinates

For an injection `I : Fin k ↪ Fin n` of coordinate indices, `TauCeti.coordProj I` is the continuous
linear projection `v ↦ (v (I j))ⱼ` of `ℝⁿ` onto `ℝᵏ`.

## Main declarations

* `TauCeti.coordProj I`: the projection, with coordinates `TauCeti.coordProj_apply`.
* `TauCeti.coordProj_surjective`: it is surjective.
* `TauCeti.norm_coordProj_sq`: the squared norm of a projection.
-/

public section

namespace TauCeti

variable {k n : ℕ}

/-- The coordinate projection `v ↦ (v (I j))ⱼ` of `ℝⁿ` onto the coordinates chosen by `I`. -/
noncomputable def coordProj (I : Fin k ↪ Fin n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  (EuclideanSpace.equiv (Fin k) ℝ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun j ↦ EuclideanSpace.proj (I j)

@[simp]
theorem coordProj_apply (I : Fin k ↪ Fin n) (v : EuclideanSpace ℝ (Fin n)) (j : Fin k) :
    coordProj I v j = v (I j) := by
  simp [coordProj]

/-- The coordinate projection onto distinct coordinates is surjective. -/
theorem coordProj_surjective (I : Fin k ↪ Fin n) : Function.Surjective (coordProj I) :=
  fun s ↦ ⟨WithLp.toLp 2 (Function.extend I s 0), by ext j; simp [I.injective.extend_apply]⟩

/-- The squared norm of `coordProj I v` is the sum of the squares of the coordinates `v (I j)`. -/
theorem norm_coordProj_sq (I : Fin k ↪ Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    ‖coordProj I v‖ ^ 2 = ∑ j, v (I j) ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq]

end TauCeti
