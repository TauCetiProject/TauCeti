/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Complexification

/-!
# Completeness of the complexification

The `L²` complexification of a real normed space is complete exactly when the space is. That it is
complete when the space is, is the instance `WithLp.instComplexificationCompleteSpace`.

## Main results

* `WithLp.completeSpace_complexification_iff`: the equivalence.
-/

public section

open TauCeti

namespace WithLp

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The `L²` complexification of a real normed space is complete exactly when the space is. -/
theorem completeSpace_complexification_iff :
    CompleteSpace (WithLp 2 (Complexification X)) ↔ CompleteSpace X :=
  -- The real vectors embed isometrically, with the continuous left inverse `re`.
  ⟨fun _ ↦ CompleteSpace.of_comp_eq_id (complexificationReCLM X) (complexificationOfRealₗᵢ X)
    (funext complexificationReCLM_complexificationOfRealₗᵢ) (complexificationReCLM X).continuous
    (complexificationOfRealₗᵢ X).isometry.uniformContinuous, fun _ ↦ inferInstance⟩

end WithLp
