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
    CompleteSpace (WithLp 2 (Complexification X)) ↔ CompleteSpace X := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  -- The real vectors are the range of an isometry with the continuous left inverse `re`.
  have hcl : IsClosed (Set.range (complexificationOfRealₗᵢ X)) :=
    Function.LeftInverse.isClosed_range (complexificationReCLM_complexificationOfRealₗᵢ (X := X))
      (complexificationReCLM X).continuous (complexificationOfRealₗᵢ X).continuous
  exact (completeSpace_iff_isComplete_range
    (complexificationOfRealₗᵢ X).isometry.isUniformInducing).2 hcl.isComplete

end WithLp
