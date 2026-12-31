/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.PointwiseRegularity
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity

/-!
# Regularity of differential forms at a point of the model space

## Main results

* `TauCeti.RoughForm.isContMDiffAt_modelSpace_iff`: over the model space, a form is `C^n` at a point
  as a section exactly when it is so as a function into the space of alternating maps. This is the
  pointwise version of `TauCeti.isSmoothForm_modelSpace_iff`.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- Over the model space, a form is `C^n` at a point as a section exactly when it is `C^n` there as
a function into the space of alternating maps. -/
theorem RoughForm.isContMDiffAt_modelSpace_iff {n : ℕ∞ω} {φ : RoughForm 𝓘(ℝ, E) E F k} {x : E} :
    φ.IsContMDiffAt n x ↔ ContDiffAt ℝ (E := E) (F := E [⋀^Fin k]→L[ℝ] F) n φ x := by
  refine ⟨fun h ↦ contDiffWithinAt_univ.1
    (contDiffWithinAt_of_contMDiffWithinAt_modelSpace h.contMDiffWithinAt), fun h ↦ ?_⟩
  refine contMDiffAt_form_of_contDiffWithinAt_inChartAt_self ?_
  rw [inChartAt_modelSpace, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
  exact ContDiffAt.contDiffWithinAt h

end TauCeti
