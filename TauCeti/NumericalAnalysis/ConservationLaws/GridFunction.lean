/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Grid variation

`TauCeti.gridTV v` is the sum of the extended norms of consecutive jumps of a grid function.
It is defined even when the total variation is infinite, and constant grid functions have
zero variation.
-/

public section

open scoped ENNReal

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The total variation `∑ⱼ ‖v (j + 1) - v j‖` of a grid function, in `ℝ≥0∞`. -/
noncomputable def gridTV (v : ℤ → E) : ℝ≥0∞ := ∑' j, ‖v (j + 1) - v j‖ₑ

/-- The defining formula of `gridTV`. -/
theorem gridTV_def (v : ℤ → E) : gridTV v = ∑' j, ‖v (j + 1) - v j‖ₑ :=
  (rfl)

/-- A constant grid function has no variation. -/
@[simp]
theorem gridTV_const (c : E) : gridTV (fun _ : ℤ ↦ c) = 0 := by
  simp [gridTV_def]

end TauCeti
