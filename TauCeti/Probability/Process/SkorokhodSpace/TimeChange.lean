/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Basic

import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Time changes of càdlàg paths

Precomposition of a càdlàg path by an order isomorphism of the time axis is again càdlàg. This
module defines that time change and computes its values and jump sizes.

## Main declarations

* `TauCeti.Cadlag.timeChange`: precomposition by a time order isomorphism.
* `TauCeti.Cadlag.timeChange_apply` and `TauCeti.Cadlag.jumpSize_timeChange`: values and jump
  sizes after a time change.
-/

public section

open Function
open scoped NNReal

namespace TauCeti.Cadlag

variable {E : Type*}

/-- Precomposition of `x` by an order isomorphism `c` of the time axis. This is a time change,
not general composition with a clock path. -/
noncomputable def timeChange [TopologicalSpace E] (x : Cadlag E) (c : ℝ≥0 ≃o ℝ≥0) : Cadlag E :=
  ⟨fun t ↦ x (c t), x.isCadlag.comp_strictMono c.strictMono c.continuous⟩

section Eval

variable [TopologicalSpace E]

/-- Evaluation after a time change is evaluation at the changed time. -/
@[simp] theorem timeChange_apply (x : Cadlag E) (c : ℝ≥0 ≃o ℝ≥0) (t : ℝ≥0) :
    x.timeChange c t = x (c t) := (rfl)

/-- The function underlying a time change is precomposition by the clock. -/
@[simp] theorem coe_timeChange (x : Cadlag E) (c : ℝ≥0 ≃o ℝ≥0) :
    ⇑(x.timeChange c) = x ∘ c := (rfl)

end Eval

/-- The jump size of `x.timeChange c` at `t` equals the jump size of `x` at `c t`. -/
@[simp] theorem jumpSize_timeChange [PseudoMetricSpace E] (x : Cadlag E)
    (c : ℝ≥0 ≃o ℝ≥0) (t : ℝ≥0) :
    (x.timeChange c).jumpSize t = x.jumpSize (c t) := by
  rw [jumpSize_eq_dist, jumpSize_eq_dist, timeChange_apply, coe_timeChange,
    OrderIso.leftLim_comp]

end TauCeti.Cadlag
