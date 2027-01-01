/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Primitives on open subsets of the line

A continuous function on an open subset of `ℝ`, which need not be an interval, has a primitive
there: on each component one integrates from a base point of that component.

## Main results

* `ContinuousOn.exists_hasDerivAt_of_isOpen`: existence of a primitive on an open set.
-/

public section

open MeasureTheory

/-- **Primitives on an open set.** A Banach-valued function that is continuous on an open set `s` of
real numbers has a primitive on `s`. -/
theorem ContinuousOn.exists_hasDerivAt_of_isOpen {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {s : Set ℝ} (hf : ContinuousOn f s)
    (hs : IsOpen s) : ∃ F : ℝ → E, ∀ x ∈ s, HasDerivAt F (f x) x := by
  -- The base point of the integral depends only on the component of `x` in `s`.
  let b (C : Set ℝ) : ℝ := Classical.epsilon (· ∈ C)
  refine ⟨fun x ↦ ∫ t in b (connectedComponentIn s x)..x, f t, fun x hx ↦ ?_⟩
  have hxC := mem_connectedComponentIn hx
  have hC := hs.connectedComponentIn.mem_nhds hxC
  have hb : b (connectedComponentIn s x) ∈ connectedComponentIn s x :=
    Classical.epsilon_spec (p := (· ∈ connectedComponentIn s x)) ⟨x, hxC⟩
  have : (connectedComponentIn s x).OrdConnected := isPreconnected_connectedComponentIn.ordConnected
  refine (((hf.mono (connectedComponentIn_subset s x)).hasDerivWithinAt_integral hb hxC).hasDerivAt
    hC).congr_of_eventuallyEq ?_
  filter_upwards [hC] with y hy
  rw [connectedComponentIn_eq hy]
