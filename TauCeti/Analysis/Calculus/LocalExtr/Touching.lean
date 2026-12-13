/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.LineDeriv
import TauCeti.Topology.Order.LocalExtr

/-!
# Fermat's rule and touching functions

On a real topological vector space, the Fréchet derivative of a real-valued function vanishes
at a local maximum. Restricting to lines reduces this to Fermat's theorem in one variable.

If two real-valued functions satisfy `g ≤ φ` near a point `x`, with equality at `x`, then
`g - φ` has a local maximum at `x`. By Fermat's theorem, if both are differentiable at `x`,
then their derivatives at `x` agree.

## Main results

* `IsLocalMax.hasFDerivAt_eq_zero'`: Fermat's rule without a norm on the domain.
* `HasFDerivAt.eq_of_eventuallyLE`: touching functions have equal Fréchet derivatives.
-/

public section

open Filter
open scoped Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {g φ : E → ℝ} {g' φ' : E →L[ℝ] ℝ} {x : E}

/-- **Fermat's rule** for a local maximum on a real topological vector space.
This extends `IsLocalMax.hasFDerivAt_eq_zero` to domains without a norm. -/
theorem IsLocalMax.hasFDerivAt_eq_zero' (h : IsLocalMax g x) (hg : HasFDerivAt g g' x) :
    g' = 0 := by
  ext v
  apply h.hasLineDerivAt_eq_zero (b := v)
  rw [hasLineDerivAt_iff_tendsto_slope_zero]
  simpa only [inv_inv] using hg.lim v (c := fun r : ℝ ↦ r⁻¹) tendsto_norm_inv_nhdsNE_zero_atTop

/-- If `g ≤ φ` near `x` with equality at `x`, and both are differentiable at `x`, then their
derivatives at `x` agree: `g - φ` has a local maximum at `x`. -/
theorem HasFDerivAt.eq_of_eventuallyLE (hg : HasFDerivAt g g' x) (hφ : HasFDerivAt φ φ' x)
    (hle : g ≤ᶠ[𝓝 x] φ) (heq : g x = φ x) : g' = φ' := by
  have hmax := TauCeti.isLocalMax_sub_of_eventuallyLE heq.symm hle
  exact sub_eq_zero.mp (hmax.hasFDerivAt_eq_zero' (hg.sub hφ))
