/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Dynamics.Flow
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.MeasureTheory.Integral.MeasurePreservingDeriv

/-!
# Integrals of derivatives along a measure-preserving flow

If a continuous flow on `X` preserves a measure `μ`, then the integral over `X` of the derivative
along the flow of an integrable function is zero. For instance, a one-parameter subgroup of a group
acts on an orbit space with an invariant measure by such a flow. Applied to a product `f * f'`, the
statement is integration by parts for the derivative along the flow.

For the integral along a single orbit see `TauCeti.Dynamics.Flow.OrbitIntegral`.

## Main results

* `Flow.integral_eq_zero_of_hasDerivAt`: `∫ F' dμ = 0` for the derivative `F'` of `F` along a
  measure-preserving flow.
-/

public section

open MeasureTheory

namespace Flow

/-- **The integral of a derivative along a measure-preserving flow vanishes.** Let `φ` be a
continuous flow on `X` that preserves the measure `μ`, and let `F` be integrable. If `F` has
derivative `F'` along the flow, then `∫ F' dμ = 0`. -/
theorem integral_eq_zero_of_hasDerivAt {X E : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : Flow ℝ X)
    {μ : Measure X} (h_map : ∀ t, μ.map (φ t) = μ) {F F' : X → E} (hF : Integrable F μ)
    (h_deriv : ∀ x, HasDerivAt (fun t ↦ F (φ t x)) (F' x) 0) : ∫ x, F' x ∂μ = 0 := by
  refine integral_eq_zero_of_hasDerivAt_comp (φ := φ) φ.cont'.measurable (fun t _ ↦ h_map t) hF
    (.of_forall fun x t _ ↦ ?_)
  have h := h_deriv (φ t x)
  simp only [← φ.map_add] at h
  rw [← sub_self t] at h
  simpa only [sub_add_cancel] using h.comp_sub_const t t

end Flow
