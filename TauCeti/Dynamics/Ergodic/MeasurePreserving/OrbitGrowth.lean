/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.IdentDistrib.Basic

/-!
# Sublinear growth along an orbit

If a real-valued function is integrable, then almost everywhere along a
measure-preserving orbit each fixed multiple of the function is eventually
bounded by the iterate number.
-/

public section

namespace MeasureTheory.MeasurePreserving

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

open Filter

/-- Along almost every orbit of a measure-preserving map, an integrable real function grows
more slowly than any positive linear function. No independence of the iterates is needed. -/
theorem ae_eventually_mul_comp_iterate_le {T : α → α} (hT : MeasurePreserving T μ μ)
    {f : α → ℝ} (hi : Integrable f μ) (L : ℝ) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, L * f (T^[n] x) ≤ n := by
  let Y : α → ℝ := fun x ↦ L * f x
  have hid (n : ℕ) : ProbabilityTheory.IdentDistrib (Y ∘ T^[n]) Y μ μ := by
    have hY : AEMeasurable Y (μ.map (T^[n])) := by
      rw [(hT.iterate n).map_eq]
      exact (hi.const_mul L).aemeasurable
    exact ((hT.iterate n).hasLaw.identDistrib ProbabilityTheory.HasLaw.id).comp_of_aemeasurable hY
  exact TauCeti.Probability.ae_eventually_le_natCast_of_identDistrib hid (hi.const_mul L)

end MeasureTheory.MeasurePreserving
