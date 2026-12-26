/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Dynamics.Ergodic.ConullFlow.Basic
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Transport of densities by a flow defined almost everywhere

Let `Φ` be a conull flow on `(X, μ)`. The time-`t` map transports the density `W` with respect to
`μ` to the density `W ∘ Φ (-t)` (`TauCeti.ConullFlow.map_timeMap_withDensity`).

Let `Z` be a random initial point whose law is absolutely continuous with respect to `μ`. Almost
surely `Z` lies in the carrier, so its trajectory `t ↦ Φ_t Z` is defined for all times
(`TauCeti.ConullFlow.ae_exists_forall_timeMap_eq_vadd`). If the law of `Z` has density `W`, then the
law of `Φ_t Z` has density `W ∘ Φ (-t)` (`TauCeti.ConullFlow.map_timeMap_comp_eq_withDensity`).

No measurability of `W` is needed.
-/

public section

open MeasureTheory Set Function
open scoped ENNReal

namespace TauCeti

namespace ConullFlow

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} (Φ : ConullFlow μ)

/-- **Transport of densities.** The time-`t` map of a conull flow carries the measure with density
`W` to the measure with density `W ∘ Φ (-t)`. -/
theorem map_timeMap_withDensity (W : X → ℝ≥0∞) (t : ℝ) :
    (μ.withDensity W).map (Φ.timeMap t) = μ.withDensity (W ∘ Φ.timeMap (-t)) := by
  have h := (Φ.timeEquiv t).map_withDensity μ W
  simp only [coe_timeEquiv, coe_timeEquiv_symm, (Φ.measurePreserving_timeMap t).map_eq] at h
  exact h

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → X}

/-- A random point whose law is absolutely continuous with respect to `μ` almost surely lies in the
carrier. -/
theorem ae_mem_carrier_of_map_absolutelyContinuous (hZ : AEMeasurable Z P) (hac : P.map Z ≪ μ) :
    ∀ᵐ ω ∂P, Z ω ∈ Φ.carrier :=
  ae_of_ae_map hZ (hac.ae_le Φ.ae_mem_carrier)

/-- A random point whose law is absolutely continuous with respect to `μ` almost surely has a
trajectory that is defined for all times: it is a point `x` of the carrier, and `Φ_t x` is given by
the flow on the carrier for every `t`. -/
theorem ae_exists_forall_timeMap_eq_vadd (hZ : AEMeasurable Z P) (hac : P.map Z ≪ μ) :
    ∀ᵐ ω ∂P, ∃ x : Φ.carrier, (x : X) = Z ω ∧
      ∀ t : ℝ, Φ.timeMap t (Z ω) = (t +ᵥ x : Φ.carrier) := by
  filter_upwards [Φ.ae_mem_carrier_of_map_absolutelyContinuous hZ hac] with ω hω
  exact ⟨⟨Z ω, hω⟩, rfl, fun t ↦ timeMap_of_mem t hω⟩

/-- If the law of a random initial point `Z` has density `W` with respect to `μ`, then the law of
the point `Φ_t Z` at time `t` has density `W ∘ Φ (-t)`. -/
theorem map_timeMap_comp_eq_withDensity (hZ : AEMeasurable Z P) {W : X → ℝ≥0∞}
    (hW : P.map Z = μ.withDensity W) (t : ℝ) :
    P.map (fun ω ↦ Φ.timeMap t (Z ω)) = μ.withDensity (W ∘ Φ.timeMap (-t)) := by
  rw [← Φ.map_timeMap_withDensity, ← hW,
    AEMeasurable.map_map_of_aemeasurable (Φ.measurable_timeMap t).aemeasurable hZ, comp_def]

end ConullFlow

end TauCeti
