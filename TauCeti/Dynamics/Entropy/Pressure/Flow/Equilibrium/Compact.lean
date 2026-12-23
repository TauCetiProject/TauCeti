/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.Dynamics.Entropy.Pressure.Flow.Equilibrium.Basic
import TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Compact
import TauCeti.Dynamics.Entropy.Pressure.Flow.Variational

/-!
# Existence and compactness of equilibrium states of a flow

Let `ϕ` be a continuous real flow on a nonempty compact metric space whose time-one entropy is upper
semicontinuous on the flow-invariant probabilities. Then every continuous potential has an
equilibrium state (`Flow.exists_isFlowEquilibriumState`), and the equilibrium states form a compact
set (`Flow.isCompact_setOf_isFlowEquilibriumState`). The entropy may be infinite: then some
flow-invariant probability has infinite entropy
(`Flow.exists_flowInvariantProbability_measureEntropy_eq_top`).
-/

public section

open Dynamics MeasureTheory Set TauCeti
open scoped ENNReal

namespace Flow

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {ϕ : Flow ℝ X}

/-- If the time-one entropy is upper semicontinuous on the flow-invariant probabilities, the
equilibrium states of a flow form a compact set. -/
theorem isCompact_setOf_isFlowEquilibriumState (F : C(X, ℝ))
    (husc : UpperSemicontinuousOn (fun η : ProbabilityMeasure X ↦
      (measureEntropy (η : Measure X) (ϕ 1) : EReal)) (flowInvariantProbabilities ϕ)) :
    IsCompact {η | IsFlowEquilibriumState ϕ F η} := by
  have h := isCompact_setOf_measureEntropy_add_integral_eq_iSup F
    (isCompact_flowInvariantProbabilities ϕ) husc
  rw [← flowTopologicalPressure_eq_iSup_measureEntropy_add_integral] at h
  simpa only [isFlowEquilibriumState_def] using h

/-- If the time-one entropy is upper semicontinuous on the flow-invariant probabilities, every
continuous potential has an equilibrium state. -/
theorem exists_isFlowEquilibriumState [Nonempty X] (F : C(X, ℝ))
    (husc : UpperSemicontinuousOn (fun η : ProbabilityMeasure X ↦
      (measureEntropy (η : Measure X) (ϕ 1) : EReal)) (flowInvariantProbabilities ϕ)) :
    ∃ η, IsFlowEquilibriumState ϕ F η := by
  obtain ⟨η, hη, h⟩ := exists_measureEntropy_add_integral_eq_iSup F
    (isCompact_flowInvariantProbabilities ϕ) (flowInvariantProbabilities_nonempty ϕ) husc
  exact ⟨η, (isFlowEquilibriumState_def ϕ F η).2
    ⟨hη, h.trans (flowTopologicalPressure_eq_iSup_measureEntropy_add_integral ϕ F).symm⟩⟩

/-- If the time-one entropy is upper semicontinuous on the flow-invariant probabilities and the
topological entropy is infinite, some flow-invariant probability has infinite entropy. -/
theorem exists_flowInvariantProbability_measureEntropy_eq_top [Nonempty X]
    (husc : UpperSemicontinuousOn (fun η : ProbabilityMeasure X ↦
      (measureEntropy (η : Measure X) (ϕ 1) : EReal)) (flowInvariantProbabilities ϕ))
    (htop : coverEntropy (ϕ 1) univ = ⊤) :
    ∃ η ∈ flowInvariantProbabilities ϕ, measureEntropy (η : Measure X) (ϕ 1) = ∞ := by
  obtain ⟨η, hη⟩ := exists_isFlowEquilibriumState (ϕ := ϕ) 0 husc
  exact ⟨η, (isFlowEquilibriumState_iff_measureEntropy_eq_top htop).1 hη⟩

end Flow
