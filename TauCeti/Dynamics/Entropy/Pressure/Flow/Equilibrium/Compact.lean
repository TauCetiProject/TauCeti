/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.Dynamics.Entropy.Pressure.Flow.Equilibrium
import TauCeti.Dynamics.Entropy.Pressure.Flow.Variational
import TauCeti.MeasureTheory.Integral.ContinuousMap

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

private theorem upperSemicontinuousOn_measureEntropy_add_integral (F : C(X, ℝ))
    (husc : UpperSemicontinuousOn (fun η : ProbabilityMeasure X ↦
      (measureEntropy (η : Measure X) (ϕ 1) : EReal)) (flowInvariantProbabilities ϕ)) :
    UpperSemicontinuousOn (fun η : ProbabilityMeasure X ↦
      (measureEntropy (η : Measure X) (ϕ 1) : EReal) + (∫ x, F x ∂(η : Measure X)))
      (flowInvariantProbabilities ϕ) :=
  husc.add' ((continuous_coe_real_ereal.comp
    (ProbabilityMeasure.continuous_integral_of_compactSpace F)).upperSemicontinuous
      |>.upperSemicontinuousOn _) fun _ _ ↦
    EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))

/-- If the time-one entropy is upper semicontinuous on the flow-invariant probabilities, the
equilibrium states of a flow form a compact set. -/
theorem isCompact_setOf_isFlowEquilibriumState (F : C(X, ℝ))
    (husc : UpperSemicontinuousOn (fun η : ProbabilityMeasure X ↦
      (measureEntropy (η : Measure X) (ϕ 1) : EReal)) (flowInvariantProbabilities ϕ)) :
    IsCompact {η | IsFlowEquilibriumState ϕ F η} := by
  have heq : {η | IsFlowEquilibriumState ϕ F η} = flowInvariantProbabilities ϕ ∩
      (fun η : ProbabilityMeasure X ↦
        (measureEntropy (η : Measure X) (ϕ 1) : EReal) + (∫ x, F x ∂(η : Measure X))) ⁻¹'
        Ici (flowTopologicalPressure ϕ F) := by
    ext η
    simp only [mem_ofPred_eq, isFlowEquilibriumState_def, mem_inter_iff, mem_preimage, mem_Ici]
    refine and_congr_right fun hη ↦ ⟨fun h ↦ h.ge, fun h ↦ le_antisymm ?_ h⟩
    rw [flowTopologicalPressure_eq_iSup_measureEntropy_add_integral]
    exact le_iSup₂_of_le η hη le_rfl
  rw [heq]
  exact (upperSemicontinuousOn_measureEntropy_add_integral F husc).isCompact_inter_preimage_Ici
    (isCompact_flowInvariantProbabilities ϕ) _

/-- If the time-one entropy is upper semicontinuous on the flow-invariant probabilities, every
continuous potential has an equilibrium state. -/
theorem exists_isFlowEquilibriumState [Nonempty X] (F : C(X, ℝ))
    (husc : UpperSemicontinuousOn (fun η : ProbabilityMeasure X ↦
      (measureEntropy (η : Measure X) (ϕ 1) : EReal)) (flowInvariantProbabilities ϕ)) :
    ∃ η, IsFlowEquilibriumState ϕ F η := by
  obtain ⟨η, hη, hmax⟩ := (upperSemicontinuousOn_measureEntropy_add_integral F husc).exists_isMaxOn
    (flowInvariantProbabilities_nonempty ϕ) (isCompact_flowInvariantProbabilities ϕ)
  exact ⟨η, isFlowEquilibriumState_iff_isMaxOn.2 ⟨hη, hmax⟩⟩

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
