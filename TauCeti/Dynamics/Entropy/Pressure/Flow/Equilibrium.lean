/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Basic
public import TauCeti.Dynamics.Entropy.Pressure.Flow
public import TauCeti.Dynamics.Flow.InvariantProbabilities.Basic
import TauCeti.Dynamics.Entropy.Pressure.Flow.Variational
import TauCeti.Dynamics.Ergodic.MeasureEntropy.FlowAverage
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Pressure.Variational

/-!
# Equilibrium states of continuous real flows

An equilibrium state maximizes time-one entropy plus the mean potential among flow-invariant
probabilities. It is also an equilibrium state of the time-one map with the averaged potential.
-/

public section

open Dynamics Flow MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- A flow-invariant probability whose time-one entropy plus mean potential equals the flow's
topological pressure. -/
def IsFlowEquilibriumState {X : Type*} [UniformSpace X] [MeasurableSpace X]
    (ϕ : Flow ℝ X) (F : C(X, ℝ)) (ν : ProbabilityMeasure X) : Prop :=
  ν ∈ flowInvariantProbabilities ϕ ∧
    (measureEntropy (ν : Measure X) (ϕ 1) : EReal) + (∫ x, F x ∂(ν : Measure X)) =
      flowTopologicalPressure ϕ F

/-- The flow equilibrium criterion in terms of invariant probability, entropy and pressure. -/
theorem isFlowEquilibriumState_def {X : Type*} [UniformSpace X] [MeasurableSpace X]
    (ϕ : Flow ℝ X) (F : C(X, ℝ)) (ν : ProbabilityMeasure X) :
    IsFlowEquilibriumState ϕ F ν ↔ ν ∈ flowInvariantProbabilities ϕ ∧
      (measureEntropy (ν : Measure X) (ϕ 1) : EReal) + (∫ x, F x ∂(ν : Measure X)) =
        flowTopologicalPressure ϕ F :=
  Iff.rfl

section Uniform

variable {X : Type*} [UniformSpace X] [MeasurableSpace X]
    {ϕ : Flow ℝ X} {ν : ProbabilityMeasure X}

/-- At zero potential, a flow equilibrium state is a flow-invariant probability whose time-one
entropy equals the flow's topological entropy. -/
theorem isFlowEquilibriumState_zero_iff :
    IsFlowEquilibriumState ϕ 0 ν ↔
      ν ∈ flowInvariantProbabilities ϕ ∧ IsMeasureOfMaximalEntropy (ϕ 1) ν := by
  rw [isFlowEquilibriumState_def, isMeasureOfMaximalEntropy_def]
  apply and_congr_right
  intro hν
  simp only [ContinuousMap.zero_apply, integral_zero, EReal.coe_zero, add_zero,
    flowTopologicalPressure_zero, flowInvariantProbabilities_subset_invariantProbabilities ϕ 1 hν,
    true_and]

end Uniform

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {ϕ : Flow ℝ X} {F : C(X, ℝ)} {ν : ProbabilityMeasure X}

/-- The flow equilibrium states are exactly the invariant probabilities attaining the
variational supremum. -/
theorem isFlowEquilibriumState_iff_isMaxOn :
    IsFlowEquilibriumState ϕ F ν ↔ ν ∈ flowInvariantProbabilities ϕ ∧
      IsMaxOn (fun η : ProbabilityMeasure X ↦
        (measureEntropy (η : Measure X) (ϕ 1) : EReal) + (∫ x, F x ∂(η : Measure X)))
        (flowInvariantProbabilities ϕ) ν := by
  rw [isFlowEquilibriumState_def, flowTopologicalPressure_eq_iSup_measureEntropy_add_integral,
    isMaxOn_iff]
  apply and_congr_right
  intro hν
  constructor
  · intro h η hη
    exact (le_iSup₂_of_le η hη le_rfl).trans_eq h.symm
  · intro h
    exact le_antisymm (le_iSup₂_of_le ν hν le_rfl) (iSup₂_le h)

/-- For a flow-invariant input the equilibrium criterion agrees with the time-one map's
equilibrium criterion for the time-one potential. -/
theorem isFlowEquilibriumState_iff_timeOne :
    IsFlowEquilibriumState ϕ F ν ↔
      ν ∈ flowInvariantProbabilities ϕ ∧ IsEquilibriumState (ϕ 1) (flowTimeOnePotential ϕ F) ν := by
  rw [isFlowEquilibriumState_def, isEquilibriumState_def, flowTopologicalPressure_def]
  apply and_congr_right
  intro hν
  have h_one := flowInvariantProbabilities_subset_invariantProbabilities ϕ 1 hν
  have h_int := Flow.integral_flowAverage_eq_integral_intervalIntegral ϕ F ν
  rw [flowAverage_eq_self_of_mem ϕ hν] at h_int
  simp only [h_one, true_and, funext (flowTimeOnePotential_def ϕ F), h_int]

/-- For finite time-one topological entropy, the variational flow pressure is the real supremum of
the free energies of its flow-invariant probabilities. -/
theorem flowTopologicalPressure_toReal_eq_sSup [Nonempty X] (ϕ : Flow ℝ X) (F : C(X, ℝ))
    (hfinite : coverEntropy (ϕ 1) univ < ⊤) :
    (flowTopologicalPressure ϕ F).toReal =
      sSup ((fun η : ProbabilityMeasure X ↦
        (measureEntropy (η : Measure X) (ϕ 1)).toReal + (∫ x, F x ∂(η : Measure X))) ''
          flowInvariantProbabilities ϕ) := by
  let G : C(X, ℝ) := ⟨flowTimeOnePotential ϕ F, continuous_flowTimeOnePotential ϕ F⟩
  have hG : ⇑G = flowTimeOnePotential ϕ F := rfl
  have hreal := topologicalPressure_toReal_eq_sSup (ϕ.continuous_toFun 1) G hfinite
  rw [hG] at hreal
  rw [flowTopologicalPressure_def, hreal]
  congr 1
  have hF := funext (flowTimeOnePotential_def ϕ F)
  apply subset_antisymm
  · rintro y ⟨η, hη, rfl⟩
    refine ⟨flowAverage ϕ η, flowAverage_mem_flowInvariantProbabilities ϕ hη, ?_⟩
    dsimp only
    rw [measureEntropy_flowAverage ϕ η hη, hF,
      Flow.integral_flowAverage_eq_integral_intervalIntegral]
  · rintro y ⟨η, hη, rfl⟩
    refine ⟨η, flowInvariantProbabilities_subset_invariantProbabilities ϕ 1 hη, ?_⟩
    dsimp only
    rw [hF, ← Flow.integral_flowAverage_eq_integral_intervalIntegral,
      flowAverage_eq_self_of_mem _ hη]

/-- With finite time-one topological entropy, the flow equilibrium criterion uses real values. -/
theorem isFlowEquilibriumState_iff_toReal (hfinite : coverEntropy (ϕ 1) univ < ⊤) :
    IsFlowEquilibriumState ϕ F ν ↔ ν ∈ flowInvariantProbabilities ϕ ∧
      (measureEntropy (ν : Measure X) (ϕ 1)).toReal + (∫ x, F x ∂(ν : Measure X)) =
        (flowTopologicalPressure ϕ F).toReal := by
  let G : C(X, ℝ) := ⟨flowTimeOnePotential ϕ F, continuous_flowTimeOnePotential ϕ F⟩
  rw [isFlowEquilibriumState_iff_timeOne, flowTopologicalPressure_def]
  apply and_congr_right
  intro hν
  have hG : ⇑G = flowTimeOnePotential ϕ F := rfl
  have hreal := isEquilibriumState_iff_toReal (ν := ν) G hfinite
  rw [hG] at hreal
  rw [hreal]
  have hint := Flow.integral_flowAverage_eq_integral_intervalIntegral ϕ F ν
  rw [flowAverage_eq_self_of_mem ϕ hν] at hint
  simp only [flowInvariantProbabilities_subset_invariantProbabilities ϕ 1 hν, true_and,
    funext (flowTimeOnePotential_def ϕ F), hint]

/-- At infinite time-one topological entropy, equilibrium states for any continuous potential
are the flow-invariant probabilities of infinite entropy. -/
theorem isFlowEquilibriumState_iff_measureEntropy_eq_top
    (hinf : coverEntropy (ϕ 1) univ = ⊤) :
    IsFlowEquilibriumState ϕ F ν ↔
      ν ∈ flowInvariantProbabilities ϕ ∧ measureEntropy (ν : Measure X) (ϕ 1) = ∞ := by
  let G : C(X, ℝ) := ⟨flowTimeOnePotential ϕ F, continuous_flowTimeOnePotential ϕ F⟩
  rw [isFlowEquilibriumState_iff_timeOne]
  apply and_congr_right
  intro hν
  have hG : ⇑G = flowTimeOnePotential ϕ F := rfl
  simpa only [hG, flowInvariantProbabilities_subset_invariantProbabilities ϕ 1 hν, true_and] using
    (isEquilibriumState_iff_measureEntropy_eq_top (ν := ν) G hinf)

end TauCeti
