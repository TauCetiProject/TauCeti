/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Entropy.Pressure.Flow.Equilibrium.Basic
public import TauCeti.Dynamics.Expansive.Flow.Basic
import TauCeti.Dynamics.Entropy.Pressure.Flow.Equilibrium.Expansive

/-!
# Examples for the entropy of expansive flows

* The identity flow of a finite metric space is expansive
  (`TauCeti.Examples.ExpansiveFlow.isExpansiveFlow_id_of_finite`), and every probability measure is
  an equilibrium state of the potential `0`
  (`TauCeti.Examples.ExpansiveFlow.isFlowEquilibriumState_id_of_finite`). So an expansive flow can
  have several equilibrium states.
* A flow on a circle of positive length translating at unit speed is expansive, so every continuous
  potential has an equilibrium state
  (`TauCeti.Examples.ExpansiveFlow.exists_isFlowEquilibriumState_addCircle`).
-/

public section

open Flow MeasureTheory Set

namespace TauCeti.Examples.ExpansiveFlow

section Finite

variable {X : Type*} [MetricSpace X] [Finite X]

/-- The identity flow of a finite metric space is expansive: distinct points are at least a fixed
distance apart. -/
theorem isExpansiveFlow_id_of_finite : IsExpansiveFlow (Flow.id ℝ X) := by
  refine isExpansiveFlow_iff.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, h⟩ := Metric.uniformity_basis_dist.mem_iff.1
    (show SetRel.id ∈ uniformity X by simp [DiscreteUniformity.eq_principal_setRelId])
  refine ⟨δ, hδ, fun x y s _ _ hxy ↦ ⟨0, by simpa using hε, ?_⟩⟩
  have hxy₀ : (x, y) ∈ {p : X × X | dist p.1 p.2 < δ} := by simpa using hxy 0
  simpa using (SetRel.mem_id.1 (h hxy₀)).symm

variable [MeasurableSpace X] [BorelSpace X]

/-- Every probability measure on a finite metric space is an equilibrium state of the potential `0`
for the identity flow. -/
theorem isFlowEquilibriumState_id_of_finite (μ : ProbabilityMeasure X) :
    IsFlowEquilibriumState (Flow.id ℝ X) 0 μ := by
  have hinv (ν : ProbabilityMeasure X) : ν ∈ flowInvariantProbabilities (Flow.id ℝ X) :=
    mem_flowInvariantProbabilities.2 fun t ↦ by
      rw [Flow.id_apply]
      exact .id _
  have := nonempty_of_isProbabilityMeasure (μ : Measure X)
  obtain ⟨η, hη⟩ := (isExpansiveFlow_id_of_finite (X := X)).exists_isFlowEquilibriumState 0
  refine .of_mem_flowInvariantProbabilities (hinv μ) (.trans ?_ hη.pressure_eq.symm)
  simp

end Finite

/-- Every continuous potential on a circle of positive length has an equilibrium state for a flow
translating at unit speed. -/
theorem exists_isFlowEquilibriumState_addCircle {p : ℝ} [Fact (0 < p)] {f : Flow ℝ (AddCircle p)}
    (hf : ∀ t x, f t x = x + t) (F : C(AddCircle p, ℝ)) : ∃ η, IsFlowEquilibriumState f F η :=
  (AddCircle.isExpansiveFlow hf).exists_isFlowEquilibriumState F

end TauCeti.Examples.ExpansiveFlow
