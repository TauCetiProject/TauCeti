/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Entropy.Pressure.Flow.Equilibrium
import TauCeti.Dynamics.Entropy.Pressure.Perturbation

/-!
# Equilibrium states of cohomologous potentials of a flow

A continuous function `G` is a coboundary for a real flow `ϕ` if a continuous `u` has
`u (ϕ t x) - u x = ∫ s in 0..t, G (ϕ s x)` for all `t` and `x`. Adding a coboundary to a potential
changes neither its pressure (`Flow.flowTopologicalPressure_add_coboundary`) nor its equilibrium
states, and adding a constant does not change the equilibrium states
(`Flow.isFlowEquilibriumState_add_coboundary_add_const_iff`). The entropy may be infinite.
-/

public section

open Dynamics MeasureTheory Set TauCeti

namespace Flow

section Uniform

variable {X : Type*} [UniformSpace X] [CompactSpace X] {ϕ : Flow ℝ X}

omit [CompactSpace X] in
/-- The time-one potential of the sum of `F` and a flow coboundary is the sum of the time-one
potential of `F` and a coboundary of the time-one map. -/
private theorem flowTimeOnePotential_add_coboundary (F : C(X, ℝ)) {u G : C(X, ℝ)}
    (h : ∀ (t : ℝ) (x : X), u (ϕ t x) - u x = ∫ s in (0 : ℝ)..t, G (ϕ s x)) :
    flowTimeOnePotential ϕ (F + G) = flowTimeOnePotential ϕ F + (u ∘ ϕ 1 - u) := by
  ext x
  simp only [flowTimeOnePotential_def, Pi.add_apply, Pi.sub_apply, Function.comp_apply, h 1 x]
  exact intervalIntegral.integral_add (intervalIntegrable_comp_flow ϕ F x 0 1)
    (intervalIntegrable_comp_flow ϕ G x 0 1)

/-- Adding a flow coboundary to a potential does not change its pressure. -/
theorem flowTopologicalPressure_add_coboundary (F : C(X, ℝ)) {u G : C(X, ℝ)}
    (h : ∀ (t : ℝ) (x : X), u (ϕ t x) - u x = ∫ s in (0 : ℝ)..t, G (ϕ s x)) :
    flowTopologicalPressure ϕ (F + G) = flowTopologicalPressure ϕ F := by
  rw [flowTopologicalPressure_def, flowTimeOnePotential_add_coboundary F h,
    topologicalPressure_add_coboundary_continuousMap, flowTopologicalPressure_def]

end Uniform

variable {X : Type*} [UniformSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {ϕ : Flow ℝ X} {ν : ProbabilityMeasure X}

/-- **Cohomologous potentials have the same equilibrium states.** Adding to a potential a flow
coboundary `G`, for which `u (ϕ t x) - u x = ∫ s in 0..t, G (ϕ s x)`, does not change its
equilibrium states. -/
theorem isFlowEquilibriumState_add_coboundary_iff (F : C(X, ℝ)) {u G : C(X, ℝ)}
    (h : ∀ (t : ℝ) (x : X), u (ϕ t x) - u x = ∫ s in (0 : ℝ)..t, G (ϕ s x)) :
    IsFlowEquilibriumState ϕ (F + G) ν ↔ IsFlowEquilibriumState ϕ F ν := by
  rw [isFlowEquilibriumState_iff_timeOne, isFlowEquilibriumState_iff_timeOne,
    flowTimeOnePotential_add_coboundary F h]
  exact and_congr_right fun _ ↦ isEquilibriumState_add_coboundary_iff
    ((continuous_flowTimeOnePotential ϕ F).integrable_of_hasCompactSupport (.of_compactSpace _)) u

/-- Adding a flow coboundary and a constant to a potential does not change its equilibrium
states. -/
theorem isFlowEquilibriumState_add_coboundary_add_const_iff (F : C(X, ℝ)) {u G : C(X, ℝ)}
    (h : ∀ (t : ℝ) (x : X), u (ϕ t x) - u x = ∫ s in (0 : ℝ)..t, G (ϕ s x)) (c : ℝ) :
    IsFlowEquilibriumState ϕ (F + G + ContinuousMap.const X c) ν ↔
      IsFlowEquilibriumState ϕ F ν := by
  have hc : flowTimeOnePotential ϕ (F + G + ContinuousMap.const X c) =
      fun x ↦ flowTimeOnePotential ϕ (F + G) x + c := by
    ext x
    simp only [flowTimeOnePotential_def]
    refine (intervalIntegral.integral_add (intervalIntegrable_comp_flow ϕ (F + G) x 0 1)
      (intervalIntegrable_comp_flow ϕ (ContinuousMap.const X c) x 0 1)).trans ?_
    simp
  rw [← isFlowEquilibriumState_add_coboundary_iff F h, isFlowEquilibriumState_iff_timeOne,
    isFlowEquilibriumState_iff_timeOne, hc]
  exact and_congr_right fun _ ↦ isEquilibriumState_add_const_iff
    ((continuous_flowTimeOnePotential ϕ (F + G)).integrable_of_hasCompactSupport
      (.of_compactSpace _)) c

end Flow
