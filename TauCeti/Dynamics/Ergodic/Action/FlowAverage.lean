/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Homogeneous.Orbit
public import TauCeti.Dynamics.Ergodic.EmpiricalMeasure.Flow.Limit
import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported
import TauCeti.GroupTheory.Subgroup.OneParameterRange

/-!
# Invariance of weak limits of flow averages

Every weak limit of the empirical probabilities is invariant under the flow.
A homogeneous limit on a closed orbit gives equidistribution on that orbit.

## References

* Nimish A. Shah, *Unipotent Flows on Homogeneous Spaces*, PhD thesis (1994),
  Theorem 2.29 and its proof, pp. 29–30, on probability limits and invariance.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal BoundedContinuousFunction

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [HasOuterApproxClosed X] {l : Filter ℝ} [l.NeBot] {ν : ProbabilityMeasure X}
variable {G : Type*} [Group G] [TopologicalSpace G] [MulAction G X]
  [ContinuousSMul G X] {u : ℝ → G} {x : X}

/-- Every weak limit of averages over a one-parameter group preserves each
time translation of the flow. -/
theorem measurePreserving_smul_of_tendsto_flowEmpiricalProbability (hu : Continuous u)
    (hmul : ∀ s t, u (s + t) = u s * u t) (hl : l ≤ atTop)
    (h : Tendsto (flowEmpiricalProbability (fun t ↦ u t • x)
      (hu.smul continuous_const).measurable) l (𝓝 ν)) (s : ℝ) :
    MeasurePreserving (u s • ·) (ν : Measure X) (ν : Measure X) := by
  apply measurePreserving_of_tendsto_flowEmpiricalProbability (continuous_const_smul (u s))
    (s := s) _ hl h
  exact fun t ↦ smul_smul_of_oneParameter hmul s t x

/-- Weak convergence to an invariant probability on a closed orbit gives
equidistribution when the group of the orbit contains the flow. -/
theorem equidistributes_of_tendsto_flowEmpiricalProbability [HereditarilyLindelofSpace X]
    (hu : Continuous u) {L : Subgroup G}
    (hc : IsClosed (L : Set G)) (hconn : ConnectedSpace L) (hmem : ∀ t, u t ∈ L)
    (ho : IsClosed (MulAction.orbit L x)) (μ : Measure X) [IsProbabilityMeasure μ]
    [SMulInvariantMeasure L X μ] (hs : μ (MulAction.orbit L x)ᶜ = 0)
    (h : Tendsto (flowEmpiricalProbability (fun t ↦ u t • x)
      (hu.smul continuous_const).measurable) atTop (𝓝 ⟨μ, inferInstance⟩)) :
    Equidistributes u x := by
  refine Equidistributes.of_orbit hc hconn hmem ?_ μ hs (fun m ↦ measurePreserving_smul m μ) ?_
  · refine Subset.antisymm (closure_minimal ?_ ho) ?_
    · rintro _ ⟨t, rfl⟩
      exact ⟨⟨_, hmem t⟩, rfl⟩
    have horbit : ∀ᵐ y ∂μ, y ∈ MulAction.orbit L x := mem_ae_iff.mpr hs
    obtain ⟨y, hy, hys⟩ := (horbit.and Measure.support_mem_ae).exists
    rw [← MulAction.orbit_eq_iff.mpr hy]
    exact (Measure.orbit_subset_support hys).trans
      (support_subset_closure_range_of_tendsto_flowEmpiricalProbability le_rfl h)
  · intro f hf hk
    exact tendsto_intervalAverage_of_tendsto_flowEmpiricalProbability le_rfl h
      (ofCompactSupport f hf hk)

end TauCeti
