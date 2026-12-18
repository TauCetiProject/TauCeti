/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.HomogeneousOrbit
public import TauCeti.Dynamics.Ergodic.TimeAverage.Limit
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported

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
theorem measurePreserving_of_tendsto_timeAverageProbability (hu : Continuous u)
    (hmul : ∀ s t, u (s + t) = u s * u t) (hl : l ≤ atTop)
    (h : Tendsto (timeAverageProbability (q := fun t ↦ u t • x)
      (hu.smul continuous_const).measurable) l (𝓝 ν)) (s : ℝ) :
    MeasurePreserving (u s • ·) (ν : Measure X) (ν : Measure X) := by
  have hm : Measurable (u s • · : X → X) := measurable_const_smul _
  refine ⟨hm, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_⟩
  rw [integral_map hm.aemeasurable f.continuous.aestronglyMeasurable]
  let F := f.compContinuous (⟨(u s • ·), continuous_const_smul _⟩ : C(X, X))
  have h₁ := tendsto_intervalAverage_of_tendsto_timeAverageProbability hl h F
  have h₂ := tendsto_intervalAverage_of_tendsto_timeAverageProbability hl h f
  have hlim : Tendsto (fun T ↦ 2 * (‖f‖ * |s|) / T) l (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_id).mono_left hl
  refine dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)
  apply le_of_tendsto_of_tendsto (h₁.dist h₂) hlim
  filter_upwards [(eventually_gt_atTop (0 : ℝ)).filter_mono hl] with T ht
  have he (t : ℝ) : F (u t • x) = f (u (t + s) • x) := by
    simp only [F, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
      add_comm t s, hmul, mul_smul]
  simp_rw [he]
  exact dist_intervalAverage_add_le (q := fun t ↦ f (u t • x))
    (fun a b ↦ (f.continuous.comp (hu.smul continuous_const)).intervalIntegrable a b)
    (fun _ ↦ f.norm_coe_le_norm _) ht s

/-- Weak convergence to an invariant probability on a closed orbit gives
equidistribution when the group of the orbit contains the flow. -/
theorem equidistributes_of_tendsto_timeAverageProbability [HereditarilyLindelofSpace X]
    (hu : Continuous u) {L : Subgroup G}
    (hc : IsClosed (L : Set G)) (hconn : ConnectedSpace L) (hmem : ∀ t, u t ∈ L)
    (ho : IsClosed (MulAction.orbit L x)) (μ : Measure X) [IsProbabilityMeasure μ]
    [SMulInvariantMeasure L X μ] (hs : μ (MulAction.orbit L x)ᶜ = 0)
    (h : Tendsto (timeAverageProbability (q := fun t ↦ u t • x)
      (hu.smul continuous_const).measurable) atTop (𝓝 ⟨μ, inferInstance⟩)) :
    Equidistributes u x := by
  refine Equidistributes.of_orbit hc hconn hmem ?_ μ hs (fun m ↦ measurePreserving_smul m μ) ?_
  · refine Subset.antisymm (closure_minimal ?_ ho) ?_
    · rintro _ ⟨t, rfl⟩
      exact ⟨⟨_, hmem t⟩, rfl⟩
    have horbit : ∀ᵐ y ∂μ, y ∈ MulAction.orbit L x := hs
    obtain ⟨y, hy, hys⟩ := (horbit.and Measure.support_mem_ae).exists
    rw [← MulAction.orbit_eq_iff.mpr hy]
    exact (Measure.orbit_subset_support hys).trans
      (support_subset_closure_range_of_tendsto_timeAverageProbability le_rfl h)
  · intro f hf hk
    exact tendsto_intervalAverage_of_tendsto_timeAverageProbability le_rfl h
      (ofCompactSupport f hf hk)

end TauCeti
