/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.WeaklyAlmostPeriodic.Basic
import Mathlib.Order.Filter.AtTopBot.Group
import TauCeti.Analysis.LocallyConvex.WeakSpace.Basic
import TauCeti.Topology.Algebra.Group.WeaklyAlmostPeriodic.ZeroAtInfty
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# Examples of weakly almost periodic functions

On a discrete group the indicator function of a finite set vanishes at infinity, so it is weakly
almost periodic. On the discrete group `ℤ` the indicator function of the nonnegative integers is
not weakly almost periodic: its translates by `n` converge pointwise to `1` as `n → ∞`, while all of
them vanish near `-∞`, and vanishing at `-∞` is preserved by weak limits.

## Main results

* `BoundedContinuousFunction.isWeaklyAlmostPeriodic_indicator_of_finite`,
  `BoundedContinuousFunction.isAddWeaklyAlmostPeriodic_indicator_of_finite`: indicator functions of
  finite subsets of a discrete group are weakly almost periodic.
* `BoundedContinuousFunction.not_isAddWeaklyAlmostPeriodic_indicator_Ici`: the indicator function of
  the nonnegative integers is not weakly almost periodic on `ℤ`.
-/

public section

open Filter Set Topology
open scoped BoundedContinuousFunction

namespace BoundedContinuousFunction

/-- The indicator function of a finite subset of a discrete group is weakly almost periodic. -/
@[to_additive isAddWeaklyAlmostPeriodic_indicator_of_finite
  /-- The indicator function of a finite subset of a discrete additive group is weakly almost
  periodic. -/]
theorem isWeaklyAlmostPeriodic_indicator_of_finite {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] {s : Set G} (hs : s.Finite) :
    (indicator s (isClopen_discrete s)).IsWeaklyAlmostPeriodic := by
  refine isWeaklyAlmostPeriodic_of_tendsto_cocompact (tendsto_const_nhds.congr' ?_)
  filter_upwards [hs.isCompact.compl_mem_cocompact] with x hx
  exact (indicator_of_notMem hx 1).symm

/-- The indicator function of `0` is weakly almost periodic on `ℤ`. -/
example : (indicator ({0} : Set ℤ) (isClopen_discrete _)).IsAddWeaklyAlmostPeriodic :=
  isAddWeaklyAlmostPeriodic_indicator_of_finite (finite_singleton 0)

/-- The bounded functions on `ℤ` that tend to `0` at `-∞` form a weakly closed set. -/
private theorem isClosed_toWeakSpace_image_setOf_tendsto_atBot :
    IsClosed (toWeakSpace ℝ (ℤ →ᵇ ℝ) '' {f | Tendsto f atBot (𝓝 0)}) := by
  refine Convex.isClosed_toWeakSpace_image ℝ (fun f hf g hg a b _ _ _ ↦ ?_) ?_
  · have h := (hf.const_mul a).add (hg.const_mul b)
    rw [mul_zero, mul_zero, add_zero] at h
    exact h.congr fun n ↦ by simp
  · refine isClosed_of_closure_subset fun f hf ↦ ?_
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.1 hf (ε / 2) (half_pos hε)
    filter_upwards [Metric.tendsto_nhds.1 hg (ε / 2) (half_pos hε)] with n hn
    linarith [dist_triangle (f n) (g n) 0, dist_coe_le_dist (f := f) (g := g) n]

/-- The indicator function of the nonnegative integers is not weakly almost periodic on `ℤ`. -/
theorem not_isAddWeaklyAlmostPeriodic_indicator_Ici :
    ¬(indicator (Ici (0 : ℤ)) (isClopen_discrete _)).IsAddWeaklyAlmostPeriodic := by
  intro h
  obtain ⟨g, σ, hσ, hlim⟩ :=
    isAddWeaklyAlmostPeriodic_iff_forall_exists_subseq.1 h fun n ↦ (n : ℤ)
  -- The weak limit `g` of the translates vanishes at `-∞`, because every translate does.
  have hg : Tendsto g atBot (𝓝 0) := by
    obtain ⟨g', hg', hgg'⟩ := isClosed_toWeakSpace_image_setOf_tendsto_atBot.mem_of_tendsto hlim
      (.of_forall fun n ↦ mem_image_of_mem _ <| tendsto_const_nhds.congr' <| by
        filter_upwards [eventually_lt_atBot (-(σ n : ℤ))] with y hy
        have : ¬(0 ≤ (σ n : ℤ) + y) := by omega
        simp [this])
    rwa [← (toWeakSpace ℝ (ℤ →ᵇ ℝ)).injective hgg']
  -- On the other hand `g` is the pointwise limit of the translates, which is `1`.
  have hg1 (y : ℤ) : g y = 1 := by
    refine tendsto_nhds_unique
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hlim (evalCLM ℝ y)) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hσ.tendsto_atTop.eventually_ge_atTop y.natAbs] with n hn
    have : 0 ≤ (σ n : ℤ) + y := by omega
    simp [this]
  exact zero_ne_one (tendsto_nhds_unique hg (tendsto_const_nhds.congr fun y ↦ (hg1 y).symm))

end BoundedContinuousFunction
