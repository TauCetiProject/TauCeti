/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Algebra.Order.Field

/-!
# Infinite convex combinations

`Convex.mem_of_hasSum` extends the finite center of mass property to convergent sums
by taking limits of normalized finite combinations, along any nontrivial summation filter.
-/

public section

open Filter Set Topology

/-- A closed convex set contains every convergent infinite convex combination of its points: if
the nonnegative weights `w i` sum to `1` and `∑ i, w i • p i` converges to `x`, with every `p i`
in `s`, then `x ∈ s`. Both sums are taken along the same summation filter `L`. -/
theorem Convex.mem_of_hasSum {𝕜 E ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [TopologicalSpace 𝕜] [OrderTopology 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [ContinuousSMul 𝕜 E] {L : SummationFilter ι} [L.NeBot] {s : Set E} (hs : Convex 𝕜 s)
    (hsc : IsClosed s) {w : ι → 𝕜} {p : ι → E} {x : E} (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : HasSum w 1 L)
    (hp : ∀ i, p i ∈ s) (hx : HasSum (fun i => w i • p i) x L) : x ∈ s := by
  have hlim : Tendsto (fun t : Finset ι => t.centerMass w p) L.filter (𝓝 x) := by
    simpa [Finset.centerMass] using (hw₁.inv₀ one_ne_zero).smul hx
  refine hsc.mem_of_tendsto hlim ?_
  filter_upwards [hw₁.eventually (lt_mem_nhds zero_lt_one)] with t ht
  exact hs.centerMass_mem (fun i _ => hw₀ i) ht fun i _ => hp i
