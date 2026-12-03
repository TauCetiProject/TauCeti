/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.Separation.Hausdorff
public import TauCeti.Topology.MapClusterPt

/-!
# Limit sets of convergent trajectories

Using Mathlib's `MapClusterPt` and `Flow` APIs, we show that a map converging along a nontrivial
filter into a Hausdorff space has a singleton set of cluster points
(`TauCeti.setOf_mapClusterPt_eq_singleton_of_tendsto`). For a flow, the limit is fixed by any
time map whose left translation preserves convergence along the time filter
(`Flow.isFixedPt_of_tendsto_of_tendsto_add`).
-/

public section

open Filter Set Topology

namespace TauCeti

namespace Flow

/-- If the trajectory of `x` converges to `p` along the nontrivial filter `f` in a Hausdorff
space, then `p` is fixed by the time map at `t` whenever left translation by `t` tends to
`f` along `f`. -/
theorem _root_.Flow.isFixedPt_of_tendsto_of_tendsto_add {τ X : Type*}
    [TopologicalSpace τ] [AddZero τ] [TopologicalSpace X] [T2Space X]
    (φ : _root_.Flow τ X) {f : Filter τ} [NeBot f] {x p : X}
    (h : Tendsto (fun s ↦ φ s x) f (𝓝 p)) {t : τ} (ht : Tendsto (t + ·) f f) :
    Function.IsFixedPt (φ t) p := by
  have hc : ContinuousAt (φ t) p := (φ.continuous_toFun t).continuousAt
  have hshift : MapClusterPt (φ t p) f (fun s ↦ φ (t + s) x) := by
    simp only [φ.map_add]
    exact h.mapClusterPt.continuousAt_comp hc
  have hmem : φ t p ∈ {q | MapClusterPt q f (fun s ↦ φ s x)} := hshift.of_comp ht
  rw [setOf_mapClusterPt_eq_singleton_of_tendsto h] at hmem
  exact mem_singleton_iff.mp hmem

end Flow

end TauCeti
