/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Convex.PartitionOfUnity

/-!
# Approximate extension of vector-valued continuous maps

Let `e : K → X` be a closed embedding of a compact space into a normal paracompact space, and let
`E` be a real normed space. The Tietze extension theorem extends continuous maps `K → E` along `e`
when `E` is finite-dimensional. For general `E`, a partition of unity still gives a continuous map
on `X` which is uniformly close to the given one on `K` and has no larger norm
(`ContinuousMap.exists_norm_sub_lt_of_isClosedEmbedding`).
-/

public section

open Set Topology

namespace ContinuousMap

variable {K X E : Type*} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace X] [NormalSpace X]
  [ParacompactSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Approximate Tietze extension** for maps into a normed space: a continuous map `h` on a
compact closed subspace is approximated uniformly by the restrictions of continuous maps of norm at
most `‖h‖` on the whole space. -/
theorem exists_norm_sub_lt_of_isClosedEmbedding {e : K → X} (he : IsClosedEmbedding e) (h : C(K, E))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : C(X, E), (∀ x, ‖F x‖ ≤ ‖h‖) ∧ ∀ k, ‖F (e k) - h k‖ < δ := by
  let t (x : X) : Set E := Metric.closedBall 0 ‖h‖ ∩ ⋂ (k : K) (_ : e k = x), Metric.ball (h k) δ
  have ht (x) : Convex ℝ (t x) :=
    (convex_closedBall _ _).inter <| convex_iInter₂ fun k _ ↦ convex_ball _ _
  have hloc (x) : ∃ c, ∀ᶠ y in 𝓝 x, c ∈ t y := by
    by_cases hx : x ∈ range e
    · obtain ⟨k, rfl⟩ := hx
      have := he.isClosedMap.eventually_nhds_fiber (p := fun k' ↦ dist (h k) (h k') < δ) (e k)
        fun k' hk' ↦ by
          obtain rfl := he.injective hk'
          exact (continuous_const.dist h.continuous).continuousAt.eventually_lt_const (by simpa)
      refine ⟨h k, this.mono fun y hy ↦ ⟨by simpa using h.norm_coe_le_norm k, ?_⟩⟩
      exact mem_iInter₂.2 fun k' hk' ↦ hy k' hk'
    · refine ⟨0, Filter.mem_of_superset (he.isClosed_range.isOpen_compl.mem_nhds hx)
        fun y hy ↦ ⟨by simp, ?_⟩⟩
      exact mem_iInter₂.2 fun k hk ↦ (hy ⟨k, hk⟩).elim
  obtain ⟨F, hF⟩ := exists_continuous_forall_mem_convex_of_local_const ht hloc
  exact ⟨F, fun x ↦ by simpa using (hF x).1,
    fun k ↦ mem_ball_iff_norm.1 (mem_iInter₂.1 (hF (e k)).2 k rfl)⟩

end ContinuousMap
