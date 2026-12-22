/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.PointTwist.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.SmoothExtension

/-!
# Realizing the leading coefficient of a positive point twist

In the preferred pole chart of the twist a compactly supported smooth section can realize
any constant leading coefficient. Canonical division gives the simple-pole reading on a
punctured neighbourhood in the original bundle.

This section is the smooth cutoff lift of a prescribed leading coefficient at `x`. It supplies
the global lift used by the connecting map of the point-twist exact sequence
`0 → E → E(x) → E_x → 0`.
-/

public noncomputable section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
  [IsManifold 𝓘(ℂ) ∞ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  {E : X → Type*} [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
  [∀ z, TopologicalSpace (E z)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℂ F E] [ContMDiffVectorBundle ∞ F E 𝓘(ℂ)]

/-- In the actual positive point twist, every leading coefficient has a real-smooth representative
supported in any prescribed open neighbourhood of the twisting point. Its preferred pole-chart
reading is the constant preferred reading of that coefficient near the point. After division by
the canonical section, the reading is that same vector divided by the centred coordinate on a
punctured neighbourhood. -/
theorem exists_contMDiffSection_pointTwistPoleMul_self_eq {x : X} {U : Set X}
    (hU : IsOpen U) (hx : x ∈ U) (c : E x) :
    ∃ s : Cₛ^∞⟮𝓘(ℝ, ℂ); F, (pointTwistCore F E x).Fiber⟯,
      IsCompact s.tsupport ∧ s.tsupport ⊆ U ∧ pointTwistPoleMul F E x x (s x) = c ∧
      (∀ᶠ z in 𝓝 x,
        (trivializationAt F (pointTwistCore F E x).Fiber x ⟨z, s z⟩).2 =
          (trivializationAt F E x ⟨x, c⟩).2) ∧
      (∀ᶠ z in 𝓝[≠] x, (trivializationAt F E x ⟨z, pointTwistDiv F E x z (s z)⟩).2 =
        (pointTwistCoord x z)⁻¹ • (trivializationAt F E x ⟨x, c⟩).2) := by
  let t := trivializationAt F (pointTwistCore F E x).Fiber x
  let v := (trivializationAt F E x ⟨x, c⟩).2
  have xt : x ∈ t.baseSet := mem_baseSet_trivializationAt _ _ _
  obtain ⟨s, hc, hsub, he⟩ := t.exists_contMDiffSection_snd_eventuallyEq_complex
    isCompact_singleton (hU.inter t.open_baseSet) (singleton_subset_iff.2 ⟨hx, xt⟩)
    inter_subset_right (contMDiffOn_const (c := v))
  rw [nhdsSet_singleton] at he
  have ht : t = (pointTwistCore F E x).localTriv (x, true) :=
    signedPointTwistCore_trivializationAt_self F E x true
  have hbase : ∀ z ∈ t.baseSet, z ∈ (pointTwistCore F E x).baseSet (x, true) := by
    intro z hz
    rw [ht, signedPointTwistCore_localTriv_baseSet] at hz
    rwa [signedPointTwistCore_baseSet]
  have hread : ∀ᶠ z in 𝓝 x,
      (trivializationAt F E x ⟨z, pointTwistPoleMul F E x z (s z)⟩).2 = v := by
    filter_upwards [he, t.open_baseSet.mem_nhds xt] with z hz hzt
    rw [ht] at hz
    exact (trivializationAt_pointTwistPoleMul (hbase z hzt) (s z)).trans hz
  refine ⟨s, hc, hsub.trans inter_subset_left, ?_, he, ?_⟩
  · have hxE := mem_baseSet_trivializationAt F E x
    apply ((trivializationAt F E x).linearEquivAt ℂ x hxE).injective
    simpa only [Trivialization.linearEquivAt_apply] using hread.self_of_nhds
  · have hnear : ∀ᶠ z in 𝓝 x, z ∈ t.baseSet := t.open_baseSet.mem_nhds xt
    filter_upwards [hread.filter_mono nhdsWithin_le_nhds, hnear.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z hz hzt hn
    have hne := mem_compl_singleton_iff.1 hn
    have hzt' := mem_signedPointTwistCore_baseSet.1 (hbase z hzt)
    have hmul := (trivializationAt_pointTwistPoleMul_of_ne (y := x) hne hzt'.1 (s z)).symm.trans hz
    have hchart : z ∈ (chartAt ℂ x).source := by
      simpa only [pointTwistBaseSet_true] using hzt'.2
    exact (inv_smul_smul₀ (pointTwistCoord_ne_zero hchart hne) _).symm.trans
      (congrArg (fun q : F ↦ (pointTwistCoord x z)⁻¹ • q) hmul)

end TauCeti
