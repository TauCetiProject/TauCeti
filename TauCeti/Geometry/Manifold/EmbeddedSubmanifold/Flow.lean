/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Diffeomorph
public import TauCeti.Dynamics.Flow.Stable
public import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.Basic

/-!
# Embedded submanifolds along a flow

If an invariant set is an embedded submanifold near a limit of an orbit, a time
diffeomorphism pulls a slice chart back to a neighbourhood of the starting point.
-/

public section

open Filter Set Topology
open scoped ContDiff Manifold

namespace TauCeti

/-- If a flow-invariant set `W` is a `C^r` embedded submanifold near a limit `x` of the orbit
of `y`, then it is one near `y`. Only the individual time maps need to be `C^r`. No joint
differentiability of the flow is assumed. -/
theorem IsEmbeddedSubmanifoldAt.of_tendsto_flow
    {𝕜 E H M τ : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace τ] [AddGroup τ] {φ : Flow τ M} {r : ℕ∞ω} {k : ℕ}
    {W : Set M} {x y : M} {l : Filter τ} [l.NeBot] (h : IsEmbeddedSubmanifoldAt I r k W x)
    (hφ : ∀ t, ContMDiff I I r (φ t)) (hW : IsInvariant φ W)
    (hy : Tendsto (fun t ↦ φ t y) l (𝓝 x)) :
    IsEmbeddedSubmanifoldAt I r k W y := by
  obtain ⟨t, ht⟩ := (hy.eventually
    ((isOpen_setOf_isEmbeddedSubmanifoldAt _ _ _ _).mem_nhds h)).exists
  have hpre : (φ.toDiffeomorph hφ t) ⁻¹' W = W := by
    rw [Flow.coe_toDiffeomorph]
    exact Set.ext fun _ ↦ hW.flow_apply_mem_iff t
  rw [← hpre, Diffeomorph.isEmbeddedSubmanifoldAt_preimage_iff, Flow.coe_toDiffeomorph]
  exact ht

end TauCeti
