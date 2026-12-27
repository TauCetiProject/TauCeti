/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giada Franz, The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.ContMDiff.OnSubset
public import TauCeti.Topology.EMetricSpace.Lipschitz.Compact
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge

/-!
# Lipschitz maps on smooth subsets

A map from a subset of a real normed space to a continuously Riemannian manifold
is locally Lipschitz if it has continuously differentiable local extensions.
On a compact preconnected set, it is Lipschitz for the target's induced extended
distance. This applies in particular to smooth singular simplices.

A map between Riemannian manifolds that is `C¹` on an open set is locally Lipschitz there
(`ContMDiffOn.locallyLipschitzOn_of_isOpen`).
-/

public section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

/-- A map between Riemannian manifolds that is `C¹` on an open set is locally Lipschitz there, for
the Riemannian distances. -/
theorem ContMDiffOn.locallyLipschitzOn_of_isOpen {E F H G M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    [PseudoEMetricSpace N] [ChartedSpace G N] [IsManifold J 1 N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)] [IsRiemannianManifold J N]
    [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]
    {f : M → N} {O : Set M} (hf : ContMDiffOn I J 1 f O) (hO : IsOpen O) :
    LocallyLipschitzOn O f := fun x hx ↦ by
  obtain ⟨K, t, ht, hK⟩ := (hf.contMDiffAt (hO.mem_nhds hx)).exists_lipschitzOnWith
  exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩

namespace TauCeti.ContMDiffOnSubset

variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [PseudoEMetricSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {s : Set F} {f : s → M}

/-- A first-order smooth map on a subset is locally Lipschitz for the induced
Riemannian distance. -/
theorem locallyLipschitz (hf : ContMDiffOnSubset I 1 f) : LocallyLipschitz f := by
  intro x
  obtain ⟨U, hU, g, hg, hgf⟩ := (contMDiffOnSubset_def.mp hf) x
  obtain ⟨r, hr, C, hC⟩ :=
    IsRiemannianManifold.exists_lipschitzOnWith_of_contMDiffAt (hg.contMDiffAt hU)
  refine ⟨C, Subtype.val ⁻¹' (U ∩ Metric.ball (x : F) r), ?_, ?_⟩
  · exact continuous_subtypeVal.continuousAt.preimage_mem_nhds
      (inter_mem hU (Metric.ball_mem_nhds _ hr))
  · intro y hy z hz
    rw [← hgf y hy.1, ← hgf z hz.1]
    exact hC hy.2 hz.2

/-- A first-order smooth map on a compact preconnected subset has a global
Lipschitz bound for the induced extended Riemannian distance. -/
theorem exists_lipschitzWith_of_isCompact_isPreconnected (hf : ContMDiffOnSubset I 1 f)
    (hs : IsCompact s) (hc : IsPreconnected s) : ∃ C, LipschitzWith C f := by
  have : CompactSpace s := isCompact_iff_compactSpace.1 hs
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.1 hc
  have hl : LocallyLipschitzOn (univ : Set s) f := hf.locallyLipschitz.locallyLipschitzOn
  obtain ⟨C, hC⟩ := hl.exists_lipschitzOnWith_of_compact_isPreconnected
    isCompact_univ isPreconnected_univ
  exact ⟨C, lipschitzOnWith_univ.1 hC⟩

end TauCeti.ContMDiffOnSubset
