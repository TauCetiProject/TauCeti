/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.Basic
import TauCeti.Analysis.Calculus.ProjectionGraph
import TauCeti.Geometry.Manifold.ContMDiff.Atlas

/-!
# Graphs in manifold charts

A graph over the range of a projection in a chart can be straightened by
`ContinuousLinearMap.exists_projectionGraphChart_ball`. Composing with the centred chart
gives a slice chart on the manifold, for instance for a local invariant manifold.
-/

public section

open Function Metric Set
open scoped ContDiff Manifold

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace TauCeti

variable [I.Boundaryless] {n : ℕ∞ω} [IsManifold I n M] {x : M}

/-- Let `g` define a `C^n` graph over a ball in the finite-dimensional range of a projection,
with values in its kernel and derivative zero at the origin. If translation by the chart
centre puts the graph in the chart target, its inverse image in the manifold is embedded
at `x` with dimension the rank of the projection. -/
theorem isEmbeddedSubmanifoldAt_image_extChartAt_symm_graph
    {Q : E →L[𝕜] E} [FiniteDimensional 𝕜 Q.range] (hQ : IsIdempotentElem Q)
    {ρ : ℝ} (hρ : 0 < ρ) {g : E → E} (hgd : HasFDerivAt g (0 : E →L[𝕜] E) 0)
    (hgn : ∀ z ∈ range Q ∩ ball 0 ρ, ContDiffAt 𝕜 n g z)
    (hQg : ∀ z ∈ range Q ∩ closedBall 0 ρ, Q (g z) = 0)
    (htgt : ∀ z ∈ range Q ∩ closedBall 0 ρ,
      extChartAt I x x + (z + g z) ∈ (extChartAt I x).target) :
    IsEmbeddedSubmanifoldAt I n (Module.finrank 𝕜 Q.range)
      ((fun z ↦ (extChartAt I x).symm (extChartAt I x x + (z + g z))) ''
        (range Q ∩ closedBall 0 ρ)) x := by
  obtain ⟨q, hqs, -, -, -, hq, hqi, hmem⟩ :=
    Q.exists_projectionGraphChart_ball g hQ hQg hgd hgn
  let φ := (chartAt H x).extendTrans I (Homeomorph.subRight (extChartAt I x x))
  have he (p : M) : φ p = extChartAt I x p - extChartAt I x x := by
    rw [OpenPartialHomeomorph.coe_extendTrans, comp_apply, Homeomorph.coe_subRight,
      OpenPartialHomeomorph.extend_coe, extChartAt_coe]
  have hφ : ContMDiffOn I 𝓘(𝕜, E) n φ φ.source :=
    OpenPartialHomeomorph.contMDiffOn_extendTrans _ (IsManifold.chart_mem_maximalAtlas x)
      (contDiff_id.sub contDiff_const).contDiffOn
  have hφi : ContMDiffOn 𝓘(𝕜, E) I n φ.symm φ.target :=
    OpenPartialHomeomorph.contMDiffOn_extendTrans_symm _ (IsManifold.chart_mem_maximalAtlas x)
      (contDiff_id.add contDiff_const).contDiffOn
  have hqc : ContDiffOn 𝕜 n q q.source := fun z hz ↦ (hq z hz).contDiffWithinAt
  have hqic : ContDiffOn 𝕜 n q.symm q.target := fun z hz ↦ (hqi z hz).contDiffWithinAt
  refine isEmbeddedSubmanifoldAt_iff.2 ⟨Q.range, φ.trans q, (Module.finrank_eq_rank ..).symm,
    ⟨by simp [φ], by simp [mem_preimage, he, hqs, hρ]⟩, isSliceChart_iff.2 ?_,
    hqc.contMDiffOn.comp (hφ.mono inter_subset_left) fun _ hp ↦ hp.2,
    hφi.comp (hqic.contMDiffOn.mono inter_subset_left) fun _ hp ↦ hp.2⟩
  intro p hp
  rw [OpenPartialHomeomorph.trans_source] at hp
  rw [OpenPartialHomeomorph.trans_apply, SetLike.mem_coe, hmem (φ p) hp.2, he,
    LinearMap.coe_range, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, by rw [(extChartAt I x).right_inv (htgt z hz), add_sub_cancel_left]⟩
  · rintro ⟨z, hz, heq⟩
    have hp' : p ∈ (extChartAt I x).source := by
      simpa only [φ, OpenPartialHomeomorph.extendTrans_source, extChartAt_source] using hp.1
    refine ⟨z, hz, ?_⟩
    dsimp only at heq ⊢
    rw [heq, add_comm, sub_add_cancel, (extChartAt I x).left_inv hp']

end TauCeti
