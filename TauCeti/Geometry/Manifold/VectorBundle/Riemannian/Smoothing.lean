/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.SectionTopology
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Symmetric
import TauCeti.Geometry.Manifold.VectorBundle.Section.Smoothing

/-!
# Smooth Riemannian metrics are dense among metrics of finite regularity

On a smooth finite-rank vector bundle over a compact manifold without boundary, every `C^k`
Riemannian metric is a limit of smooth metrics in the topology of `C^k` convergence
(`Bundle.ContMDiffRiemannianMetric.denseRange_ofLE_frameTopology`).

Smooth sections are dense in the `C^k` sections of the bundle of symmetric bilinear forms
(`ContMDiffSection.dense_setOf_contMDiff`), and the metrics form an open subset of them
(`Bundle.ContMDiffRiemannianMetric.isOpenEmbedding_toSymmetricSection_frameTopology`), so a smooth
section near enough to a metric is again a metric.

## References

* M. Hirsch, *Differential Topology*, GTM 33, Springer, 1976, Chapter 2, §2.
-/

public section

open Bundle Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [CompactSpace B] [T2Space B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] {k : ℕ∞} [IsManifold IB ∞ B]
  [ContMDiffVectorBundle ∞ F V IB]
  {ι : Type*}
  (e : ι → Trivialization (symmetricBilinearMaps ℝ F ℝ)
    (π (symmetricBilinearMaps ℝ F ℝ) (fun x ↦ symmetricBilinearMaps ℝ (V x) ℝ)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens B) (hU : ∀ i, (U i : Set B) ⊆ (e i).baseSet)

/-- **Smooth metrics are dense among the `C^k` metrics**, `k ≤ ∞`, on a smooth finite-rank bundle
over a compact boundaryless manifold, for the topology of `C^k` convergence defined by any covering
system of smooth frames. -/
theorem denseRange_ofLE_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i) :
    letI := frameTopology IB k e U hU
    DenseRange fun g : ContMDiffRiemannianMetric IB ∞ F V ↦
      g.ofLE (m := (k : ℕ∞ω)) (WithTop.coe_le_coe.2 le_top) := by
  let _ := ContMDiffSection.frameTopology (I := IB) (n := k) e U hU
  let _ := frameTopology IB k e U hU
  refine dense_iff_inter_open.2 fun O hO hne ↦ ?_
  -- The metrics in `O` form a nonempty open set of `C^k` sections, which contains a smooth one.
  obtain ⟨_, ⟨g, hgO, rfl⟩, hs⟩ :=
    (ContMDiffSection.dense_setOf_contMDiff e U hU).inter_open_nonempty _
      ((isOpenEmbedding_toSymmetricSection_frameTopology e U hU hcover).isOpenMap O hO)
      (hne.image _)
  have hg := TauCeti.Manifold.contMDiff_symmetricBilinearMaps_iff.1 hs
  simp only [coe_toSymmetricSection_apply] at hg
  exact ⟨g, hgO, { g with contMDiff := hg }, by ext x v w; rw [ofLE_inner]⟩

end Bundle.ContMDiffRiemannianMetric
