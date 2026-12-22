/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.SMulGroupoid.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.Restriction.Distance

/-!
# Local distance in Riemannian model charts

Near a point in an atlas chart of an `(Isom X, X)`-manifold, Riemannian distance for the chart
metric equals the Riemannian distance of the images in `X`.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle Manifold Set TopologicalSpace
open scoped ContDiff Manifold TauCeti Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
  {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
  [HasGroupoid M (smulGroupoid (Isom I X) X)]

variable [IsContinuousRiemannianBundle E (fun x : X ↦ TangentSpace I x)]

variable [RegularSpace X] [RegularSpace M]

/-- Around every point in the source of an atlas chart of an `(Isom X, X)`-manifold, the
Riemannian distance from the chart metric agrees with the distance of the chart images.
Regularity ensures that intrinsic Riemannian distance induces the given topology. -/
theorem exists_riemannianEDist_eq_of_mem_atlas
    {C : OpenPartialHomeomorph M X} (hC : C ∈ atlas X M) {z : M} (hz : z ∈ C.source) :
    letI := ChartedSpace.comp H X M
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨chartRiemannianMetric I X M⟩
    ∃ W ∈ 𝓝 z, W ⊆ C.source ∧ ∀ x ∈ W, ∀ y ∈ W,
      riemannianEDist I x y = riemannianEDist I (C x) (C y) := by
  let := ChartedSpace.comp H X M
  have := isManifold_of_hasGroupoid_smulGroupoid I ∞ (Isom I X) (X := X) M
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨chartRiemannianMetric I X M⟩
  have : IsContMDiffRiemannianBundle I 0 E (fun x : X ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  have := isContMDiffRiemannianBundle_chartRiemannianMetric
    (I := I) (X := X) (M := M) (n := 0)
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := 0) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let U : Opens M := ⟨C.source, C.open_source⟩
  let V : Opens X := ⟨C.target, C.open_target⟩
  obtain ⟨W, hW, hWU, hWD⟩ :=
    let : PseudoEMetricSpace M := .ofRiemannianMetric I M
    U.exists_nhds_riemannianEDist_open_eq (I := I) ⟨z, hz⟩
  obtain ⟨W', hW', _, hWD'⟩ :=
    let : PseudoEMetricSpace X := .ofRiemannianMetric I X
    V.exists_nhds_riemannianEDist_open_eq (I := I) ⟨C z, C.map_source hz⟩
  refine ⟨W ∩ C ⁻¹' W', Filter.inter_mem hW ((C.continuousAt hz).preimage_mem_nhds hW'),
    fun _ hx ↦ hWU hx.1, fun x hx y hy ↦ ?_⟩
  have hdist := (chartRiemannianIsometryOfMemAtlas I hC).riemannianEDist_eq
    ⟨x, hWU hx.1⟩ ⟨y, hWU hy.1⟩
  rw [coe_chartRiemannianIsometryOfMemAtlas] at hdist
  exact (hWD x hx.1 y hy.1).symm.trans (hdist.symm.trans (hWD' (C x) hx.2 (C y) hy.2))

end TauCeti
