/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

import Mathlib.Tactic.TypeStar
import TauCeti.Geometry.Manifold.Boundary.Invariance
import TauCeti.Geometry.Manifold.Boundary.Invariance.Embedding
import TauCeti.Topology.Closure

/-!
# Frontiers of images of manifold interiors

A continuous injection between equal-dimensional charted spaces over `ℝ` or `ℂ` maps the
intrinsic interior to an open set. Density of the intrinsic interior makes the closure of this open
set equal to the closure of the range. The intersection of the frontier with the range is the
image of the intrinsic boundary. The frontier equals that image exactly when the range is closed.

If an embedding sends the intrinsic boundary into the ambient intrinsic interior, its range has
interior equal to the image of the intrinsic interior. For a closed embedding, the frontier of the
range is then the image of the intrinsic boundary.

## Main results

* `Continuous.preimage_frontier_image_interior` identifies the preimage of the frontier.
* `Continuous.image_boundary_eq_frontier_image_interior_inter_range` identifies the part of the
  frontier that lies in the range.
* `Continuous.frontier_image_interior_eq_image_boundary_iff_isClosed_range` characterizes when the
  whole frontier is the image of the boundary.
* `Topology.IsEmbedding.interior_range_eq_image_interior` identifies the interior of the range
  when the intrinsic boundary maps into the ambient intrinsic interior.
* `Topology.IsClosedEmbedding.frontier_range_eq_image_boundary` identifies the frontier of the
  range of a closed embedding under the same boundary condition.

## References

The frontier of the embedded open annulus in the PaperLib contributors' work motivates the
frontier calculation.
[PaperLib source](https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Topology/SurfaceMappingClass/PantsCollar.lean#L181-L200),
[public adaptation](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/Topology/SurfaceMappingClass/PantsCollar.lean#L181-L200),
[Apache 2.0 license](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/LICENSE).
-/

public section

open Set Module Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
  [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  {f : M → N}

variable [IsRCLikeNormedField 𝕜]

private theorem isOpen_image_manifoldInterior (I : ModelWithCorners 𝕜 E H)
    (I' : ModelWithCorners 𝕜 E' H') (hEE' : finrank 𝕜 E = finrank 𝕜 E')
    (hf : ContinuousOn f (I.interior M)) (hinj : InjOn f (I.interior M)) :
    IsOpen (f '' I.interior M) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hf.image_mem_nhds_of_injOn I' hEE'
    ((I.isOpen_interior_of_finiteDimensional M).mem_nhds hx) hinj hx

namespace Continuous

variable (I)

/-- For a continuous injection between charted spaces of the same finite dimension over `ℝ` or
`ℂ`, the preimage of the frontier of the image of the intrinsic interior is the intrinsic
boundary. -/
theorem preimage_frontier_image_interior (hf : Continuous f)
    (I' : ModelWithCorners 𝕜 E' H') (hEE' : finrank 𝕜 E = finrank 𝕜 E')
    (hinj : Function.Injective f) :
    f ⁻¹' frontier (f '' I.interior M) = I.boundary M := by
  have hopen := isOpen_image_manifoldInterior I I' hEE' hf.continuousOn hinj.injOn
  rw [hopen.frontier_eq, preimage_sdiff,
    hf.closure_image_of_dense (I.dense_interior_of_finiteDimensional (M := M)),
    preimage_eq_univ_iff.2 (subset_closure : range f ⊆ closure (range f)),
    preimage_image_eq _ hinj, ← compl_eq_univ_sdiff, I.compl_interior]

/-- For a continuous injection between charted spaces of the same finite dimension over `ℝ` or
`ℂ`, the image of the intrinsic boundary is the frontier of the image of the intrinsic interior
intersected with the range. -/
theorem image_boundary_eq_frontier_image_interior_inter_range (hf : Continuous f)
    (I' : ModelWithCorners 𝕜 E' H') (hEE' : finrank 𝕜 E = finrank 𝕜 E')
    (hinj : Function.Injective f) :
    f '' I.boundary M = frontier (f '' I.interior M) ∩ range f := by
  rw [← hf.preimage_frontier_image_interior I I' hEE' hinj, image_preimage_eq_inter_range]

/-- For a continuous injection between charted spaces of the same finite dimension over `ℝ` or
`ℂ`, the frontier of the image of the intrinsic interior equals the image of the intrinsic
boundary exactly when the range is closed. -/
theorem frontier_image_interior_eq_image_boundary_iff_isClosed_range (hf : Continuous f)
    (I' : ModelWithCorners 𝕜 E' H') (hEE' : finrank 𝕜 E = finrank 𝕜 E')
    (hinj : Function.Injective f) :
    frontier (f '' I.interior M) = f '' I.boundary M ↔ IsClosed (range f) := by
  constructor
  · intro h
    rw [← closure_eq_iff_isClosed,
      ← hf.closure_image_of_dense (I.dense_interior_of_finiteDimensional (M := M)),
      closure_eq_self_union_frontier, h, ← image_union, I.interior_union_boundary_eq_univ,
      image_univ]
  · intro h
    rw [hf.image_boundary_eq_frontier_image_interior_inter_range I I' hEE' hinj,
      inter_eq_left.2 (frontier_subset_closure.trans
        (h.closure_subset_iff.2 (image_subset_range f (I.interior M))))]

end Continuous

/-- For an embedding of charted spaces of the same finite dimension over `ℝ` or `ℂ` sending the
source's intrinsic boundary into the ambient intrinsic interior, the interior of the range is
the image of the source's intrinsic interior. -/
theorem Topology.IsEmbedding.interior_range_eq_image_interior (hf : IsEmbedding f)
    (hEE' : finrank 𝕜 E = finrank 𝕜 E') (hboundary : MapsTo f (I.boundary M) (I'.interior N)) :
    interior (range f) = f '' I.interior M := by
  have hopen :=
    isOpen_image_manifoldInterior I I' hEE' hf.continuous.continuousOn hf.injective.injOn
  refine Subset.antisymm ?_ (hopen.subset_interior_iff.2 (image_subset_range f _))
  intro y hy
  obtain ⟨x, rfl⟩ := interior_subset hy
  refine mem_image_of_mem f ((I.isInteriorPoint_iff_not_isBoundaryPoint x).2 fun hx ↦ ?_)
  exact hf.notMem_interior_range_of_isBoundaryPoint hx (hboundary hx) hy

/-- For a closed embedding of charted spaces of the same finite dimension over `ℝ` or `ℂ` sending
the source's intrinsic boundary into the ambient intrinsic interior, the frontier of the range
is the image of the source's intrinsic boundary. -/
theorem Topology.IsClosedEmbedding.frontier_range_eq_image_boundary (hf : IsClosedEmbedding f)
    (hEE' : finrank 𝕜 E = finrank 𝕜 E') (hboundary : MapsTo f (I.boundary M) (I'.interior N)) :
    frontier (range f) = f '' I.boundary M := by
  rw [hf.isClosed_range.frontier_eq, hf.isEmbedding.interior_range_eq_image_interior hEE' hboundary,
    Set.range_sdiff_image hf.injective, I.compl_interior]
