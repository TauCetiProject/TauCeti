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
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Topology.Frontier.DenseImage

/-!
# Frontiers of images of manifold interiors

Throughout, the target model is finite-dimensional over `ℝ` or `ℂ` and the model finranks agree.
A continuous injection from a nonempty source then forces the source model to be finite-dimensional.

A continuous injection maps the intrinsic interior to an open set with the same closure as the
range of the map. The intersection of the frontier with the range is
the image of the intrinsic boundary.
The frontier equals that image exactly when the range is closed.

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
  {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
  [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  {f : M → N}

variable [IsRCLikeNormedField 𝕜]

private theorem Continuous.finiteDimensional_source_of_finrank_eq [Nonempty M]
    (hf : Continuous f) (I : ModelWithCorners 𝕜 E H) (I' : ModelWithCorners 𝕜 E' H')
    (hEE' : finrank 𝕜 E = finrank 𝕜 E') (hinj : Function.Injective f) :
    FiniteDimensional 𝕜 E := by
  by_contra hE
  have : Subsingleton E' := Module.finrank_zero_iff.1
    (hEE' ▸ Module.finrank_of_not_finite hE)
  have : DiscreteTopology N := I'.discreteTopology N
  let : DiscreteTopology M := .of_continuous_injective hf hinj
  let := IsRCLikeNormedField.rclike 𝕜
  exact hE (FiniteDimensional.of_locallyCompact_manifold M I)

private theorem Continuous.dense_manifoldInterior_and_isOpen_image
    (hf : Continuous f) (I : ModelWithCorners 𝕜 E H) (I' : ModelWithCorners 𝕜 E' H')
    (hEE' : finrank 𝕜 E = finrank 𝕜 E') (hinj : Function.Injective f) :
    Dense (I.interior M) ∧ IsOpen (f '' I.interior M) := by
  refine ⟨?_, hf.continuousOn.isOpen_image_manifoldInterior I' hEE' hinj.injOn⟩
  intro x
  let : Nonempty M := ⟨x⟩
  let := hf.finiteDimensional_source_of_finrank_eq I I' hEE' hinj
  exact I.dense_interior_of_finiteDimensional x

namespace Continuous

variable (I)

/-- For a continuous injection with equal model finranks and finite-dimensional target model,
the preimage of the frontier of the intrinsic interior image is the intrinsic boundary. -/
theorem preimage_frontier_image_interior (hf : Continuous f)
    (I' : ModelWithCorners 𝕜 E' H') (hEE' : finrank 𝕜 E = finrank 𝕜 E')
    (hinj : Function.Injective f) :
    f ⁻¹' frontier (f '' I.interior M) = I.boundary M := by
  obtain ⟨hdense, hopen⟩ := hf.dense_manifoldInterior_and_isOpen_image I I' hEE' hinj
  rw [hf.preimage_frontier_image_of_dense hinj hdense hopen, I.compl_interior]

/-- For a continuous injection with equal model finranks and finite-dimensional target model,
the image of the intrinsic boundary is where the frontier of the intrinsic interior image
meets the range. -/
theorem image_boundary_eq_frontier_image_interior_inter_range (hf : Continuous f)
    (I' : ModelWithCorners 𝕜 E' H') (hEE' : finrank 𝕜 E = finrank 𝕜 E')
    (hinj : Function.Injective f) :
    f '' I.boundary M = frontier (f '' I.interior M) ∩ range f := by
  obtain ⟨hdense, hopen⟩ := hf.dense_manifoldInterior_and_isOpen_image I I' hEE' hinj
  rw [← I.compl_interior, hf.image_compl_eq_frontier_image_inter_range_of_dense hinj hdense hopen]

/-- For a continuous injection with equal model finranks and finite-dimensional target model,
the frontier of the intrinsic interior image equals the image of the intrinsic boundary exactly
when the range is closed. -/
theorem frontier_image_interior_eq_image_boundary_iff_isClosed_range (hf : Continuous f)
    (I' : ModelWithCorners 𝕜 E' H') (hEE' : finrank 𝕜 E = finrank 𝕜 E')
    (hinj : Function.Injective f) :
    frontier (f '' I.interior M) = f '' I.boundary M ↔ IsClosed (range f) := by
  obtain ⟨hdense, hopen⟩ := hf.dense_manifoldInterior_and_isOpen_image I I' hEE' hinj
  rw [← I.compl_interior, hf.frontier_image_eq_image_compl_iff_isClosed_range hinj hdense hopen]

end Continuous

/-- If an embedding with equal model finranks and finite-dimensional target model sends the
source's intrinsic boundary into the ambient intrinsic interior, then the interior of the
range is the image of the source's intrinsic interior. -/
theorem Topology.IsEmbedding.interior_range_eq_image_interior (hf : IsEmbedding f)
    (hEE' : finrank 𝕜 E = finrank 𝕜 E') (hboundary : MapsTo f (I.boundary M) (I'.interior N)) :
    interior (range f) = f '' I.interior M := by
  have hopen : IsOpen (f '' I.interior M) :=
    hf.continuous.continuousOn.isOpen_image_manifoldInterior I' hEE' hf.injective.injOn
  refine Subset.antisymm ?_ (hopen.subset_interior_iff.2 (image_subset_range f _))
  intro y hy
  obtain ⟨x, rfl⟩ := interior_subset hy
  let : Nonempty M := ⟨x⟩
  let := hf.continuous.finiteDimensional_source_of_finrank_eq I I' hEE' hf.injective
  refine mem_image_of_mem f ((I.isInteriorPoint_iff_not_isBoundaryPoint x).2 fun hx ↦ ?_)
  exact hf.notMem_interior_range_of_isBoundaryPoint hx (hboundary hx) hy

/-- If a closed embedding with equal model finranks and finite-dimensional target model sends
the source's intrinsic boundary into the ambient intrinsic interior, then the frontier of the
range is the image of the source's intrinsic boundary. -/
theorem Topology.IsClosedEmbedding.frontier_range_eq_image_boundary (hf : IsClosedEmbedding f)
    (hEE' : finrank 𝕜 E = finrank 𝕜 E') (hboundary : MapsTo f (I.boundary M) (I'.interior N)) :
    frontier (range f) = f '' I.boundary M := by
  rw [hf.isClosed_range.frontier_eq, hf.isEmbedding.interior_range_eq_image_interior hEE' hboundary,
    Set.range_sdiff_image hf.injective, I.compl_interior]
