/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

import TauCeti.Geometry.Manifold.Boundary.Invariance.Homeomorph

/-!
# Interior points of the range of a manifold embedding

An embedding with a finite-dimensional source model reflects intrinsic interior points wherever
its range is a neighbourhood of the image point. Over the interior of its range it restricts to a
homeomorphism between open subsets, which carries intrinsic boundary points to intrinsic boundary
points by `Homeomorph.image_boundary`.

By `Topology.IsEmbedding.notMem_interior_range_of_isBoundaryPoint`, when an embedded
cylinder lies in the intrinsic interior of a surface, the images of its rim points lie outside
the interior of its range.
-/

open Set TopologicalSpace Topology

public section

universe u𝕜 uE uH uE' uH' uM uN

namespace Topology.IsEmbedding

variable {𝕜 : Type u𝕜} [NontriviallyNormedField 𝕜]
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {E' : Type uE'} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type uH'} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace H' N] {f : M → N} {x : M}

/-- If the range of an embedding with a finite-dimensional source model is a neighbourhood of an
ambient interior point `f x`, then `x` is an intrinsic interior point. -/
theorem isInteriorPoint_of_range_mem_nhds (hf : IsEmbedding f)
    (hrange : range f ∈ 𝓝 (f x)) (hfx : I'.IsInteriorPoint (f x)) : I.IsInteriorPoint x := by
  refine (I.isInteriorPoint_iff_not_isBoundaryPoint x).2 fun hx => ?_
  let V : Opens N := ⟨interior (range f), isOpen_interior⟩
  let U : Opens M := ⟨f ⁻¹' V, V.isOpen.preimage hf.continuous⟩
  let e : U ≃ₜ V := hf.homeomorphOfSubsetRange interior_subset
  let u : U := ⟨x, mem_interior_iff_mem_nhds.2 hrange⟩
  have hu : u ∈ I.boundary U := I.isBoundaryPoint_iff_isBoundaryPoint_val.2 hx
  have hv : e u ∈ I'.boundary V :=
    e.image_boundary I I' ▸ mem_image_of_mem e hu
  have hfxb : I'.IsBoundaryPoint (f x) := by
    simpa only [e, hf.homeomorphOfSubsetRange_apply_coe] using
      I'.isBoundaryPoint_iff_isBoundaryPoint_val.1 hv
  exact (I'.isInteriorPoint_iff_not_isBoundaryPoint (f x)).mp hfx hfxb

/-- For an embedding with a finite-dimensional source model, an intrinsic boundary point whose
image is an ambient interior point maps outside the interior of the range. -/
theorem notMem_interior_range_of_isBoundaryPoint (hf : IsEmbedding f)
    (hx : I.IsBoundaryPoint x) (hfx : I'.IsInteriorPoint (f x)) : f x ∉ interior (range f) :=
  fun hrange => (I.isBoundaryPoint_iff_not_isInteriorPoint x).mp hx
    (hf.isInteriorPoint_of_range_mem_nhds (mem_interior_iff_mem_nhds.mp hrange) hfx)

end Topology.IsEmbedding
