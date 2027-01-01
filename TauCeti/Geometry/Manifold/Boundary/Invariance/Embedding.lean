/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

import TauCeti.Geometry.Manifold.Boundary.Invariance
import TauCeti.Geometry.Manifold.Boundary.Invariance.Homeomorph
import TauCeti.Topology.ContinuousMap.Glue.ClosedEmbeddings

/-!
# Interior points of the range of a manifold embedding

An embedding with a finite-dimensional source model reflects intrinsic interior points wherever
its range is a neighbourhood of the image point. Over the interior of its range it restricts to a
homeomorphism between open subsets, which carries intrinsic boundary points to intrinsic boundary
points by `Homeomorph.image_boundary`.

By `Topology.IsEmbedding.notMem_interior_range_of_isBoundaryPoint`, when an embedded
cylinder lies in the intrinsic interior of a surface, the images of its rim points lie outside
the interior of its range.

For a closed embedding `ι : M → B` between manifolds of the same finite dimension, a continuous
family of maps on `M` extends by any continuous family of maps on `B` with the same values on `∂M`
(`Topology.IsClosedEmbedding.continuous_extend_prodMap_id`), since by invariance of domain the image
of `M` meets the closure of its complement only in points of `∂M`. In particular, a family of maps
`M → M` which are the identity on `∂M` extends by the identity
(`Topology.IsClosedEmbedding.continuous_extend_snd`).
-/

open Function Set TopologicalSpace Topology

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

namespace Topology.IsClosedEmbedding

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
  {H' : Type*} [TopologicalSpace H']
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {B : Type*} [TopologicalSpace B] [ChartedSpace H' B] {ι : M → B}
  {P : Type*} [TopologicalSpace P]

/-- **Extension of a family of maps.** Let `ι : M → B` be a closed embedding between manifolds of
the same finite dimension. Let `f` be a continuous family of maps on `M` and `g` one on `B`, with
parameters in `P` and values in any space, such that `f u x = g u (ι x)` for `x ∈ ∂M`. Then `f` on
`M` and `g` outside `M` form a continuous family of maps on `B`. -/
theorem continuous_extend_prodMap_id (hι : IsClosedEmbedding ι) (J : ModelWithCorners 𝕜 E' H')
    (hdim : Module.finrank 𝕜 E = Module.finrank 𝕜 E') {Y : Type*} [TopologicalSpace Y]
    {f : P × M → Y} {g : P × B → Y} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ u, ∀ x ∈ I.boundary M, f (u, x) = g (u, ι x)) :
    Continuous (extend (Prod.map id ι) f g) := by
  have hi : IsClosedEmbedding (Prod.map id ι : P × M → P × B) := .prodMap .id hι
  have hj : IsClosedEmbedding (Prod.map id Subtype.val : P × closure (range ι)ᶜ → P × B) :=
    .prodMap .id isClosed_closure.isClosedEmbedding_subtypeVal
  have hij : range (Prod.map id ι : P × M → P × B) ∪
      range (Prod.map id Subtype.val : P × closure (range ι)ᶜ → P × B) = univ := by
    refine eq_univ_of_forall fun ⟨u, z⟩ ↦ ?_
    by_cases hz : z ∈ range ι
    · exact .inl (by simpa using hz)
    · exact .inr ⟨⟨u, z, subset_closure hz⟩, rfl⟩
  have hab (p : P × M) (q : P × closure (range ι)ᶜ)
      (h : Prod.map id ι p = Prod.map id Subtype.val q) :
      f p = g (Prod.map id Subtype.val q) := by
    rw [← h]
    refine hfg p.1 p.2 ?_
    rw [← ModelWithCorners.compl_interior]
    intro hy
    -- By invariance of domain the range of `ι` is a neighbourhood of `ι p.2`.
    have hn : range ι ∈ 𝓝 (ι p.2) := by
      simpa only [image_univ] using hι.continuous.continuousOn.image_mem_nhds_of_injOn J hdim
        Filter.univ_mem hι.injective.injOn hy
    have hpq : ι p.2 = q.2 := by simpa only [Prod.map_snd] using congrArg Prod.snd h
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff_nhds.1 (hpq ▸ q.2.property) _ hn
    exact hz' hz
  convert (ContinuousMap.glueClosedEmbeddings ⟨f, hf⟩ ⟨_, hg.comp hj.continuous⟩ hi hj hij
    hab).continuous
  ext x
  by_cases hx : x ∈ range (Prod.map id ι : P × M → P × B)
  · obtain ⟨p, rfl⟩ := hx
    rw [hi.injective.extend_apply, ContinuousMap.glueClosedEmbeddings_apply_left,
      ContinuousMap.coe_mk]
  · obtain ⟨q, rfl⟩ := ((mem_union _ _ _).1 (hij ▸ mem_univ x)).resolve_left hx
    rw [extend_apply' _ _ _ hx, ContinuousMap.glueClosedEmbeddings_apply_right,
      ContinuousMap.coe_mk, comp_apply]

/-- **Extension of a homotopy.** Let `ι : M → B` be a closed embedding between manifolds of the same
finite dimension. A continuous family of maps `M → M` which are the identity on `∂M` extends by the
identity to a continuous family of maps `B → B`. -/
theorem continuous_extend_snd (hι : IsClosedEmbedding ι) (J : ModelWithCorners 𝕜 E' H')
    (hdim : Module.finrank 𝕜 E = Module.finrank 𝕜 E') (R : C(P × M, M))
    (hR : ∀ u, ∀ x ∈ I.boundary M, R (u, x) = x) :
    Continuous (extend (Prod.map id ι) (ι ∘ R) Prod.snd : P × B → B) :=
  hι.continuous_extend_prodMap_id J hdim (hι.continuous.comp R.continuous) continuous_snd
    fun u x hx ↦ congrArg ι (hR u x hx)

end Topology.IsClosedEmbedding
