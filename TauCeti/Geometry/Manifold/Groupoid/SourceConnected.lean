/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Groupoid.Open
public import TauCeti.Topology.CategoryTheory.Groupoid.SourceConnected

/-!
# The source-connected component of a Lie groupoid is open

In a Lie groupoid the arrows lying in the connected component of the unit of their source fibre
form an open subset of the arrow manifold
(`TauCeti.IsLieGroupoid.isOpen_setOf_mem_sourceComponent`). So the source-connected component
`TauCeti.sourceConnectedComponent`, the wide subgroupoid built from these components, is an open
subgroupoid: the inclusion of its total arrows is an open embedding
(`TauCeti.IsLieGroupoid.isOpenEmbedding_mapTotal_hom_sourceConnectedComponent`). Pulling back
the object and arrow charts along the inclusion gives the component its Lie groupoid structure
(`TauCeti.IsLieGroupoid.isLieGroupoid_sourceConnectedComponent`).

The source map is a submersion, so near each unit the arrow manifold has open neighbourhoods
meeting every source fibre in a preconnected set
(`Manifold.IsSubmersionAt.exists_isOpen_subset_isPreconnected_inter_preimage`); the source map is
open. By `TauCeti.IsTopologicalGroupoid.setOf_mem_sourceComponent_mem_nhds_unit`, the first fact
makes the arrows in the source component of their source a neighbourhood of every unit; with the
second, the topological criterion `TauCeti.IsTopologicalGroupoid.isOpen_setOf_mem_sourceComponent`
applies.

## References

* K. C. H. Mackenzie, *General Theory of Lie Groupoids and Lie Algebroids*, London Math. Soc.
  Lecture Note Ser. 213, Cambridge University Press (2005), Chapter 1.
* I. Moerdijk and J. Mrčun, *Introduction to Foliations and Lie Groupoids*, Cambridge Stud. Adv.
  Math. 91, Cambridge University Press (2003), Section 5.1.
-/

public section

open CategoryTheory Topology
open scoped Manifold ContDiff

namespace TauCeti.IsLieGroupoid

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  (J : ModelWithCorners ℝ E' H') [J.Boundaryless]

section IsGroupoid

variable (C : Type*) [Category C] [IsGroupoid C]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsManifold J ∞ (Quiver.Total C)] [IsLieGroupoid I J C]

include I J in
/-- **The source-connected component of a Lie groupoid is open.** The arrows lying in the
connected component of the unit of their source fibre form an open subset of the arrow manifold. -/
theorem isOpen_setOf_mem_sourceComponent :
    IsOpen {a : Quiver.Total C | a ∈ sourceComponent C a.left} := by
  have := isTopologicalGroupoid I J C
  refine IsTopologicalGroupoid.isOpen_setOf_mem_sourceComponent C (isOpenMap_source I J C)
    (IsTopologicalGroupoid.setOf_mem_sourceComponent_mem_nhds_unit C fun x ↦ ?_)
  obtain ⟨W, -, hW, hxW, hWc⟩ := ((isSubmersion_source (I := I) (J := J) (C := C)).isSubmersionAt
    _).exists_isOpen_subset_isPreconnected_inter_preimage Filter.univ_mem
  exact ⟨W, hW.mem_nhds hxW, hWc⟩

end IsGroupoid

variable {C : Type*} [Groupoid C]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsManifold J ∞ (Quiver.Total C)] [IsLieGroupoid I J C] [IsTopologicalGroupoid C]

include I J in
/-- **The source-connected component of a Lie groupoid is an open subgroupoid.** Its total arrows,
with the subspace topology, are an open subset of the arrow manifold. -/
theorem isOpenEmbedding_mapTotal_hom_sourceConnectedComponent :
    IsOpenEmbedding (sourceConnectedComponent C).hom.toPrefunctor.mapTotal :=
  (sourceConnectedComponent C).isOpenEmbedding_mapTotal_hom <| by
    rw [setOf_mem_sourceConnectedComponent_arrows]
    exact isOpen_setOf_mem_sourceComponent I J C

variable (C) in
omit [IsTopologicalGroupoid C] in
/-- The source-connected component is a Lie groupoid with the smooth structures induced by
its inclusion on objects and total arrows. -/
theorem isLieGroupoid_sourceConnectedComponent :
    letI := isTopologicalGroupoid I J C
    let h₀ := ((sourceConnectedComponent C).isHomeomorph_obj_hom_iff.mpr
      (sourceConnectedComponent_isWide C)).isOpenEmbedding
    let h₁ := isOpenEmbedding_mapTotal_hom_sourceConnectedComponent I J (C := C)
    letI := h₀.isLocalHomeomorph.chartedSpaceComap (H := H)
    letI := h₁.isLocalHomeomorph.chartedSpaceComap (H := H')
    letI := h₀.isLocalHomeomorph.isManifold_chartedSpaceComap (I := I) (n := ∞)
    letI := h₁.isLocalHomeomorph.isManifold_chartedSpaceComap (I := J) (n := ∞)
    IsLieGroupoid I J (sourceConnectedComponent C).objs := by
  let := isTopologicalGroupoid I J C
  intro h₀ h₁
  exact (sourceConnectedComponent C).hom.isLieGroupoid_of_isOpenEmbedding I J h₀ h₁

end TauCeti.IsLieGroupoid
