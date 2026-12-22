/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Groupoid.Open
public import TauCeti.Topology.CategoryTheory.Groupoid.SourceConnected
import TauCeti.Geometry.Manifold.Submersion.ConnectedComponent

/-!
# The open source-connected component of a Lie groupoid

The union of the components of the units in the source fibres is open in the total arrow
manifold. This is stronger than openness of each component in its own fibre. It allows
`TauCeti.sourceConnectedComponent` to inherit the ambient smooth structure on arrows, which
is needed to compare the tangent kernels of the source maps at the units.

The algebraic closure laws and source-connectedness are those of the underlying topological
groupoid. The object and arrow charts are pulled back along the inclusion functor.
-/

public section

open CategoryTheory Topology Set
open scoped Manifold ContDiff

namespace TauCeti.IsLieGroupoid

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  (J : ModelWithCorners ℝ E' H') [J.Boundaryless]
  (C : Type*)

section Arrows

variable [Category C] [IsGroupoid C]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsManifold J ∞ (Quiver.Total C)] [IsLieGroupoid I J C]

include I J in
/-- The union of the source components of the units is open in the arrow manifold. -/
theorem isOpen_sourceConnectedComponent :
    IsOpen {a : Quiver.Total C | a ∈ sourceComponent C a.left} := by
  have : LocallyConnectedSpace H' := J.toHomeomorph.locallyConnectedSpace
  have := ChartedSpace.locallyConnectedSpace H' (Quiver.Total C)
  have hs := isSubmersion_source (I := I) (J := J) (C := C)
  have hu := contMDiff_unit (I := I) (J := J) (C := C)
  simp only [sourceComponent_def]
  exact hs.isOpen_setOf_mem_connectedComponentIn hu.continuous (fun _ ↦ rfl)

end Arrows

variable [Groupoid C] [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsManifold J ∞ (Quiver.Total C)] [IsLieGroupoid I J C]

/-- Inclusion of the source-connected component is an open embedding on total arrows. -/
theorem isOpenEmbedding_mapTotal_sourceConnectedComponent :
    letI := isTopologicalGroupoid I J C
    IsOpenEmbedding (sourceConnectedComponent C).hom.toPrefunctor.mapTotal := by
  let := isTopologicalGroupoid I J C
  have ho : IsOpen {a : Quiver.Total C |
      a.hom ∈ (sourceConnectedComponent C).arrows a.left a.right} := by
    simpa only [mem_sourceConnectedComponent_arrows] using isOpen_sourceConnectedComponent I J C
  simpa only [Function.comp_def, Subgroupoid.coe_totalHomeomorph_apply] using
    ho.isOpenEmbedding_subtypeVal.comp (sourceConnectedComponent C).totalHomeomorph.isOpenEmbedding

/-- The source-connected component is a Lie groupoid with the smooth structures induced by
its inclusion on objects and total arrows. -/
theorem isLieGroupoid_sourceConnectedComponent :
    letI := isTopologicalGroupoid I J C
    let h₀ := ((sourceConnectedComponent C).isHomeomorph_obj_hom_iff.mpr
      (sourceConnectedComponent_isWide C)).isOpenEmbedding
    let h₁ := isOpenEmbedding_mapTotal_sourceConnectedComponent I J C
    letI := h₀.isLocalHomeomorph.chartedSpaceComap (H := H)
    letI := h₁.isLocalHomeomorph.chartedSpaceComap (H := H')
    letI := h₀.isLocalHomeomorph.isManifold_chartedSpaceComap (I := I) (n := ∞)
    letI := h₁.isLocalHomeomorph.isManifold_chartedSpaceComap (I := J) (n := ∞)
    IsLieGroupoid I J (sourceConnectedComponent C).objs := by
  let := isTopologicalGroupoid I J C
  intro h₀ h₁
  exact (sourceConnectedComponent C).hom.isLieGroupoid_of_isOpenEmbedding I J h₀ h₁

end TauCeti.IsLieGroupoid
