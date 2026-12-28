/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Etale.Proper.Basic

/-!
# The coarse space of a proper étale Lie groupoid

The coarse space of a proper étale Lie groupoid `C`, the underlying space of the orbifold it
presents, is the quotient of the manifold of objects by isomorphism. It is Hausdorff, by the
corresponding fact for topological groupoids in
`TauCeti.Topology.CategoryTheory.IsomorphismClasses`.

The facts that need less than a proper étale Lie groupoid are stated at their natural level: the
projection to the coarse space is an open quotient map for every Lie groupoid
(`TauCeti.IsLieGroupoid.isOpenQuotientMap_isomorphismClassesMk`), and the description of the
objects fixed by a connected group in terms of their isomorphism classes holds for every
topological category with locally homeomorphic source, second countable arrows and completely
regular T1 objects (`TauCeti.mem_fixedPoints_iff_forall_nonempty_hom`).

## Main results

* `TauCeti.IsProperEtaleGroupoid.t2Space_isomorphismClasses`: the coarse space is Hausdorff.

## References

* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Section 2.
-/

public section

open CategoryTheory
open scoped ContDiff Manifold

namespace TauCeti

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') [I'.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] (J : ModelWithCorners ℝ F K) [J.Boundaryless]
  {C : Type*} [Category C] [IsGroupoid C]
  [TopologicalSpace C] [ChartedSpace H' C] [IsManifold I' ∞ C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace K (Quiver.Total C)]
  [IsManifold J ∞ (Quiver.Total C)] [IsProperEtaleGroupoid I' J C]

namespace IsProperEtaleGroupoid

include I' J

/-- The coarse space of a proper étale Lie groupoid is Hausdorff. -/
theorem t2Space_isomorphismClasses : T2Space (Quotient (isIsomorphicSetoid C)) :=
  let _ : Groupoid C := Groupoid.ofIsGroupoid
  TauCeti.t2Space_isomorphismClasses (IsLieGroupoid.contMDiff_source I' J C).continuous
    (IsLieGroupoid.isOpenMap_target I' J C)
    (isProperMap_source_target (I := I') (J := J)).isClosedMap.isClosed_range

end IsProperEtaleGroupoid

end TauCeti
