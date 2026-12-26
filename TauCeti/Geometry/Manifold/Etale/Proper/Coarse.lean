/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Etale.Proper.Basic
import Mathlib.Topology.Separation.CompletelyRegular
import TauCeti.Topology.CategoryTheory.IsomorphismClasses

/-!
# The coarse space of a proper étale Lie groupoid

The coarse space of a proper étale Lie groupoid `C`, the underlying space of the orbifold it
presents, is the quotient of the manifold of objects by isomorphism. The projection from the objects
is an open quotient map and the coarse space is Hausdorff, by the corresponding facts for
topological groupoids in `TauCeti.Topology.CategoryTheory.IsomorphismClasses`.

The isomorphism classes are countable, since source is a local diffeomorphism from a second
countable manifold. So when a connected group acts on the objects, an object whose isomorphism class
is preserved is itself fixed: the fixed points of the group on the coarse space are the classes of
the fixed objects.

## Main results

All declarations are in the namespace `TauCeti.IsProperEtaleGroupoid`.

* `isOpenQuotientMap_isomorphismClassesMk`: the projection to the coarse space is an open quotient
  map.
* `t2Space_isomorphismClasses`: the coarse space is Hausdorff.
* `countable_setOf_nonempty_hom`: only countably many objects are isomorphic to a given one.
* `mem_fixedPoints_iff_forall_nonempty_hom`: a connected group acting on the objects fixes an object
  exactly when it preserves its isomorphism class.

## References

* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Section 2.
-/

public section

open CategoryTheory MulAction Set Topology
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

/-- The projection from the objects of a proper étale Lie groupoid to its coarse space is an open
quotient map. -/
theorem isOpenQuotientMap_isomorphismClassesMk :
    IsOpenQuotientMap (Quotient.mk (isIsomorphicSetoid C)) :=
  let _ : Groupoid C := Groupoid.ofIsGroupoid
  TauCeti.isOpenQuotientMap_isomorphismClassesMk (IsLieGroupoid.contMDiff_source I' J C).continuous
    (IsLieGroupoid.isOpenMap_target I' J C)

/-- The coarse space of a proper étale Lie groupoid is Hausdorff. -/
theorem t2Space_isomorphismClasses : T2Space (Quotient (isIsomorphicSetoid C)) :=
  let _ : Groupoid C := Groupoid.ofIsGroupoid
  TauCeti.t2Space_isomorphismClasses (IsLieGroupoid.contMDiff_source I' J C).continuous
    (IsLieGroupoid.isOpenMap_target I' J C)
    (isProperMap_source_target (I := I') (J := J)).isClosedMap.isClosed_range

/-- **Isomorphism classes are countable.** In a proper étale Lie groupoid only countably many
objects are isomorphic to a given object: the arrows out of it form a discrete subset of the second
countable manifold of arrows. -/
theorem countable_setOf_nonempty_hom (x : C) : {y : C | Nonempty (x ⟶ y)}.Countable := by
  have := IsLieGroupoid.secondCountableTopology_arrows (I := I') (J := J) (C := C)
  have hd : IsDiscrete (Quiver.Total.left ⁻¹' {x} : Set (Quiver.Total C)) :=
    (isLocalDiffeomorph_source (I := I') (J := J)).isLocalHomeomorph.isLocallyInjective
      |>.isDiscrete_preimage_singleton x
  have := hd.to_subtype
  refine ((countable_of_Lindelof_of_discrete (X := (Quiver.Total.left ⁻¹' {x} :
    Set (Quiver.Total C)))).to_set.image Quiver.Total.right).mono ?_
  rintro y ⟨f⟩
  exact ⟨⟨x, y, f⟩, rfl, rfl⟩

/-- **Fixed objects and fixed points of the coarse space.** Let a connected group `G` act
continuously on the objects of a proper étale Lie groupoid. Then `G` fixes an object `x` exactly
when it fixes the class of `x` in the coarse space: the orbit of `x` is a connected subset of the
isomorphism class of `x`, which is countable. -/
theorem mem_fixedPoints_iff_forall_nonempty_hom {G : Type*} [Group G] [TopologicalSpace G]
    [PreconnectedSpace G] [MulAction G C] [ContinuousSMul G C] {x : C} :
    x ∈ fixedPoints G C ↔ ∀ g : G, Nonempty (x ⟶ g • x) := by
  refine ⟨fun hx g ↦ ⟨eqToHom (hx g).symm⟩, fun hx g ↦ ?_⟩
  have := IsLieGroupoid.t2Space_objects (I := I') (J := J) (C := C)
  have := IsLieGroupoid.secondCountableTopology_objects I' J C
  have : LocallyCompactSpace C := Manifold.locallyCompact_of_finiteDimensional I'
  -- A regular second countable space is normal, so countable subsets are totally disconnected.
  have : T4Space C := { }
  have hconn : IsPreconnected (range fun g : G ↦ g • x) :=
    isPreconnected_range (continuous_id.smul continuous_const)
  exact Set.Countable.isTotallyDisconnected (countable_setOf_nonempty_hom I' J x) _
    (range_subset_iff.2 hx) hconn (mem_range_self g) ⟨1, one_smul G x⟩

end IsProperEtaleGroupoid

end TauCeti
