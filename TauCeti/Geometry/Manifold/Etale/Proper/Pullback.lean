/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Groupoid.ProperEtale
public import TauCeti.Geometry.Manifold.InducedCategory
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Sigma
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Pullbacks of proper étale groupoids along local diffeomorphisms

Let `D` be a proper étale Lie groupoid and `f : M → D` a smooth local diffeomorphism from a
Hausdorff second-countable manifold `M`. The pullback groupoid
`CategoryTheory.InducedCategory D f` has objects `M` and arrows `x ⟶ y` all the arrows
`f x ⟶ f y` of `D`, with the charts of `TauCeti.Geometry.Manifold.InducedCategory`. It is again a
proper étale Lie groupoid (`CategoryTheory.InducedCategory.isProperEtaleGroupoid`).

The main instance is the refinement of `D` by a family of open sets `U i` of objects: the pullback
along the disjoint union `Σ i, U i → D` of the inclusions, whose arrows from a point of `U i` to a
point of `U j` are the arrows of `D` between them. For countably many open sets it is again proper
étale (`CategoryTheory.InducedCategory.isProperEtaleGroupoid_sigma`). Every arrow of `D` between
points of the `U i` is kept, including the isotropy that acts trivially, so the isotropy groups
are those of `D` (Mathlib's `CategoryTheory.Functor.FullyFaithful.autMulEquivOfFullyFaithful`
applied to `CategoryTheory.fullyFaithfulInducedFunctor`). When the open sets meet every orbit, the
coarse space of the refinement is that of `D`
(`CategoryTheory.InducedCategory.isHomeomorph_isomorphismClasses_map_inducedFunctor`). Taking for
the `U i` the domains of linear charts gives the groupoid presented by an atlas of charts of `D`.

## References

* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Sections 2 and 3.
* I. Moerdijk and J. Mrčun, *Introduction to foliations and Lie groupoids*, Sections 5.3 and 5.4.
-/

public section

open CategoryTheory TauCeti TopologicalSpace
open scoped ContDiff Manifold

namespace CategoryTheory.InducedCategory

variable {E H F K E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace K]
  (J : ModelWithCorners ℝ F K) [J.Boundaryless]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {D : Type*} [Category D] [IsGroupoid D] [TopologicalSpace D] [ChartedSpace H D]
  [IsManifold I ∞ D] [TopologicalSpace (Quiver.Total D)] [ChartedSpace K (Quiver.Total D)]
  [IsManifold J ∞ (Quiver.Total D)] [IsProperEtaleGroupoid I J D]

include J in
omit [FiniteDimensional ℝ E'] [I'.Boundaryless] in
/-- For a local diffeomorphism `f` into a proper étale Lie groupoid, the induced functor of the
pullback along `f` is a local homeomorphism on total arrows. -/
theorem isLocalHomeomorph_mapTotal_inducedFunctor_of_isLocalDiffeomorph {M : Type*}
    [TopologicalSpace M] [ChartedSpace H' M] {f : M → D} (hf : IsLocalDiffeomorph I' I ∞ f) :
    IsLocalHomeomorph (inducedFunctor f).toPrefunctor.mapTotal :=
  isLocalHomeomorph_mapTotal_inducedFunctor hf.isLocalHomeomorph
    (IsProperEtaleGroupoid.isLocalHomeomorph_source I J)
    (IsLieGroupoid.contMDiff_target I J D).continuous

/-- **Pullbacks of proper étale groupoids.** The pullback of a proper étale Lie groupoid along a
smooth local diffeomorphism from a Hausdorff second-countable manifold, with the charts of the
objects of `M` and the arrow charts pulled back along the induced functor, is a proper étale Lie
groupoid. -/
theorem isProperEtaleGroupoid {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
    [IsManifold I' ∞ M] [T2Space M] [SecondCountableTopology M] {f : M → D}
    (hf : IsLocalDiffeomorph I' I ∞ f) :
    let := totalChartedSpace (H' := K) f
      (isLocalHomeomorph_mapTotal_inducedFunctor_of_isLocalDiffeomorph I J hf)
    let : IsManifold J ∞ (Quiver.Total (InducedCategory D f)) := isManifold_total _
    IsProperEtaleGroupoid I' J (InducedCategory D f) := by
  intro _ _
  let := IsLieGroupoid.isTopologicalGroupoid I J D
  let := IsLieGroupoid.secondCountableTopology_arrows (I := I) (J := J) (C := D)
  let := IsProperEtaleGroupoid.t2Space_arrows (I := I) (J := J) (C := D)
  let := isTopologicalGroupoid (D := D) hf.isLocalHomeomorph.continuous
  -- `hf` is passed for the object map: `(inducedFunctor f).obj` is `f` by definition
  -- (Mathlib's `CategoryTheory.inducedFunctor_obj`).
  exact (inducedFunctor f).isProperEtaleGroupoid_of_isLocalDiffeomorph (I := I) (J := J) hf
    (isLocalDiffeomorph_mapTotal_inducedFunctor J ∞
      (isLocalHomeomorph_mapTotal_inducedFunctor_of_isLocalDiffeomorph I J hf))
    (isProperMap_source_target hf.isLocalHomeomorph.continuous
      (IsProperEtaleGroupoid.isProperMap_source_target (I := I) (J := J)))

/-- **The groupoid presented by open sets of objects.** For a countable family `U` of open sets of
objects of a proper étale Lie groupoid `D`, the pullback along the disjoint union of the inclusions
`Σ i, U i → D` is a proper étale Lie groupoid. -/
theorem isProperEtaleGroupoid_sigma {ι : Type*} [Countable ι] (U : ι → Opens D) :
    let := totalChartedSpace (H' := K) (fun x : Σ i, U i ↦ (x.2 : D))
      (isLocalHomeomorph_mapTotal_inducedFunctor_of_isLocalDiffeomorph I J
        (isLocalDiffeomorph_sigma_subtype_val U))
    let : IsManifold J ∞ (Quiver.Total (InducedCategory D fun x : Σ i, U i ↦ (x.2 : D))) :=
      isManifold_total _
    IsProperEtaleGroupoid I J (InducedCategory D fun x : Σ i, U i ↦ (x.2 : D)) :=
  have := IsLieGroupoid.t2Space_objects (I := I) (J := J) (C := D)
  have := IsLieGroupoid.secondCountableTopology_objects I J D
  isProperEtaleGroupoid I J (isLocalDiffeomorph_sigma_subtype_val U)

end CategoryTheory.InducedCategory
