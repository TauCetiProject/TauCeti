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

/-- **Pullbacks of proper étale groupoids.** The pullback of a proper étale Lie groupoid along a
smooth local diffeomorphism from a Hausdorff second-countable manifold, with the charts of the
objects of `M` and the arrow charts pulled back along the induced functor, is a proper étale Lie
groupoid. -/
theorem isProperEtaleGroupoid {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
    [IsManifold I' ∞ M] [T2Space M] [SecondCountableTopology M] {f : M → D}
    (hf : IsLocalDiffeomorph I' I ∞ f) :
    let := totalChartedSpace (H' := K) f (isLocalHomeomorph_mapTotal_inducedFunctor
      hf.isLocalHomeomorph (IsProperEtaleGroupoid.isLocalHomeomorph_source I J)
      (IsLieGroupoid.contMDiff_target I J D).continuous)
    let : IsManifold J ∞ (Quiver.Total (InducedCategory D f)) := isManifold_total _
    IsProperEtaleGroupoid I' J (InducedCategory D f) := by
  intro _ _
  let := IsLieGroupoid.isTopologicalGroupoid I J D
  let := IsLieGroupoid.secondCountableTopology_arrows (I := I) (J := J) (C := D)
  let := IsProperEtaleGroupoid.t2Space_arrows (I := I) (J := J) (C := D)
  let := isTopologicalGroupoid (D := D) hf.isLocalHomeomorph.continuous
  have hF := isLocalDiffeomorph_mapTotal_inducedFunctor J ∞
    (isLocalHomeomorph_mapTotal_inducedFunctor hf.isLocalHomeomorph
      (IsProperEtaleGroupoid.isLocalHomeomorph_source I J)
      (IsLieGroupoid.contMDiff_target I J D).continuous)
  have hs := IsProperEtaleGroupoid.isLocalDiffeomorph_source (I := I) (J := J) (C := D)
  have ht := IsProperEtaleGroupoid.isLocalDiffeomorph_target (I := I) (J := J) (C := D)
  refine IsProperEtaleGroupoid.of_isTopologicalGroupoid ?_ ?_
    (isProperMap_source_target hf.isLocalHomeomorph.continuous
      (IsProperEtaleGroupoid.isProperMap_source_target (I := I) (J := J)))
  -- Followed by `f`, source and target are those of `D` after the induced functor.
  · have h : Quiver.Total.left ∘ (inducedFunctor f).toPrefunctor.mapTotal =
        f ∘ (Quiver.Total.left : Quiver.Total (InducedCategory D f) → InducedCategory D f) :=
      funext (Prefunctor.mapTotal_left (inducedFunctor f).toPrefunctor)
    intro a
    have hc := (hF a).comp (hg := hs _)
    rw [h] at hc
    exact hc.of_comp_left (hf a.left) (continuous_source f).continuousAt
  · have h : Quiver.Total.right ∘ (inducedFunctor f).toPrefunctor.mapTotal =
        f ∘ (Quiver.Total.right : Quiver.Total (InducedCategory D f) → InducedCategory D f) :=
      funext (Prefunctor.mapTotal_right (inducedFunctor f).toPrefunctor)
    intro a
    have hc := (hF a).comp (hg := ht _)
    rw [h] at hc
    exact hc.of_comp_left (hf a.right) (continuous_target f).continuousAt

/-- **The groupoid presented by open sets of objects.** For a countable family `U` of open sets of
objects of a proper étale Lie groupoid `D`, the pullback along the disjoint union of the inclusions
`Σ i, U i → D` is a proper étale Lie groupoid. -/
theorem isProperEtaleGroupoid_sigma {ι : Type*} [Countable ι] (U : ι → Opens D) :
    let := totalChartedSpace (H' := K) (fun x : Σ i, U i ↦ (x.2 : D))
      (isLocalHomeomorph_mapTotal_inducedFunctor
        ((isLocalDiffeomorph_sigma_iff (n := ∞) (J := I)).2
          fun _ ↦ isLocalDiffeomorph_subtype_val).isLocalHomeomorph
        (IsProperEtaleGroupoid.isLocalHomeomorph_source I J)
        (IsLieGroupoid.contMDiff_target I J D).continuous)
    let : IsManifold J ∞ (Quiver.Total (InducedCategory D fun x : Σ i, U i ↦ (x.2 : D))) :=
      isManifold_total _
    IsProperEtaleGroupoid I J (InducedCategory D fun x : Σ i, U i ↦ (x.2 : D)) :=
  have := IsLieGroupoid.t2Space_objects (I := I) (J := J) (C := D)
  have := IsLieGroupoid.secondCountableTopology_objects I J D
  isProperEtaleGroupoid I J
    ((isLocalDiffeomorph_sigma_iff (I := I)).2 fun _ ↦ isLocalDiffeomorph_subtype_val)

end CategoryTheory.InducedCategory
