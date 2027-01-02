/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

import TauCeti.Geometry.Manifold.Boundary.Interior.Approach
import TauCeti.Topology.Homeomorph.DenseExtension
import TauCeti.Topology.Homeomorph.Quotient.Complement

/-!
# Lifting homeomorphisms through manifold boundary quotients

`ContinuousMap.existsUnique_homeomorph_lift_of_surjective_of_preserves_boundary_image`
lifts a homeomorphism between the bases of two continuous surjections from compact Hausdorff
charted spaces with models with corners. The source base is Hausdorff, and the homeomorphism
makes the target base Hausdorff as well. Each surjection has singleton fibers through interior
points and totally disconnected fibers over the image of the intrinsic boundary. A base
homeomorphism carrying one boundary image onto the other has a unique lift.

In the proper-arc application the quotient identifies the two sides of the cut, with finite and
hence totally disconnected fibers. A homeomorphism fixing the boundary and the arc preserves
their union, the image of the cut boundary. This is a lifting step in the boundary-relative
induction of [Epstein, *Curves on 2-manifolds and isotopies*, Theorem 6.3, pp. 100–101][epstein].
The full surface argument also constructs the cut and assembles the relative isotopy.

`Topology.IsQuotientMap.exists_homeomorph_lift_compl_of_singleton_fibers` lifts the base
homeomorphism to the intrinsic interiors. Local compactness gives closed boundaries and dense
interiors. The preconnected approach regions at boundary points from
`ModelWithCorners.isPreconnectedApproachAt_interior_of_locallyCompactSpace` allow
`Homeomorph.exists_extend_of_totallyDisconnected_fibers` to extend the interior homeomorphism.
Singleton target fibers force lifts to agree on the dense source interior. `Continuous.ext_on`
gives uniqueness.

The shared extension criterion abstracts the argument for uniqueness of compactification in
`TauCeti.TopBranchedCover.extend`, which extends maps of unbranched parts, and
`TauCeti.TopBranchedCover.Iso.ofRestrict`, which extends both directions of a homeomorphism.

[epstein]: https://doi.org/10.1007/BF02392203
-/

public section

open Set Topology

universe u v w z t u' v' w' z' t'

namespace ContinuousMap

/-- Let `q` and `q'` be continuous surjections from compact Hausdorff charted spaces with models
with corners `I` and `I'`, and suppose the codomain of `q` is Hausdorff. Suppose each map has
totally disconnected fibers over the image of the intrinsic boundary and singleton fibers through
points of the intrinsic interior. A homeomorphism carrying the boundary image of `q` onto that of
`q'` lifts uniquely to a homeomorphism between their domains. -/
theorem existsUnique_homeomorph_lift_of_surjective_of_preserves_boundary_image
    {𝕜 : Type u} [NontriviallyNormedField 𝕜] {𝕜' : Type u'} [NontriviallyNormedField 𝕜']
    {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {E' : Type v'} [NormedAddCommGroup E'] [NormedSpace 𝕜' E']
    {H : Type w} {H' : Type w'} [TopologicalSpace H] [TopologicalSpace H']
    {X : Type z} {Y : Type t} {X' : Type z'} {Y' : Type t'}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    [ChartedSpace H X] [ChartedSpace H' X'] [CompactSpace X] [CompactSpace X']
    [T2Space X] [T2Space Y] [T2Space X']
    (q : C(X, Y)) (q' : C(X', Y')) (I : ModelWithCorners 𝕜 E H) (I' : ModelWithCorners 𝕜' E' H')
    (hq : Function.Surjective q) (hq' : Function.Surjective q') (f : Y ≃ₜ Y')
    (hFiber : ∀ y ∈ q '' I.boundary X, IsTotallyDisconnected (q ⁻¹' {y}))
    (hFiber' : ∀ y ∈ q' '' I'.boundary X', IsTotallyDisconnected (q' ⁻¹' {y}))
    (hInterior : ∀ x ∈ I.interior X, ∀ y, q y = q x → y = x)
    (hInterior' : ∀ x ∈ I'.interior X', ∀ y, q' y = q' x → y = x)
    (hImage : f '' (q '' I.boundary X) = q' '' I'.boundary X') :
    ∃! F : X ≃ₜ X', ∀ x, q' (F x) = f (q x) := by
  let : T2Space Y' := f.t2Space
  have hclosed := q.continuous.isClosedMap _ (I.isClosed_boundary_of_locallyCompactSpace X)
  have hquotient : IsQuotientMap q := .of_surjective_continuous hq q.continuous
  have hquotient' : IsQuotientMap q' := .of_surjective_continuous hq' q'.continuous
  obtain ⟨e, he⟩ :
      ∃ e : I.interior X ≃ₜ I'.interior X', ∀ x, q' (e x).val = f (q x.val) := by
    rw [← I.compl_boundary, ← I'.compl_boundary]
    exact hquotient.exists_homeomorph_lift_compl_of_singleton_fibers hquotient' hclosed
      (by simpa only [I.compl_boundary] using hInterior)
      (by simpa only [I'.compl_boundary] using hInterior') f hImage
  have hCompFiber (y : Y') (hy : y ∈ q' '' (I'.interior X')ᶜ) :
      IsTotallyDisconnected ((f ∘ q) ⁻¹' {y}) := by
    rw [I'.compl_interior, ← hImage, f.image_eq_preimage_symm] at hy
    rw [preimage_comp, ← f.image_symm, image_singleton]
    exact hFiber (f.symm y) hy
  have hTargetFiber (y : Y') (hy : y ∈ (f ∘ q) '' (I.interior X)ᶜ) :
      IsTotallyDisconnected (q' ⁻¹' {y}) := by
    rw [image_comp, I.compl_interior, hImage] at hy
    exact hFiber' y hy
  have hdense := I.dense_interior_of_locallyCompactSpace X
  obtain ⟨F, hFOn, hF⟩ := e.exists_extend_of_totallyDisconnected_fibers
    hdense (I'.dense_interior_of_locallyCompactSpace X') (f.continuous.comp q.continuous)
    q'.continuous hCompFiber hTargetFiber he
    (fun _ hx ↦ I.isPreconnectedApproachAt_interior_of_locallyCompactSpace hx)
    (fun _ hx ↦ I'.isPreconnectedApproachAt_interior_of_locallyCompactSpace hx)
  refine ⟨F, fun x ↦ by simpa only [Function.comp_apply] using congrFun hF x,
    fun G hG ↦ Homeomorph.ext <|
      congrFun (Continuous.ext_on hdense G.continuous F.continuous ?_)⟩
  intro x hx
  rw [hFOn ⟨x, hx⟩]
  exact hInterior' _ (e ⟨x, hx⟩).property _ ((hG x).trans (he ⟨x, hx⟩).symm)

end ContinuousMap
