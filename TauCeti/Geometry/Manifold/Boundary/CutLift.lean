/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

import TauCeti.Geometry.Manifold.Boundary.Interior.Approach
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Topology.Homeomorph.DenseExtension
import TauCeti.Topology.Homeomorph.Quotient.Complement

/-!
# Lifting homeomorphisms through manifold boundary quotients

`ContinuousMap.existsUnique_homeomorph_lift_of_surjective_of_preserves_boundary_image`
lifts a homeomorphism through a continuous surjection from a compact Hausdorff charted space
with a model with corners over a nontrivially normed field to a Hausdorff space. This surjection
is a closed quotient map. It must have singleton fibers through interior points and totally
disconnected fibers over the image of the intrinsic boundary, and the base
homeomorphism must preserve that image. These conditions give a unique lift.

In the proper-arc application the quotient identifies the two sides of the cut, with finite and
hence totally disconnected fibers. A homeomorphism fixing the boundary and the arc preserves
their union, the image of the cut boundary. This is a lifting step in the boundary-relative
induction of [Epstein, *Curves on 2-manifolds and isotopies*, Theorem 6.3, pp. 100–101][epstein].
The full surface argument also constructs the cut and assembles the relative isotopy.

`Topology.IsQuotientMap.exists_homeomorph_lift_compl_of_singleton_fibers` lifts the base
homeomorphism to the complement of the intrinsic boundary, which is the intrinsic interior.
If the intrinsic boundary is nonempty, the model field satisfies `IsRCLikeNormedField` by
`ModelWithCorners.range_eq_univ_of_not_isRCLikeNormedField`. Compactness then gives finite
dimension by `FiniteDimensional.of_locallyCompact_manifold`. The real normed-space structure gives
`ModelWithCorners.locallyPathConnectedSpace` and the approach regions from
`ModelWithCorners.isPreconnectedApproachAt_interior_of_finiteDimensional`. These regions allow
`Homeomorph.exists_extend_of_totallyDisconnected_fibers` to extend the interior homeomorphism. Each
value of the lift at an interior point belongs to a singleton quotient fiber, which forces
agreement of lifts on the dense interior. `Continuous.ext_on` gives uniqueness.

The shared extension criterion abstracts the argument for uniqueness of compactification in
`TauCeti.TopBranchedCover.extend`, which extends maps of unbranched parts, and
`TauCeti.TopBranchedCover.Iso.ofRestrict`, which extends both directions of a homeomorphism.

[epstein]: https://doi.org/10.1007/BF02392203
-/

public section

open Set Topology

universe u v w z t

/-- A compact Hausdorff charted space has closed intrinsic boundary and preconnected approach
to its dense interior at boundary points. -/
private theorem isClosed_boundary_dense_interior_and_approach_of_compact
    {𝕜 : Type u} [NontriviallyNormedField 𝕜] {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type w} [TopologicalSpace H] {X : Type z} [TopologicalSpace X] [ChartedSpace H X]
    [CompactSpace X] [T2Space X] (I : ModelWithCorners 𝕜 E H) :
    IsClosed (I.boundary X) ∧ Dense (I.interior X) ∧
      (∀ x ∉ I.interior X, TauCeti.IsPreconnectedApproachAt (I.interior X) x) := by
  by_cases hB : (I.boundary X).Nonempty
  · obtain ⟨x, hx⟩ := hB
    have : Nonempty X := ⟨x⟩
    have : IsRCLikeNormedField 𝕜 := by
      by_contra h𝕜
      let : I.Boundaryless := ⟨I.range_eq_univ_of_not_isRCLikeNormedField h𝕜⟩
      simp only [ModelWithCorners.Boundaryless.boundary_eq_empty, mem_empty_iff_false] at hx
    let := IsRCLikeNormedField.rclike 𝕜
    have : FiniteDimensional 𝕜 E := FiniteDimensional.of_locallyCompact_manifold X I
    let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    let : LocallyPathConnectedSpace H := I.locallyPathConnectedSpace
    exact ⟨I.isClosed_boundary_of_finiteDimensional X, I.dense_interior_of_finiteDimensional,
      fun x _ ↦ I.isPreconnectedApproachAt_interior_of_finiteDimensional x⟩
  · have hb := not_nonempty_iff_eq_empty.mp hB
    have : BoundarylessManifold I X := ModelWithCorners.Boundaryless.of_boundary_eq_empty hb
    rw [hb, I.interior_eq_univ]
    exact ⟨isClosed_empty, dense_univ, fun x hx ↦ (hx (mem_univ x)).elim⟩

namespace ContinuousMap

/-- Let `q` be a continuous surjection from a compact Hausdorff charted space with a model with
corners `I` over a nontrivially normed field to a Hausdorff space. Suppose the fibers over
`q '' I.boundary X` are totally disconnected and the fiber through every point of `I.interior X`
is a singleton. Then a homeomorphism preserving `q '' I.boundary X` lifts uniquely through `q`. -/
theorem existsUnique_homeomorph_lift_of_surjective_of_preserves_boundary_image
    {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type w} [TopologicalSpace H] {X : Type z} {Y : Type t}
    [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace H X] [CompactSpace X]
    [T2Space X] [T2Space Y] (q : C(X, Y)) (I : ModelWithCorners 𝕜 E H)
    (hq : Function.Surjective q) (f : Y ≃ₜ Y)
    (hFiber : ∀ y ∈ q '' I.boundary X, IsTotallyDisconnected (q ⁻¹' {y}))
    (hInterior : ∀ x ∈ I.interior X, ∀ y, q y = q x → y = x)
    (hpreserve : f '' (q '' I.boundary X) = q '' I.boundary X) :
    ∃! F : X ≃ₜ X, ∀ x, q (F x) = f (q x) := by
  obtain ⟨hBoundaryClosed, hdense, hApproach⟩ :=
    isClosed_boundary_dense_interior_and_approach_of_compact (X := X) I
  set B := q '' I.boundary X
  have hclosed : IsClosed B := q.continuous.isClosedMap _ hBoundaryClosed
  have hCompl : ∀ x ∈ (I.boundary X)ᶜ, ∀ y, q y = q x → y = x := by
    rwa [I.compl_boundary]
  have hquotient : IsQuotientMap q := .of_surjective_continuous hq q.continuous
  obtain ⟨e, he⟩ : ∃ e : I.interior X ≃ₜ I.interior X, ∀ x, q (e x).val = f (q x.val) := by
    rw [← I.compl_boundary]
    exact hquotient.exists_homeomorph_lift_compl_of_singleton_fibers hclosed hCompl f hpreserve
  have hFiberComp (y : Y) (hy : y ∈ B) : IsTotallyDisconnected ((f ∘ q) ⁻¹' {y}) := by
    have hy' : y ∈ f.symm ⁻¹' B := by
      rwa [← f.image_eq_preimage_symm, hpreserve]
    rw [preimage_comp, ← f.image_symm, image_singleton]
    exact hFiber (f.symm y) hy'
  have hBoundaryImage : q '' (I.interior X)ᶜ = B := by rw [I.compl_interior]
  have hCompBoundaryImage : (f ∘ q) '' (I.interior X)ᶜ = B := by
    rw [image_comp, hBoundaryImage, hpreserve]
  obtain ⟨F, hInteriorF, hF⟩ := e.exists_extend_of_totallyDisconnected_fibers hdense hdense
    (f.continuous.comp q.continuous) q.continuous
    (fun y hy ↦ hFiberComp y (hBoundaryImage ▸ hy))
    (fun y hy ↦ hFiber y (hCompBoundaryImage ▸ hy : y ∈ B)) he hApproach hApproach
  have hLift (x : X) : q (F x) = f (q x) := by
    simpa only [Function.comp_apply] using congrFun hF x
  refine ⟨F, hLift, fun G hG ↦ Homeomorph.ext <|
    congrFun (Continuous.ext_on hdense G.continuous F.continuous ?_)⟩
  intro x hx
  have hFx : F x ∈ I.interior X := by
    rw [hInteriorF (⟨x, hx⟩ : I.interior X)]
    exact (e ⟨x, hx⟩).property
  exact hInterior (F x) hFx (G x) ((hG x).trans (hLift x).symm)

end ContinuousMap
