/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

import TauCeti.Geometry.Manifold.Boundary.Interior.Approach
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Topology.Homeomorph.Congr
import TauCeti.Topology.Homeomorph.DenseExtension
import TauCeti.Topology.Homeomorph.PreservingSet
import TauCeti.Topology.Homeomorph.Quotient.Complement
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# Lifting homeomorphisms through manifold boundary quotients

`ContinuousMap.existsUnique_homeomorph_lift_of_surjective_of_preserves_boundary_image`
lifts a homeomorphism through a continuous surjection from a compact Hausdorff charted space
with a finite-dimensional real or complex model with corners to a Hausdorff space. This
surjection is a closed quotient map. It must have singleton fibers through interior points and
totally disconnected fibers over the image of the intrinsic boundary, and the base
homeomorphism must preserve that image. These conditions give a unique lift.

In the proper-arc application the quotient identifies the two sides of the cut, with finite and
hence totally disconnected fibers. A homeomorphism fixing the boundary and the arc preserves
their union, the image of the cut boundary. This is a lifting step in the boundary-relative
induction of [Epstein, *Curves on 2-manifolds and isotopies*, Theorem 6.3, pp. 100–101][epstein].
The full surface argument also constructs the cut and assembles the relative isotopy.

`Topology.IsQuotientMap.exists_homeomorph_compl_image_of_singleton_fibers` identifies the
intrinsic interior with the complement of the boundary image. `Homeomorph.homeoCongr` transports
`TauCeti.restrictComplHomeomorph` to a homeomorphism of the intrinsic interior. The approach
regions from `ModelWithCorners.isPreconnectedApproachAt_interior_of_finiteDimensional` use
`ModelWithCorners.locallyPathConnectedSpace` after equipping the model vector space with its real
normed-space structure. These regions allow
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

namespace ContinuousMap

/-- Let `q` be a continuous surjection from a compact Hausdorff charted space with a
finite-dimensional real or complex model with corners `I` to a Hausdorff space. Suppose
the fibers over `q '' I.boundary X` are totally disconnected and the fiber through every point
of `I.interior X` is a singleton. Then a homeomorphism preserving `q '' I.boundary X` lifts
uniquely through `q`. -/
theorem existsUnique_homeomorph_lift_of_surjective_of_preserves_boundary_image
    {𝕜 : Type u} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {H : Type w} [TopologicalSpace H] {X : Type z} {Y : Type t}
    [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace H X] [CompactSpace X]
    [T2Space X] [T2Space Y] (q : C(X, Y)) (I : ModelWithCorners 𝕜 E H)
    (hq : Function.Surjective q) (f : Y ≃ₜ Y)
    (hFiber : ∀ y ∈ q '' I.boundary X, IsTotallyDisconnected (q ⁻¹' {y}))
    (hInterior : ∀ x ∈ I.interior X, ∀ y, q y = q x → y = x)
    (hpreserve : f '' (q '' I.boundary X) = q '' I.boundary X) :
    ∃! F : X ≃ₜ X, ∀ x, q (F x) = f (q x) := by
  let B := q '' I.boundary X
  change f '' B = B at hpreserve
  have hclosed : IsClosed B :=
    q.continuous.isClosedMap _ (I.isClosed_boundary_of_finiteDimensional X)
  have hExterior (x : X) (hx : x ∈ (I.boundary X)ᶜ) : ∀ y, q y = q x → y = x :=
    hInterior x (by simpa only [ModelWithCorners.compl_boundary] using hx)
  have hquotient : IsQuotientMap q := .of_surjective_continuous hq q.continuous
  obtain ⟨c₀, hc₀⟩ :=
    hquotient.exists_homeomorph_compl_image_of_singleton_fibers hclosed hExterior
  let i : I.interior X ≃ₜ ↥((I.boundary X)ᶜ) :=
    Homeomorph.setCongr (I.compl_boundary (M := X)).symm
  let c : I.interior X ≃ₜ ↥(Bᶜ) := i.trans c₀
  have hc (x : I.interior X) : (c x).val = q x.val := by
    simpa only [c, i, Homeomorph.trans_apply, Homeomorph.setCongr_apply] using hc₀ (i x)
  let fB : TauCeti.homeomorphPreservingSet B :=
    ⟨f, TauCeti.mem_homeomorphPreservingSet.2 hpreserve⟩
  let fV := TauCeti.restrictComplHomeomorph B fB
  let e := c.symm.homeoCongr fV
  have he (x : I.interior X) : q (e x).val = f (q x.val) := calc
    q (e x).val = (c (e x)).val := (hc (e x)).symm
    _ = (fV (c x)).val := by
      simp only [e, Homeomorph.homeoCongr_apply_apply, Homeomorph.symm_symm,
        Homeomorph.apply_symm_apply]
    _ = f (c x).val := TauCeti.coe_restrictComplHomeomorph_apply fB (c x)
    _ = f (q x.val) := congrArg f (hc x)
  have hFiberComp (y : Y) (hy : y ∈ B) : IsTotallyDisconnected ((f ∘ q) ⁻¹' {y}) := by
    have hy' : y ∈ f.symm ⁻¹' B := by
      rwa [← f.image_eq_preimage_symm, hpreserve]
    rw [preimage_comp, ← f.image_symm, image_singleton]
    exact hFiber (f.symm y) hy'
  have hBoundaryImage : q '' (I.interior X)ᶜ = B := by rw [I.compl_interior]
  have hCompBoundaryImage : (f ∘ q) '' (I.interior X)ᶜ = B := by
    rw [image_comp, hBoundaryImage, hpreserve]
  let _ := IsRCLikeNormedField.rclike 𝕜
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  let : LocallyPathConnectedSpace H := I.locallyPathConnectedSpace
  have hdense : Dense (I.interior X) := I.dense_interior_of_finiteDimensional
  have hApproach (x : X) (_ : x ∉ I.interior X) :
      TauCeti.IsPreconnectedApproachAt (I.interior X) x :=
    I.isPreconnectedApproachAt_interior_of_finiteDimensional x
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
