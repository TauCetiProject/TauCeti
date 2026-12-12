/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.ClosedBall.Smooth
public import TauCeti.Geometry.Manifold.Boundary.Collar.Sigma
public import TauCeti.Geometry.Manifold.Diffeomorph.Sigma
public import TauCeti.Geometry.Manifold.Gluing.Boundary.Diffeomorph
public import TauCeti.Geometry.Manifold.Instances.ClosedBall.Boundary
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph

/-!
# Attaching smooth ball caps

A manifold whose boundary is parametrized by a disjoint family of unit spheres
is capped by attaching the corresponding closed unit balls. Its original interior
is unchanged as an open smooth submanifold. Each ball has a smooth embedding,
and the boundary parameter in the given sphere family specifies the point of
attachment.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §13.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Function Manifold Metric Set Topology
open scoped ContDiff Manifold

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace

namespace CapAttachment

universe u

variable {n : ℕ} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = n + 1)] {ι M : Type u}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

private def sphereBoundary :
    sphere (0 : E) 1 ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ ↥((𝓡∂ (n + 1)).boundary (closedBall (0 : E) 1)) where
  toEquiv := (sphereDiffeomorphBoundaryClosedBall (n := n) (E := E)).toEquiv
  contMDiff_toFun :=
    (sphereDiffeomorphBoundaryClosedBall (n := n) (E := E)).contMDiff.of_le (by simp)
  contMDiff_invFun :=
    (sphereDiffeomorphBoundaryClosedBall (n := n) (E := E)).symm.contMDiff.of_le (by simp)

/-- The parametrization of the retained boundary specifies the boundary identification
with the disjoint union of cap balls. -/
def boundaryIdentification
    (p : (Σ _ : ι, ↥(sphere (0 : E) 1)) ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ ↥((𝓡∂ (n + 1)).boundary M)) :
    ↥((𝓡∂ (n + 1)).boundary M) ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯
      ↥((𝓡∂ (n + 1)).boundary (Σ _ : ι, ↥(closedBall (0 : E) 1))) :=
  p.symm.trans ((Diffeomorph.sigmaCongrRight (fun _ : ι ↦ sphereBoundary (n := n) (E := E))).trans
    (boundarySigmaDiffeomorph (fun _ : ι ↦ ↥(closedBall (0 : E) 1))))

variable (p : (Σ _ : ι, ↥(sphere (0 : E) 1)) ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ ↥((𝓡∂ (n + 1)).boundary M))

/-- Identify a parametrized point with the same point of its labelled cap boundary. -/
theorem boundaryIdentification_apply (i : ι) (x : sphere (0 : E) 1) :
    (boundaryIdentification p (p ⟨i, x⟩)).val =
      ⟨i, ⟨x.val, sphere_subset_closedBall x.property⟩⟩ := by
  simp only [boundaryIdentification, Diffeomorph.coe_trans, Function.comp_apply,
    Diffeomorph.symm_apply_apply, Diffeomorph.sigmaCongrRight_apply,
    coe_boundarySigmaDiffeomorph]
  exact congrArg (Sigma.mk i) (Subtype.ext (sphereDiffeomorphBoundaryClosedBall_apply_coe x))

/-- The cap family carries the disjoint union of the standard radial collars. -/
def capCollar : SmoothCollar n ∞ (Σ _ : ι, ↥(closedBall (0 : E) 1)) :=
  SmoothCollar.sigma fun _ : ι ↦ SmoothCollar.closedBall (E := E) n ∞

/-- The space obtained by attaching the closed balls to the retained manifold. -/
abbrev Capped
    (p : (Σ _ : ι, ↥(sphere (0 : E) 1)) ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ ↥((𝓡∂ (n + 1)).boundary M)) : TopCat :=
  BoundaryPushout (boundaryIdentification p).toHomeomorph

private def capsInclusion : (Σ _ : ι, ↥(closedBall (0 : E) 1)) → Capped p :=
  pushout.inr (BoundaryPushout.seamInl (n := n) M)
    (BoundaryPushout.seamInr (boundaryIdentification p).toHomeomorph)

/-- Inclusion of the retained piece into the capped space. -/
def retainedInclusion (x : M) : Capped p :=
  pushout.inl (BoundaryPushout.seamInl (n := n) M)
    (BoundaryPushout.seamInr (boundaryIdentification p).toHomeomorph) x

/-- Inclusion of the closed ball at the specified label. -/
def capInclusion (i : ι) (x : closedBall (0 : E) 1) : Capped p :=
  capsInclusion p ⟨i, x⟩

/-- The two inclusions agree at the prescribed points of the attaching sphere. -/
theorem retainedInclusion_boundary (i : ι) (x : sphere (0 : E) 1) :
    retainedInclusion p (p ⟨i, x⟩).val =
      capInclusion p i ⟨x.val, sphere_subset_closedBall x.property⟩ := by
  rw [retainedInclusion,
    BoundaryPushout.inl_boundary_eq_inr (boundaryIdentification p).toHomeomorph]
  exact congrArg (capsInclusion p) (boundaryIdentification_apply p i x)

/-- Each closed cap embeds as a closed subset of the capped space. -/
theorem isClosedEmbedding_capInclusion (i : ι) : IsClosedEmbedding (capInclusion p i) :=
  (BoundaryPushout.isClosedEmbedding_inr (boundaryIdentification p).toHomeomorph).comp
    IsClosedEmbedding.sigmaMk

/-- The closed cap images are pairwise disjoint, including at their boundaries. -/
theorem pairwise_disjoint_range_capInclusion :
    Pairwise fun i j ↦ Disjoint (range (capInclusion p i)) (range (capInclusion p j)) := by
  intro i j hij
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨x, rfl⟩ ⟨y, h⟩
  have hh := (BoundaryPushout.isClosedEmbedding_inr
    (boundaryIdentification p).toHomeomorph).injective h
  exact hij (congrArg Sigma.fst hh).symm

/-- Away from the cap images, the capped space is the image of the retained interior. -/
theorem image_retainedInclusion_interior :
    retainedInclusion p '' (𝓡∂ (n + 1)).interior M = (⋃ i, range (capInclusion p i))ᶜ := by
  have h : range (capsInclusion p) = ⋃ i, range (capInclusion p i) := by
    ext z
    constructor
    · rintro ⟨⟨i, x⟩, rfl⟩
      exact mem_iUnion.2 ⟨i, x, rfl⟩
    · intro hz
      obtain ⟨i, x, rfl⟩ := mem_iUnion.1 hz
      exact ⟨⟨i, x⟩, rfl⟩
  rw [← h]
  exact BoundaryPushout.image_inl_interior (boundaryIdentification p).toHomeomorph

/-- A point of one cap lies in the retained piece exactly on that cap's attaching sphere. -/
theorem capInclusion_mem_range_retainedInclusion_iff (i : ι) (x : closedBall (0 : E) 1) :
    capInclusion p i x ∈ range (retainedInclusion p) ↔ (x : E) ∈ sphere (0 : E) 1 := by
  constructor
  · intro hx
    let z := capInclusion p i x
    have hz : z ∈ range (retainedInclusion p) ∩ range (capsInclusion p) :=
      ⟨hx, ⟨⟨i, x⟩, rfl⟩⟩
    have hz' := (Set.ext_iff.mp
      (BoundaryPushout.range_inl_inter_range_inr (boundaryIdentification p).toHomeomorph) z).mp hz
    obtain ⟨q, hq⟩ := hz'
    obtain ⟨⟨j, y⟩, rfl⟩ := p.surjective q
    have heq := (retainedInclusion_boundary p j y).symm.trans hq
    have hxy := (BoundaryPushout.isClosedEmbedding_inr
      (boundaryIdentification p).toHomeomorph).injective heq
    exact (congrArg (fun q : Σ _ : ι, ↥(closedBall (0 : E) 1) ↦ (q.2 : E)) hxy) ▸ y.property
  · intro hx
    exact ⟨(p ⟨i, ⟨x.val, hx⟩⟩).val, retainedInclusion_boundary p i ⟨x.val, hx⟩⟩

variable [IsManifold (𝓡∂ (n + 1)) ∞ M] (c : SmoothCollar n ∞ M)

/-- The smooth atlas of the attached space, using the specified retained collar. -/
@[instance_reducible]
def chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) (Capped p) :=
  BoundaryPushout.chartedSpace c (capCollar (ι := ι) (E := E)) (boundaryIdentification p)

/-- The attached space is a smooth manifold without boundary. -/
theorem isManifold :
    letI := chartedSpace p c
    IsManifold (𝓡 (n + 1)) ∞ (Capped p) :=
  BoundaryPushout.isManifold c (capCollar (ι := ι) (E := E)) (boundaryIdentification p)

/-- Each cap inclusion is a smooth embedding. -/
theorem isSmoothEmbedding_capInclusion (i : ι) :
    letI := chartedSpace p c
    IsSmoothEmbedding (𝓡∂ (n + 1)) (𝓡 (n + 1)) ∞ (capInclusion p i) := by
  let := chartedSpace p c
  exact isSmoothEmbedding_comp_isLocalDiffeomorph (isLocalDiffeomorph_sigmaMk i)
    IsOpenEmbedding.sigmaMk.isEmbedding
    (BoundaryPushout.isSmoothEmbedding_inr c (capCollar (ι := ι) (E := E))
      (boundaryIdentification p) (by simp))

/-- The retained interior includes as a local diffeomorphism. -/
theorem isLocalDiffeomorph_retainedInclusion_interior :
    letI := chartedSpace p c
    IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) ∞
      (((𝓡∂ (n + 1)).interior M).domRestrict (retainedInclusion p)) :=
  BoundaryPushout.isLocalDiffeomorph_inl_interior c (capCollar (ι := ι) (E := E))
    (boundaryIdentification p)

end CapAttachment

end TauCeti
