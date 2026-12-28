/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Normed.Module.Ball.Opens
public import TauCeti.Geometry.Manifold.Boundary.Collar.ClosedBall.Smooth
public import TauCeti.Geometry.Manifold.Boundary.Collar.Sigma
public import TauCeti.Geometry.Manifold.Boundary.Collar.Transport
public import TauCeti.Geometry.Manifold.Diffeomorph.Sigma
public import TauCeti.Geometry.Manifold.Gluing.Boundary.Basic
public import TauCeti.Geometry.Manifold.Instances.ClosedBall.UnitBall
public import TauCeti.Geometry.Sphere.LinearIsometry
import TauCeti.Topology.Category.TopCat.Pushout
import TauCeti.Geometry.Manifold.Diffeomorph.Regularity
import TauCeti.Geometry.Manifold.Gluing.Boundary.Diffeomorph
import TauCeti.Geometry.Manifold.Boundary.Interior
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

/-!
# Attaching smooth ball caps

A parametrization of the boundary by a disjoint family of unit spheres defines a
topological attachment of the corresponding closed unit balls. Continuous maps on
the pieces that agree at the attaching points descend uniquely to the capped space.
A supplied smooth collar on the retained manifold, together with the standard radial
collars on the balls, defines the atlas used for the smooth embedding results.
The inclusions of the retained piece and each labelled cap are the two pushout legs,
with the cap inclusion restricted to its labelled summand. Every point lies in the
image of at least one of these inclusions.

A comparison of retained manifolds that preserves their collars near the boundary extends across
the caps when it matches the attaching parametrizations by relabelling and linear isometries.
The extended comparison respects inverses, identities and composition. By `diffeomorph_ext`,
its values on the retained piece and each cap determine it.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §13 and Proposition 15.3.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Function Manifold Metric Set Topology
open scoped ContDiff Manifold

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace

namespace CapAttachment

universe u v

variable {n : ℕ} {k : ℕ∞ω} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = n + 1)] {ι M : Type u}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- The parametrization of the retained boundary specifies the boundary identification
with the disjoint union of cap balls. -/
def boundaryIdentification
    (p : (Σ _ : ι, ↥(sphere (0 : E) 1)) ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ ↥((𝓡∂ (n + 1)).boundary M)) :
    ↥((𝓡∂ (n + 1)).boundary M) ≃ₘ^k⟮𝓡 n, 𝓡 n⟯
      ↥((𝓡∂ (n + 1)).boundary (Σ _ : ι, ↥(closedBall (0 : E) 1))) :=
  p.symm.trans ((Diffeomorph.sigmaCongrRight (fun _ : ι ↦
      (sphereDiffeomorphBoundaryClosedBall (n := n) (E := E)).ofLE le_top)).trans
    (boundarySigmaDiffeomorph (fun _ : ι ↦ ↥(closedBall (0 : E) 1))))

variable (p : (Σ _ : ι, ↥(sphere (0 : E) 1)) ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ ↥((𝓡∂ (n + 1)).boundary M))

/-- Identify a parametrized point with the same point of its labelled cap boundary. -/
@[simp]
theorem boundaryIdentification_apply_coe (i : ι) (x : sphere (0 : E) 1) :
    (boundaryIdentification p (p ⟨i, x⟩)).val =
      ⟨i, ⟨x.val, sphere_subset_closedBall x.property⟩⟩ := by
  simp only [boundaryIdentification, Diffeomorph.coe_trans, Function.comp_apply,
    Diffeomorph.symm_apply_apply, Diffeomorph.sigmaCongrRight_apply, Diffeomorph.coe_ofLE,
    coe_boundarySigmaDiffeomorph_mk]
  exact congrArg (Sigma.mk i) (Subtype.ext (sphereDiffeomorphBoundaryClosedBall_apply_coe x))

/-- The cap family carries the disjoint union of the standard radial collars. -/
def capCollar : SmoothCollar n k (Σ _ : ι, ↥(closedBall (0 : E) 1)) :=
  SmoothCollar.sigma fun _ : ι ↦ SmoothCollar.closedBall (E := E) n k

/-- The cap collar agrees with the standard radial collar in each labelled ball. -/
@[simp]
theorem capCollar_apply_mk (i : ι)
    (x : (𝓡∂ (n + 1)).boundary (closedBall (0 : E) 1)) (t : normalIioOpens 1) :
    capCollar (n := n) (k := k) (E := E)
      (boundarySigmaDiffeomorph (k := k) (fun _ : ι ↦ ↥(closedBall (0 : E) 1)) ⟨i, x⟩, t) =
      ⟨i, SmoothCollar.closedBall (E := E) n k (x, t)⟩ := by
  simpa only [capCollar] using
    (SmoothCollar.sigma_apply_mk (fun _ : ι ↦ SmoothCollar.closedBall (E := E) n k) i x t)

/-- The space obtained by attaching the closed balls to the retained manifold. -/
abbrev Capped
    (p : (Σ _ : ι, ↥(sphere (0 : E) 1)) ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ ↥((𝓡∂ (n + 1)).boundary M)) : TopCat :=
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

/-- The retained inclusion is the left leg of the boundary pushout. -/
theorem retainedInclusion_eq_pushout_inl :
    retainedInclusion p = ⇑(pushout.inl (BoundaryPushout.seamInl (n := n) M)
      (BoundaryPushout.seamInr (boundaryIdentification p).toHomeomorph)) := (rfl)

/-- Each cap inclusion is its summand inclusion followed by the right leg of the pushout. -/
theorem capInclusion_eq_pushout_inr_comp (i : ι) :
    capInclusion p i = ⇑(pushout.inr (BoundaryPushout.seamInl (n := n) M)
      (BoundaryPushout.seamInr (boundaryIdentification p).toHomeomorph)) ∘ Sigma.mk i := (rfl)

/-- The two inclusions agree at the prescribed points of the attaching sphere. -/
@[simp]
theorem retainedInclusion_boundary_eq_capInclusion (i : ι) (x : sphere (0 : E) 1) :
    retainedInclusion p (p ⟨i, x⟩).val =
      capInclusion p i ⟨x.val, sphere_subset_closedBall x.property⟩ := by
  rw [retainedInclusion,
    BoundaryPushout.inl_boundary_eq_inr (boundaryIdentification p).toHomeomorph]
  exact congrArg (capsInclusion p) (boundaryIdentification_apply_coe p i x)

section Desc

variable {Y : Type v} [TopologicalSpace Y]
  (f : C(M, Y)) (g : ι → C(closedBall (0 : E) 1, Y))
  (h : ∀ (i : ι) (x : sphere (0 : E) 1),
    f (p ⟨i, x⟩).val = g i ⟨x.val, sphere_subset_closedBall x.property⟩)

include h in
private theorem seam_comp_eq (q : (𝓡∂ (n + 1)).boundary M) :
    f (BoundaryPushout.seamInl (n := n) M q) =
      ContinuousMap.sigma g
        (BoundaryPushout.seamInr (boundaryIdentification p).toHomeomorph q) := by
  obtain ⟨⟨i, x⟩, hi⟩ := p.surjective q
  rw [← hi, BoundaryPushout.seamInl_apply, BoundaryPushout.seamInr_apply,
    Diffeomorph.coe_toHomeomorph]
  simp only [Diffeomorph.coe_toEquiv, boundaryIdentification_apply_coe, ContinuousMap.sigma_apply]
  exact h i x

private theorem isPushout_capped :
    IsPushout (BoundaryPushout.seamInl (n := n) M)
      (BoundaryPushout.seamInr (boundaryIdentification p).toHomeomorph)
      (pushout.inl (BoundaryPushout.seamInl (n := n) M)
        (BoundaryPushout.seamInr (boundaryIdentification p).toHomeomorph))
      (pushout.inr (BoundaryPushout.seamInl (n := n) M)
        (BoundaryPushout.seamInr (boundaryIdentification p).toHomeomorph)) :=
  IsPushout.of_hasPushout (BoundaryPushout.seamInl (n := n) M)
    (BoundaryPushout.seamInr (boundaryIdentification p).toHomeomorph)

/-- Descend continuous maps on the retained manifold and the labelled caps that agree
on the spheres under the prescribed boundary parametrization. -/
def desc : C(Capped p, Y) :=
  (isPushout_capped p).continuousMapDesc f (ContinuousMap.sigma g) (seam_comp_eq p f g h)

/-- The descended map agrees with the given map on the retained manifold. -/
@[simp]
theorem desc_retainedInclusion (x : M) : desc p f g h (retainedInclusion p x) = f x :=
  (isPushout_capped p).continuousMapDesc_inl f (ContinuousMap.sigma g) (seam_comp_eq p f g h) x

/-- The descended map agrees with the given map on each cap. -/
@[simp]
theorem desc_capInclusion (i : ι) (x : closedBall (0 : E) 1) :
    desc p f g h (capInclusion p i x) = g i x := by
  exact (isPushout_capped p).continuousMapDesc_inr f (ContinuousMap.sigma g)
    (seam_comp_eq p f g h) ⟨i, x⟩

/-- A continuous map on the capped space is the descent of its prescribed restrictions
to the retained manifold and the individual caps. -/
theorem desc_unique (F : C(Capped p, Y))
    (hf : ∀ x, F (retainedInclusion p x) = f x)
    (hg : ∀ i x, F (capInclusion p i x) = g i x) :
    F = desc p f g h :=
  (isPushout_capped p).continuousMap_ext
    (fun x ↦ (hf x).trans (desc_retainedInclusion p f g h x).symm)
    (fun ⟨i, x⟩ ↦ (hg i x).trans (desc_capInclusion p f g h i x).symm)

end Desc

/-- Each closed cap embeds as a closed subset of the capped space. -/
theorem isClosedEmbedding_capInclusion (i : ι) : IsClosedEmbedding (capInclusion p i) :=
  (BoundaryPushout.isClosedEmbedding_inr (boundaryIdentification p).toHomeomorph).comp
    IsClosedEmbedding.sigmaMk

/-- The retained manifold embeds as a closed subset of the capped space. -/
theorem isClosedEmbedding_retainedInclusion : IsClosedEmbedding (retainedInclusion p) :=
  BoundaryPushout.isClosedEmbedding_inl (boundaryIdentification p).toHomeomorph

/-- The retained interior embeds as an open subset of the capped space. -/
theorem isOpenEmbedding_retainedInclusion_interior :
    IsOpenEmbedding (((𝓡∂ (n + 1)).interior M).domRestrict (retainedInclusion p)) :=
  BoundaryPushout.isOpenEmbedding_inl_interior (boundaryIdentification p).toHomeomorph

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
  have h : range (capsInclusion p) = ⋃ i, range (capInclusion p i) :=
    Set.range_sigma_eq_iUnion_range (capsInclusion p)
  rw [← h]
  exact BoundaryPushout.image_inl_interior (boundaryIdentification p).toHomeomorph

/-- Every point of the capped space comes from the retained piece or from a labelled cap. -/
theorem exists_retainedInclusion_or_capInclusion (y : Capped p) :
    (∃ x, retainedInclusion p x = y) ∨ ∃ i v, capInclusion p i v = y := by
  obtain ⟨x, hx⟩ | ⟨⟨i, v⟩, hv⟩ :=
    (BoundaryPushout.range_inl_union_range_inr (boundaryIdentification p).toHomeomorph).symm ▸
      mem_univ y
  · exact Or.inl ⟨x, hx⟩
  · exact Or.inr ⟨i, v, hv⟩

/-- A point of the retained piece coincides with a point of a cap exactly when they
are identified by the boundary parametrization. -/
@[simp]
theorem retainedInclusion_eq_capInclusion_iff (y : M) (i : ι) (x : closedBall (0 : E) 1) :
    retainedInclusion p y = capInclusion p i x ↔
      ∃ hx : x.val ∈ sphere (0 : E) 1, y = (p ⟨i, ⟨x.val, hx⟩⟩).val := by
  constructor
  · intro hy
    simp only [retainedInclusion, capInclusion, capsInclusion] at hy
    obtain ⟨hyb, hcap⟩ :=
      (BoundaryPushout.inl_eq_inr_iff (boundaryIdentification p).toHomeomorph).mp hy
    simp only [Diffeomorph.coe_toHomeomorph] at hcap
    have hx := (boundaryIdentification p ⟨y, hyb⟩).property
    rw [hcap, ModelWithCorners.sigmaMk_mem_boundary_iff, boundary_closedBall, mem_preimage] at hx
    have he : (⟨y, hyb⟩ : (𝓡∂ (n + 1)).boundary M) = p ⟨i, ⟨x.val, hx⟩⟩ := by
      apply (boundaryIdentification p).injective
      apply Subtype.ext
      simp only [Diffeomorph.coe_toEquiv]
      rw [hcap, boundaryIdentification_apply_coe]
    exact ⟨hx, congrArg Subtype.val he⟩
  · rintro ⟨hx, rfl⟩
    exact retainedInclusion_boundary_eq_capInclusion p i ⟨x.val, hx⟩

/-- A point of one cap lies in the retained piece exactly on that cap's attaching sphere. -/
@[simp high]
theorem capInclusion_mem_range_retainedInclusion_iff (i : ι) (x : closedBall (0 : E) 1) :
    capInclusion p i x ∈ range (retainedInclusion p) ↔ x.val ∈ sphere (0 : E) 1 := by
  constructor
  · rintro ⟨y, hy⟩
    exact ((retainedInclusion_eq_capInclusion_iff p y i x).1 hy).elim fun hx _ ↦ hx
  · intro hx
    exact ⟨_, retainedInclusion_boundary_eq_capInclusion p i ⟨x.val, hx⟩⟩

private def unitBallToCapInterior (i : ι) (x : unitBallOpens E) :
    (𝓡∂ (n + 1)).interior (Σ _ : ι, ↥(closedBall (0 : E) 1)) :=
  ⟨⟨i, unitBallToClosedBall x⟩, by
    rw [← ModelWithCorners.compl_boundary, mem_compl_iff, ModelWithCorners.sigmaMk_mem_boundary_iff,
      ← ModelWithCorners.compl_interior, mem_compl_iff, not_not]
    exact isInteriorPoint_closedBall_iff.2 (by
      rw [coe_unitBallToClosedBall]
      exact mem_unitBallOpens.1 x.property)⟩

/-- The open unit ball embeds openly into the capped space at its label. -/
theorem isOpenEmbedding_capInclusion_interior (i : ι) :
    IsOpenEmbedding (fun x : unitBallOpens E ↦ capInclusion p i (unitBallToClosedBall x)) := by
  let f := unitBallToCapInterior (n := n) (E := E) i
  have hf : IsOpenEmbedding (Subtype.val ∘ f) :=
    IsOpenEmbedding.sigmaMk.comp isOpenEmbedding_unitBallToClosedBall
  have hu := (𝓡∂ (n + 1)).isOpen_interior_of_finiteDimensional
    (Σ _ : ι, ↥(closedBall (0 : E) 1))
  exact (BoundaryPushout.isOpenEmbedding_inr_interior (boundaryIdentification p).toHomeomorph).comp
    (hu.isOpenEmbedding_subtypeVal.of_comp f hf)

variable [IsManifold (𝓡∂ (n + 1)) k M] (c : SmoothCollar n k M)

/-- The smooth atlas of the attached space, using the specified retained collar. -/
@[instance_reducible]
def chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) (Capped p) :=
  BoundaryPushout.chartedSpace c (capCollar (ι := ι) (E := E)) (boundaryIdentification p)

omit [IsManifold (𝓡∂ (n + 1)) k M] in
/-- The atlas of a capped space is the boundary pushout atlas for its two collars. -/
theorem chartedSpace_def :
    chartedSpace p c = BoundaryPushout.chartedSpace c (capCollar (ι := ι) (E := E))
      (boundaryIdentification p) := (rfl)

/-- The attached space is a smooth manifold without boundary. -/
theorem isManifold :
    letI := chartedSpace p c
    IsManifold (𝓡 (n + 1)) k (Capped p) :=
  BoundaryPushout.isManifold c (capCollar (ι := ι) (E := E)) (boundaryIdentification p)

/-- Each cap inclusion is a smooth embedding. -/
theorem isSmoothEmbedding_capInclusion (hk : 1 ≤ k) (i : ι) :
    letI := chartedSpace p c
    IsSmoothEmbedding (𝓡∂ (n + 1)) (𝓡 (n + 1)) k (capInclusion p i) := by
  let := chartedSpace p c
  exact isSmoothEmbedding_comp_isLocalDiffeomorph (isLocalDiffeomorph_sigmaMk i)
    IsOpenEmbedding.sigmaMk.isEmbedding
    (BoundaryPushout.isSmoothEmbedding_inr c (capCollar (ι := ι) (E := E))
      (boundaryIdentification p) hk)

/-- The retained piece, including the attaching boundary, embeds smoothly into the capped space. -/
theorem isSmoothEmbedding_retainedInclusion (hk : 1 ≤ k) :
    letI := chartedSpace p c
    IsSmoothEmbedding (𝓡∂ (n + 1)) (𝓡 (n + 1)) k (retainedInclusion p) :=
  BoundaryPushout.isSmoothEmbedding_inl c (capCollar (ι := ι) (E := E))
    (boundaryIdentification p) hk

/-- The open unit ball includes into its labelled cap as a local diffeomorphism. -/
theorem isLocalDiffeomorph_capInclusion_interior (i : ι) :
    letI := chartedSpace p c
    IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡 (n + 1)) k
      (fun x : unitBallOpens E ↦ capInclusion p i (unitBallToClosedBall x)) := by
  let := chartedSpace p c
  let f := unitBallToCapInterior (n := n) (E := E) i
  have hf : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡 (n + 1)) k f := by
    intro x
    have h : IsLocalDiffeomorphAt 𝓘(ℝ, E) (𝓡∂ (n + 1)) k (Subtype.val ∘ f) x :=
      ((isLocalDiffeomorph_unitBallToClosedBall (n := n) (E := E)).of_le le_top x).comp
        (hg := isLocalDiffeomorph_sigmaMk (I := 𝓡∂ (n + 1))
          (M := fun _ : ι ↦ ↥(closedBall (0 : E) 1)) i (unitBallToClosedBall x))
    exact h.of_comp_left ((𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior (f x))
      (IsInducing.subtypeVal.continuousAt_iff.2 h.contMDiffAt.continuousAt)
  exact fun x ↦ (hf x).comp (hg := BoundaryPushout.isLocalDiffeomorph_inr_interior c capCollar
    (boundaryIdentification p) (f x))

/-- The retained interior includes as a local diffeomorphism. -/
theorem isLocalDiffeomorph_retainedInclusion_interior :
    letI := chartedSpace p c
    IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) k
      (((𝓡∂ (n + 1)).interior M).domRestrict (retainedInclusion p)) :=
  BoundaryPushout.isLocalDiffeomorph_inl_interior c (capCollar (ι := ι) (E := E))
    (boundaryIdentification p)

omit [IsManifold (𝓡∂ (n + 1)) k M] in
/-- Two diffeomorphisms out of a capped manifold are equal if they agree on the retained piece
and on every cap. -/
theorem diffeomorph_ext {F H' X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [TopologicalSpace X]
    [ChartedSpace H' X] :
    letI := chartedSpace p c
    ∀ (f g : Capped p ≃ₘ^k⟮𝓡 (n + 1), I'⟯ X),
      (∀ x, f (retainedInclusion p x) = g (retainedInclusion p x)) →
      (∀ i x, f (capInclusion p i x) = g (capInclusion p i x)) → f = g := by
  let := chartedSpace p c
  intro f g hret hcap
  refine BoundaryPushout.diffeomorph_ext (c := c) (d := capCollar (ι := ι) (E := E))
    (e := boundaryIdentification p) f g ?_ ?_
  · simpa only [retainedInclusion_eq_pushout_inl] using hret
  · rintro ⟨i, x⟩
    simpa only [capInclusion_eq_pushout_inr_comp, comp_apply] using hcap i x

end CapAttachment

end TauCeti

namespace TauCeti.CapAttachment

open TauCeti.EuclideanHalfSpace

universe u

variable {n : ℕ} {k : ℕ∞ω} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = n + 1)]
  {E' : Type u} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [Fact (Module.finrank ℝ E' = n + 1)] {ι ι' M M' : Type u}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (n + 1)) M']

private def capMap (l : ι ≃ ι') (A : ι → E ≃ₗᵢ[ℝ] E') :
    (Σ _ : ι, ↥(closedBall (0 : E) 1)) ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯
      Σ _ : ι', ↥(closedBall (0 : E') 1) :=
  Diffeomorph.sigmaCongr l fun i ↦
    (A i).unitClosedBallDiffeomorph (m := n + 1) (n := n + 1) (k := k)

private theorem capMap_mk (l : ι ≃ ι') (A : ι → E ≃ₗᵢ[ℝ] E') (i : ι)
    (x : closedBall (0 : E) 1) :
    capMap (n := n) (k := k) l A ⟨i, x⟩ =
      ⟨l i, (A i).unitClosedBallDiffeomorph (m := n + 1) (n := n + 1) (k := k) x⟩ :=
  Diffeomorph.sigmaCongr_apply ..

private theorem capMap_symm (l : ι ≃ ι') (A : ι → E ≃ₗᵢ[ℝ] E') :
    (capMap (n := n) (k := k) l A).symm = capMap l.symm (fun j ↦ (A (l.symm j)).symm) := by
  rw [capMap, Diffeomorph.sigmaCongr_symm, capMap]
  congr 1
  funext j
  simp

private theorem capMap_refl :
    capMap (n := n) (k := k) (Equiv.refl ι) (fun _ ↦ LinearIsometryEquiv.refl ℝ E) =
      Diffeomorph.refl _ _ _ := by
  simp only [capMap, LinearIsometryEquiv.unitClosedBallDiffeomorph_refl,
    Diffeomorph.sigmaCongr_refl]

variable {E'' : Type u} [NormedAddCommGroup E''] [InnerProductSpace ℝ E'']
  [Fact (Module.finrank ℝ E'' = n + 1)]

private theorem capMap_trans {ι'' : Type u} (l : ι ≃ ι') (m : ι' ≃ ι'')
    (A : ι → E ≃ₗᵢ[ℝ] E') (B : ι' → E' ≃ₗᵢ[ℝ] E'') :
    (capMap (n := n) (k := k) l A).trans (capMap m B) =
      capMap (l.trans m) (fun i ↦ (A i).trans (B (l i))) := by
  simp only [capMap, Diffeomorph.sigmaCongr_trans]
  congr 1
  funext i
  exact ((A i).unitClosedBallDiffeomorph_trans (B (l i))).symm

private theorem capMap_collar (l : ι ≃ ι') (A : ι → E ≃ₗᵢ[ℝ] E')
    (q : ↥((𝓡∂ (n + 1)).boundary (Σ _ : ι, ↥(closedBall (0 : E) 1))) × normalIioOpens 1) :
    capMap (n := n) (k := k) l A (capCollar (k := k) q) =
      capCollar (k := k) ((capMap (n := n) (k := k) l A).restrictBoundary q.1, q.2) := by
  obtain ⟨b, t⟩ := q
  obtain ⟨⟨i, x⟩, rfl⟩ := EquivLike.surjective
    (boundarySigmaDiffeomorph (k := k) (fun _ : ι ↦ ↥(closedBall (0 : E) 1))) b
  have hb : (capMap (n := n) (k := k) l A).restrictBoundary
      (boundarySigmaDiffeomorph (k := k) _ ⟨i, x⟩) =
    boundarySigmaDiffeomorph (k := k) (fun _ : ι' ↦ ↥(closedBall (0 : E') 1))
      ⟨l i, ((A i).unitClosedBallDiffeomorph
        (m := n + 1) (n := n + 1) (k := k)).restrictBoundary x⟩ := by
    apply Subtype.ext
    rw [Diffeomorph.coe_restrictBoundary_apply, coe_boundarySigmaDiffeomorph_mk,
      coe_boundarySigmaDiffeomorph_mk, Diffeomorph.coe_restrictBoundary_apply, capMap_mk]
  rw [hb, capCollar_apply_mk, capCollar_apply_mk, capMap_mk]
  apply congrArg (Sigma.mk (β := fun _ : ι' ↦ ↥(closedBall (0 : E') 1)) (l i))
  apply Subtype.ext
  simp only [LinearIsometryEquiv.coe_unitClosedBallDiffeomorph,
    LinearIsometry.coe_unitClosedBallMap_apply, SmoothCollar.coe_closedBall_apply,
    Diffeomorph.coe_restrictBoundary_apply, map_smul]

variable {p : (Σ _ : ι, ↥(sphere (0 : E) 1)) ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ ↥((𝓡∂ (n + 1)).boundary M)}
  {p' : (Σ _ : ι', ↥(sphere (0 : E') 1)) ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ ↥((𝓡∂ (n + 1)).boundary M')}
  (φ : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M') (l : ι ≃ ι') (A : ι → E ≃ₗᵢ[ℝ] E')
  (hp : ∀ i (x : sphere (0 : E) 1),
    φ.restrictBoundary (p ⟨i, x⟩) = p' ⟨l i, (A i).toLinearIsometry.unitSphereMap x⟩)

include hp in
private theorem restrictBoundary_capMap (x : (𝓡∂ (n + 1)).boundary M) :
    (capMap (n := n) (k := k) l A).restrictBoundary (boundaryIdentification p x) =
      boundaryIdentification p' (φ.restrictBoundary x) := by
  obtain ⟨⟨i, w⟩, rfl⟩ := EquivLike.surjective p x
  apply Subtype.ext
  rw [Diffeomorph.coe_restrictBoundary_apply, boundaryIdentification_apply_coe, hp,
    boundaryIdentification_apply_coe, capMap_mk]
  exact congrArg (Sigma.mk (l i)) (Subtype.ext (by simp))

variable [IsManifold (𝓡∂ (n + 1)) k M] [IsManifold (𝓡∂ (n + 1)) k M']
  {c : SmoothCollar n k M} {c' : SmoothCollar n k M'}
  (hc : ∀ x, ∀ᶠ q in 𝓝 (x, normalIioOpensZero one_pos),
    φ (c q) = c' (φ.restrictBoundary q.1, q.2))

/-- A diffeomorphism preserving the collars near the boundary and compatible with the attaching
parametrizations extends to the capped manifolds by the specified relabelling and linear isometries
of the caps. -/
def congrDiffeomorph :
    letI := chartedSpace p c
    letI := chartedSpace p' c'
    Capped p ≃ₘ^k⟮𝓡 (n + 1), 𝓡 (n + 1)⟯ Capped p' := by
  exact BoundaryPushout.congrDiffeomorph φ (capMap l A) hc
    (fun _ ↦ Filter.Eventually.of_forall (capMap_collar l A))
    (restrictBoundary_capMap φ l A hp)

/-- On the retained piece, the induced diffeomorphism is the supplied comparison. -/
@[simp]
theorem congrDiffeomorph_retainedInclusion (x : M) :
    letI := chartedSpace p c
    letI := chartedSpace p' c'
    congrDiffeomorph φ l A hp hc (retainedInclusion p x) = retainedInclusion p' (φ x) := by
  simpa only [congrDiffeomorph, retainedInclusion_eq_pushout_inl] using
    BoundaryPushout.congrDiffeomorph_inl φ (capMap l A) hc
      (fun _ ↦ Filter.Eventually.of_forall (capMap_collar l A))
      (restrictBoundary_capMap φ l A hp) x

/-- On a cap, the induced diffeomorphism changes the label and applies the chosen isometry. -/
@[simp]
theorem congrDiffeomorph_capInclusion (i : ι) (x : closedBall (0 : E) 1) :
    letI := chartedSpace p c
    letI := chartedSpace p' c'
    congrDiffeomorph φ l A hp hc (capInclusion p i x) = capInclusion p' (l i)
      ((A i).toLinearIsometry.unitClosedBallMap x) := by
  simpa only [congrDiffeomorph, capInclusion_eq_pushout_inr_comp, comp_apply, capMap_mk,
    LinearIsometryEquiv.coe_unitClosedBallDiffeomorph] using
    BoundaryPushout.congrDiffeomorph_inr φ (capMap l A) hc
      (fun _ ↦ Filter.Eventually.of_forall (capMap_collar l A))
      (restrictBoundary_capMap φ l A hp) (⟨i, x⟩ : Σ _ : ι, ↥(closedBall (0 : E) 1))

omit [IsManifold (𝓡∂ (n + 1)) k M] [IsManifold (𝓡∂ (n + 1)) k M'] in
include hp in
private theorem symm_attach_compat (j : ι') (x : sphere (0 : E') 1) :
    φ.symm.restrictBoundary (p' ⟨j, x⟩) =
      p ⟨l.symm j, (A (l.symm j)).symm.toLinearIsometry.unitSphereMap x⟩ := by
  rw [Diffeomorph.restrictBoundary_symm]
  refine EquivLike.injective φ.restrictBoundary ?_
  rw [Diffeomorph.apply_symm_apply, hp, l.apply_symm_apply]
  exact congrArg (fun w ↦ p' ⟨j, w⟩) (Subtype.ext (by simp))

/-- The inverse comparison uses the inverse retained map, relabelling and cap isometries. -/
@[simp]
theorem congrDiffeomorph_symm :
    letI := chartedSpace p c
    letI := chartedSpace p' c'
    (congrDiffeomorph φ l A hp hc).symm =
      congrDiffeomorph φ.symm l.symm (fun j ↦ (A (l.symm j)).symm)
        (by exact symm_attach_compat φ l A hp)
        (SmoothCollar.eventually_symm_apply_collar hc) := by
  simp only [congrDiffeomorph, BoundaryPushout.congrDiffeomorph_symm, capMap_symm]

/-- The identity comparison on the retained manifold and all caps gives the identity. -/
@[simp]
theorem congrDiffeomorph_refl :
    letI := chartedSpace p c
    congrDiffeomorph (p := p) (p' := p) (c := c) (c' := c) (Diffeomorph.refl _ _ _)
      (Equiv.refl ι) (fun _ ↦ LinearIsometryEquiv.refl ℝ E)
      (by
        intro i x
        simp only [Diffeomorph.restrictBoundary_refl, Diffeomorph.coe_refl, id_eq, Equiv.refl_apply,
          EmbeddingLike.apply_eq_iff_eq, Sigma.mk.injEq, heq_eq_eq, true_and]
        exact Subtype.ext (by simp))
      (by intro x; simp) = Diffeomorph.refl _ _ _ := by
  simp only [congrDiffeomorph, capMap_refl, BoundaryPushout.congrDiffeomorph_refl]

variable {ι'' M'' : Type u} [TopologicalSpace M'']
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M''] [IsManifold (𝓡∂ (n + 1)) k M'']
  {p'' : (Σ _ : ι'', ↥(sphere (0 : E'') 1)) ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ ↥((𝓡∂ (n + 1)).boundary M'')}
  {c'' : SmoothCollar n k M''}
  (ψ : M' ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M'') (m : ι' ≃ ι'') (B : ι' → E' ≃ₗᵢ[ℝ] E'')
  (hp' : ∀ j (x : sphere (0 : E') 1),
    ψ.restrictBoundary (p' ⟨j, x⟩) = p'' ⟨m j, (B j).toLinearIsometry.unitSphereMap x⟩)
  (hc' : ∀ x, ∀ᶠ q in 𝓝 (x, normalIioOpensZero one_pos),
    ψ (c' q) = c'' (ψ.restrictBoundary q.1, q.2))

omit [IsManifold (𝓡∂ (n + 1)) k M] [IsManifold (𝓡∂ (n + 1)) k M']
  [IsManifold (𝓡∂ (n + 1)) k M''] in
include hp hp' in
private theorem trans_attach_compat (i : ι) (x : sphere (0 : E) 1) :
    (φ.trans ψ).restrictBoundary (p ⟨i, x⟩) =
      p'' ⟨m (l i), ((A i).trans (B (l i))).toLinearIsometry.unitSphereMap x⟩ := by
  simp only [Diffeomorph.restrictBoundary_trans, Diffeomorph.coe_trans, Function.comp_apply,
    hp, hp']
  exact congrArg (fun w ↦ p'' ⟨m (l i), w⟩) (Subtype.ext (by simp))

/-- Comparing cap attachments in two steps agrees with composing their retained maps,
relabellings and cap isometries. -/
theorem congrDiffeomorph_trans :
    letI := chartedSpace p c
    letI := chartedSpace p' c'
    letI := chartedSpace p'' c''
    (congrDiffeomorph φ l A hp hc).trans (congrDiffeomorph ψ m B hp' hc') =
      congrDiffeomorph (φ.trans ψ) (l.trans m) (fun i ↦ (A i).trans (B (l i)))
        (by exact trans_attach_compat φ l A hp ψ m B hp')
        (SmoothCollar.eventually_trans_apply_collar hc hc') := by
  simp only [congrDiffeomorph, BoundaryPushout.congrDiffeomorph_trans, capMap_trans]

end TauCeti.CapAttachment
