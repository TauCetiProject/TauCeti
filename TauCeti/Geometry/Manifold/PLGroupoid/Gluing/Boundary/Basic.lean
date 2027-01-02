/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Pushout
public import TauCeti.Geometry.Manifold.Boundary.Collar.Topological
public import TauCeti.Geometry.Manifold.Gluing.Boundary.Cover
public import TauCeti.Geometry.Manifold.PLGroupoid.Boundary
public import TauCeti.Geometry.Manifold.PLGroupoid.Product.Basic
public import TauCeti.Geometry.Manifold.PLGroupoid.Interior
public import TauCeti.Geometry.Manifold.PLGroupoid.Inverse
public import TauCeti.Geometry.Manifold.PLGroupoid.Gluing.Basic
public import TauCeti.Geometry.Manifold.PLGroupoid.OpenSubsetMap
public import TauCeti.Geometry.Manifold.PLGroupoid.Product.Map
public import TauCeti.Geometry.Manifold.PLGroupoid.Gluing.Boundary.SignedCylinder

/-!
# The PL atlas on a full-boundary pushout of collared manifolds

Let `M` and `N` be PL manifolds modelled on the half-space `𝓡∂ (n + 1)` with PL collars `c` and
`d` of their whole boundaries, and let `e : ∂M ≃ ∂N` be a PL homeomorphism. The atlas
`TauCeti.PLCollar.chartedSpace` on the boundary pushout `M ∪_e N` is assembled from the open cover
of `Gluing/Boundary/Cover.lean`: the interiors of `M` and `N` keep their inherited charts, and the
seam cylinder `∂M × (-1, 1)`, embedded by the signed collar `TauCeti.IsCollar.glue`, carries the
boundary-product charts in `ℝⁿ⁺¹` of `TauCeti.plCylinderChartedSpace`. Away from depth zero the
transitions between the cylinder and the interiors are read through the collars, with the attaching
map and the reversed depth on the side of `N`, so they are PL and the atlas is PL
(`TauCeti.PLCollar.hasGroupoid_PLGroupoid_chartedSpace`).

## Main definitions

* `TauCeti.PLCollar`: a collar of the whole boundary which is PL for the boundary and normal models.
* `TauCeti.PLCollar.glueHomeomorph`: the two collars read as a signed cylinder around the seam.
* `TauCeti.PLCollar.chartedSpace`: the atlas of `M ∪_e N`, modelled on `ℝⁿ⁺¹`.

## Main results

* `TauCeti.PLCollar.hasGroupoid_PLGroupoid_chartedSpace`: for a PL attaching map, this atlas is PL.

## References

* J. F. P. Hudson, *Piecewise Linear Topology*, W. A. Benjamin (1969), Chapter I §1 and
  Chapter III §2.
-/

open Function Set Filter Topology
open scoped Manifold

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace

noncomputable section

private theorem isConvexPolyhedron_range_collarModel (n : ℕ) :
    IsConvexPolyhedron (range ((𝓡 n).prod (𝓡∂ 1))) := by
  rw [ModelWithCorners.range_prod, modelWithCornersSelf_coe, range_id,
    range_modelWithCornersEuclideanHalfSpace]
  let normal : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj 0).comp (ContinuousLinearMap.snd _ _ _)
  convert isConvexPolyhedron_setOf_le (-normal).toContinuousAffineMap using 1
  ext x
  simp [normal]

/-- A collar of the whole boundary, PL in the inherited boundary and normal models. -/
public structure PLCollar (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] where
  /-- The open image of the collar. -/
  image : TopologicalSpace.Opens M
  /-- The parametrization of the collar image. -/
  homeomorph : ((𝓡∂ (n + 1)).boundary M × normalIioOpens 1) ≃ₜ image
  isPL : IsPLMap ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) homeomorph
  apply_zero : ∀ x, ((homeomorph (x, normalIioOpensZero one_pos) : image) : M) = x

namespace PLCollar

universe u

variable {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [ChartedSpace (EuclideanHalfSpace (n + 1)) N]

/-- A PL collar read using the topological interval coordinate. -/
public def intervalMap (c : PLCollar n M) : (𝓡∂ (n + 1)).boundary M × Ico (0 : ℝ) 1 → M :=
  fun p => c.homeomorph (p.1, (homeomorphNormalIioOpens 1).symm p.2)

/-- Forgetting the charts of a PL collar gives a topological collar. -/
public theorem isCollar (c : PLCollar n M) : IsCollar Subtype.val c.intervalMap := by
  refine ⟨c.image.isOpen.isOpenEmbedding_subtypeVal.comp (c.homeomorph.isOpenEmbedding.comp
    (IsOpenEmbedding.id.prodMap (homeomorphNormalIioOpens 1).symm.isOpenEmbedding)), ?_⟩
  intro x
  change ((c.homeomorph (x, (homeomorphNormalIioOpens 1).symm _ ) : c.image) : M) = x
  simpa using c.apply_zero x

open BoundaryPushout _root_.TauCeti.TopCat CategoryTheory CategoryTheory.Limits

variable (c : PLCollar n M) (d : PLCollar n N)
  (e : (𝓡∂ (n + 1)).boundary M ≃ₜ (𝓡∂ (n + 1)).boundary N)

private theorem isCollar_left : IsCollar (seamInl M) c.intervalMap := by
  rw [coe_seamInl]
  exact c.isCollar

private theorem isCollar_right :
    IsCollar (seamInr e) (d.intervalMap ∘ Prod.map e id) := by
  rw [coe_seamInr]
  exact d.isCollar.comp_isOpenEmbedding e.isOpenEmbedding

/-- The open seam neighborhood in the native boundary pushout. -/
public def opensGlue : TopologicalSpace.Opens (BoundaryPushout e) :=
  IsCollar.opensGlue (IsPushout.of_hasPushout (seamInl M) (seamInr e))
    (isCollar_left c) (isCollar_right d e)

/-- The seam in signed boundary and depth coordinates. -/
public def glueHomeomorph : ((𝓡∂ (n + 1)).boundary M × Ioo (-1 : ℝ) 1) ≃ₜ opensGlue c d e :=
  IsCollar.glueHomeomorph (IsPushout.of_hasPushout (seamInl M) (seamInr e))
    (isCollar_left c) (isCollar_right d e)

/-- Nonnegative seam depth reads in the first collar. -/
public theorem glueHomeomorph_signedInl (p : (𝓡∂ (n + 1)).boundary M × Ico (0 : ℝ) 1) :
    (glueHomeomorph c d e (IsCollar.signedInl p) : BoundaryPushout e) =
      pushout.inl (seamInl M) (seamInr e) (c.intervalMap p) := by
  let sq := IsPushout.of_hasPushout (seamInl M) (seamInr e)
  let hc := isCollar_left c
  let hd := isCollar_right d e
  exact (IsCollar.coe_glueHomeomorph_apply sq hc hd (IsCollar.signedInl p)).trans
    (IsCollar.glue_signedInl sq hc hd p)

/-- Nonpositive seam depth reads in the second collar after applying the attaching map. -/
public theorem glueHomeomorph_signedInr (p : (𝓡∂ (n + 1)).boundary M × Ico (0 : ℝ) 1) :
    (glueHomeomorph c d e (IsCollar.signedInr p) : BoundaryPushout e) =
      pushout.inr (seamInl M) (seamInr e) (d.intervalMap (e p.1, p.2)) := by
  let sq := IsPushout.of_hasPushout (seamInl M) (seamInr e)
  let hc := isCollar_left c
  let hd := isCollar_right d e
  exact (IsCollar.coe_glueHomeomorph_apply sq hc hd (IsCollar.signedInr p)).trans
    (IsCollar.glue_signedInr sq hc hd p)

private theorem intervalMap_mem_interior_iff (c : PLCollar n M)
    (p : (𝓡∂ (n + 1)).boundary M × Ico (0 : ℝ) 1) :
    c.intervalMap p ∈ (𝓡∂ (n + 1)).interior M ↔ 0 < (p.2 : ℝ) := by
  rw [c.isCollar.apply_mem_interior_iff]
  exact ⟨fun h => lt_of_le_of_ne p.2.property.1 (Ne.symm h), ne_of_gt⟩

/-! ### The seam cylinder -/

/-- The seam cylinder `∂M × (-1, 1)` in the pushout: the signed collar `IsCollar.glue` read at
a signed depth. -/
private def seamMap (p : (𝓡∂ (n + 1)).boundary M × signedDepth) : BoundaryPushout e :=
  IsCollar.glue (IsPushout.of_hasPushout (seamInl M) (seamInr e)) (isCollar_left c)
    (isCollar_right d e) (p.1, ⟨p.2, mem_signedDepth.1 p.2.property⟩)

private theorem isOpenEmbedding_seamMap : IsOpenEmbedding (seamMap c d e) := by
  have h : IsOpenEmbedding fun p : (𝓡∂ (n + 1)).boundary M × signedDepth ↦
      ((p.1, ⟨p.2, mem_signedDepth.1 p.2.property⟩) :
        (𝓡∂ (n + 1)).boundary M × Ioo (-1 : ℝ) 1) :=
    ((Homeomorph.refl _).prodCongr
      (Homeomorph.setCongr (Set.ext fun _ ↦ mem_signedDepth))).isOpenEmbedding
  exact (IsCollar.isOpenEmbedding_glue _ _ _).comp h

/-- At nonnegative depth the seam cylinder is the first collar. -/
private theorem seamMap_of_nonneg
    (y : (𝓡∂ (n + 1)).boundary M × signedDepth) (hy : 0 ≤ (y.2 : ℝ)) :
    seamMap c d e y = pushout.inl (seamInl M) (seamInr e)
      (c.intervalMap (y.1, ⟨y.2, hy, signedDepth_lt_one y.2⟩)) := by
  have hq : ((y.1, ⟨y.2, mem_signedDepth.1 y.2.property⟩) :
      (𝓡∂ (n + 1)).boundary M × Ioo (-1 : ℝ) 1) =
      IsCollar.signedInl (y.1, ⟨y.2, hy, signedDepth_lt_one y.2⟩) :=
    Prod.ext (by rw [IsCollar.signedInl_fst]) (Subtype.ext (by rw [IsCollar.coe_signedInl_snd]))
  exact (congrArg _ hq).trans (IsCollar.glue_signedInl _ _ _ _)

/-- At nonpositive depth the seam cylinder is the second collar over the attached boundary point,
at the opposite depth. -/
private theorem seamMap_of_nonpos
    (y : (𝓡∂ (n + 1)).boundary M × signedDepth) (hy : (y.2 : ℝ) ≤ 0) :
    seamMap c d e y = pushout.inr (seamInl M) (seamInr e)
      (d.intervalMap (e y.1, ⟨-(y.2 : ℝ), neg_nonneg.mpr hy,
        by linarith [neg_one_lt_signedDepth y.2]⟩)) := by
  have hq : ((y.1, ⟨y.2, mem_signedDepth.1 y.2.property⟩) :
      (𝓡∂ (n + 1)).boundary M × Ioo (-1 : ℝ) 1) =
      IsCollar.signedInr (y.1, ⟨-(y.2 : ℝ), neg_nonneg.mpr hy,
        by linarith [neg_one_lt_signedDepth y.2]⟩) :=
    Prod.ext (by rw [IsCollar.signedInr_fst])
      (Subtype.ext (by rw [IsCollar.coe_signedInr_snd, neg_neg]))
  exact (congrArg _ hq).trans (IsCollar.glue_signedInr _ _ _ _)

/-- The seam cylinder covers the seam: its zero slice is the zero slice of the first collar. -/
private theorem inl_boundary_mem_range_seamMap (x : (𝓡∂ (n + 1)).boundary M) :
    pushout.inl (seamInl M) (seamInr e) (x : M) ∈ range (seamMap c d e) := by
  refine ⟨(x, ⟨0, mem_signedDepth.2 ⟨by norm_num, by norm_num⟩⟩), ?_⟩
  rw [seamMap_of_nonneg c d e _ (le_of_eq rfl)]
  exact congrArg _ (c.isCollar.apply_zero x)

private theorem seam_depth_pos_of_eq_inl
    {y : (𝓡∂ (n + 1)).boundary M × signedDepth} {x : (𝓡∂ (n + 1)).interior M}
    (h : seamMap c d e y = pushout.inl (seamInl M) (seamInr e) x) : 0 < (y.2 : ℝ) :=
  pos_of_eq_inl (seamMap c d e) (fun q hq ↦ ⟨_, (seamMap_of_nonpos c d e q hq).symm⟩) h

private theorem seam_depth_neg_of_eq_inr
    {y : (𝓡∂ (n + 1)).boundary M × signedDepth} {x : (𝓡∂ (n + 1)).interior N}
    (h : seamMap c d e y = pushout.inr (seamInl M) (seamInr e) x) : (y.2 : ℝ) < 0 :=
  neg_of_eq_inr (seamMap c d e) (fun q hq ↦ ⟨_, (seamMap_of_nonneg c d e q hq).symm⟩) h

private theorem seamMap_depthOfNormal (q : (𝓡∂ (n + 1)).boundary M × normalIioOpens 1) :
    seamMap c d e (q.1, depthOfNormal q.2) =
      pushout.inl (seamInl M) (seamInr e) (c.homeomorph q : M) := by
  have h0 : 0 ≤ ((depthOfNormal q.2 : signedDepth) : ℝ) := by
    rw [coe_depthOfNormal]
    exact (q.2 : EuclideanHalfSpace 1).property
  have ht : (⟨(depthOfNormal q.2 : ℝ), h0, signedDepth_lt_one _⟩ : Ico (0 : ℝ) 1) =
      homeomorphNormalIioOpens 1 q.2 :=
    Subtype.ext (by rw [coe_depthOfNormal, coe_homeomorphNormalIioOpens])
  rw [seamMap_of_nonneg c d e (q.1, depthOfNormal q.2) h0]
  simp only [intervalMap, ht, Homeomorph.symm_apply_apply]

private theorem seamMap_negDepthOfNormal (q : (𝓡∂ (n + 1)).boundary N × normalIioOpens 1) :
    seamMap c d e (e.symm q.1, negDepthOfNormal q.2) =
      pushout.inr (seamInl M) (seamInr e) (d.homeomorph q : N) := by
  have h0 : ((negDepthOfNormal q.2 : signedDepth) : ℝ) ≤ 0 := by
    rw [coe_negDepthOfNormal]
    exact neg_nonpos.2 (q.2 : EuclideanHalfSpace 1).property
  have ht : (⟨-(negDepthOfNormal q.2 : ℝ), neg_nonneg.mpr h0,
      by linarith [neg_one_lt_signedDepth (negDepthOfNormal q.2)]⟩ : Ico (0 : ℝ) 1) =
      homeomorphNormalIioOpens 1 q.2 :=
    Subtype.ext (by
      change -((negDepthOfNormal q.2 : signedDepth) : ℝ) = _
      rw [coe_negDepthOfNormal, neg_neg, coe_homeomorphNormalIioOpens])
  rw [seamMap_of_nonpos c d e (e.symm q.1, negDepthOfNormal q.2) h0]
  simp only [intervalMap, ht, Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply]

private theorem eventually_seam_depth_pos
    {y : (𝓡∂ (n + 1)).boundary M × signedDepth} (hy : 0 < (y.2 : ℝ)) :
    ∀ᶠ z in 𝓝 y, 0 < (z.2 : ℝ) :=
  (isOpen_Ioi.preimage (continuous_subtypeVal.comp continuous_snd)).mem_nhds hy

private theorem eventually_seam_depth_neg
    {y : (𝓡∂ (n + 1)).boundary M × signedDepth} (hy : (y.2 : ℝ) < 0) :
    ∀ᶠ z in 𝓝 y, (z.2 : ℝ) < 0 :=
  (isOpen_Iio.preimage (continuous_subtypeVal.comp continuous_snd)).mem_nhds hy

/-! ### The transitions between the seam cylinder and the interiors -/

private def readLeftToSeam (fallback : (𝓡∂ (n + 1)).boundary M × signedDepth)
    (x : (𝓡∂ (n + 1)).interior M) : (𝓡∂ (n + 1)).boundary M × signedDepth := by
  classical
  exact if hx : (x : M) ∈ c.image then
      let p := c.homeomorph.symm ⟨x, hx⟩
      (p.1, depthOfNormal p.2)
    else fallback

private def readRightToSeam (fallback : (𝓡∂ (n + 1)).boundary M × signedDepth)
    (x : (𝓡∂ (n + 1)).interior N) : (𝓡∂ (n + 1)).boundary M × signedDepth := by
  classical
  exact if hx : (x : N) ∈ d.image then
      let p := d.homeomorph.symm ⟨x, hx⟩
      (e.symm p.1, negDepthOfNormal p.2)
    else fallback

private theorem mem_leftCollar_of_seam_eq_inl
    {x : (𝓡∂ (n + 1)).interior M} {y : (𝓡∂ (n + 1)).boundary M × signedDepth}
    (h : seamMap c d e y = pushout.inl (seamInl M) (seamInr e) x) :
    (x : M) ∈ c.image := by
  have hy := (seam_depth_pos_of_eq_inl c d e h).le
  have heq := (isClosedEmbedding_inl e).injective
    ((seamMap_of_nonneg c d e y hy).symm.trans h)
  rw [← heq]
  exact (c.homeomorph _).property

private theorem mem_rightCollar_of_seam_eq_inr
    {x : (𝓡∂ (n + 1)).interior N} {y : (𝓡∂ (n + 1)).boundary M × signedDepth}
    (h : seamMap c d e y = pushout.inr (seamInl M) (seamInr e) x) :
    (x : N) ∈ d.image := by
  have hy := (seam_depth_neg_of_eq_inr c d e h).le
  have heq := (isClosedEmbedding_inr e).injective
    ((seamMap_of_nonpos c d e y hy).symm.trans h)
  rw [← heq]
  exact (d.homeomorph _).property

private theorem eventually_readLeftToSeam (y : (𝓡∂ (n + 1)).boundary M × signedDepth)
    {x : (𝓡∂ (n + 1)).interior M} (hx : (x : M) ∈ c.image) :
    seamMap c d e ∘ readLeftToSeam c y =ᶠ[𝓝 x]
      (pushout.inl (seamInl M) (seamInr e)) ∘ Subtype.val := by
  filter_upwards [(c.image.isOpen.preimage continuous_subtypeVal).mem_nhds hx] with z hz
  have hz' : (z : M) ∈ c.image := hz
  simp only [Function.comp_apply, readLeftToSeam, dite_eq_left hz']
  let q := c.homeomorph.symm ⟨z, hz'⟩
  have hq : c.homeomorph q = ⟨z, hz'⟩ := c.homeomorph.apply_symm_apply _
  change seamMap c d e (q.1, depthOfNormal q.2) = _
  rw [seamMap_depthOfNormal c d e q, hq]

private theorem eventually_readRightToSeam (y : (𝓡∂ (n + 1)).boundary M × signedDepth)
    {x : (𝓡∂ (n + 1)).interior N} (hx : (x : N) ∈ d.image) :
    seamMap c d e ∘ readRightToSeam d e y =ᶠ[𝓝 x]
      (pushout.inr (seamInl M) (seamInr e)) ∘ Subtype.val := by
  filter_upwards [(d.image.isOpen.preimage continuous_subtypeVal).mem_nhds hx] with z hz
  have hz' : (z : N) ∈ d.image := hz
  simp only [Function.comp_apply, readRightToSeam, dite_eq_left hz']
  let q := d.homeomorph.symm ⟨z, hz'⟩
  have hq : d.homeomorph q = ⟨z, hz'⟩ := d.homeomorph.apply_symm_apply _
  change seamMap c d e (e.symm q.1, negDepthOfNormal q.2) = _
  rw [seamMap_negDepthOfNormal c d e q, hq]

private def readSeamToLeft (fallback : (𝓡∂ (n + 1)).interior M)
    (y : (𝓡∂ (n + 1)).boundary M × signedDepth) : (𝓡∂ (n + 1)).interior M :=
  if hy : 0 < (y.2 : ℝ) then
    let p : (𝓡∂ (n + 1)).boundary M × Ico (0 : ℝ) 1 := (y.1, ⟨y.2, hy.le, signedDepth_lt_one y.2⟩)
    ⟨c.intervalMap p, (intervalMap_mem_interior_iff c p).2 hy⟩
  else fallback

private def readSeamToRight (fallback : (𝓡∂ (n + 1)).interior N)
    (y : (𝓡∂ (n + 1)).boundary M × signedDepth) : (𝓡∂ (n + 1)).interior N :=
  if hy : (y.2 : ℝ) < 0 then
    let p : (𝓡∂ (n + 1)).boundary N × Ico (0 : ℝ) 1 :=
      (e y.1, ⟨-(y.2 : ℝ), (neg_pos.mpr hy).le, by linarith [neg_one_lt_signedDepth y.2]⟩)
    ⟨d.intervalMap p, (intervalMap_mem_interior_iff d p).2 (neg_pos.mpr hy)⟩
  else fallback

private theorem eventually_readSeamToLeft (x : (𝓡∂ (n + 1)).interior M)
    {y : (𝓡∂ (n + 1)).boundary M × signedDepth} (hy : 0 < (y.2 : ℝ)) :
    ((pushout.inl (seamInl M) (seamInr e)) ∘ Subtype.val) ∘ readSeamToLeft c x =ᶠ[𝓝 y]
      seamMap c d e := by
  filter_upwards [eventually_seam_depth_pos hy] with z hz
  simp only [Function.comp_apply, readSeamToLeft, dite_eq_left hz]
  exact (seamMap_of_nonneg c d e z hz.le).symm

private theorem eventually_readSeamToRight (x : (𝓡∂ (n + 1)).interior N)
    {y : (𝓡∂ (n + 1)).boundary M × signedDepth} (hy : (y.2 : ℝ) < 0) :
    ((pushout.inr (seamInl M) (seamInr e)) ∘ Subtype.val) ∘ readSeamToRight d e x =ᶠ[𝓝 y]
      seamMap c d e := by
  filter_upwards [eventually_seam_depth_neg hy] with z hz
  simp only [Function.comp_apply, readSeamToRight, dite_eq_left hz]
  exact (seamMap_of_nonpos c d e z hz.le).symm

private theorem continuous_normalCoord :
    Continuous fun t : normalIioOpens 1 ↦ (t : EuclideanHalfSpace 1).val 0 :=
  (EuclideanSpace.proj (0 : Fin 1)).continuous.comp
    (continuous_subtypeVal.comp continuous_subtypeVal)

private theorem isPLMap_depthOfNormal :
    IsPLMap (𝓡∂ 1) 𝓘(ℝ) (depthOfNormal : normalIioOpens 1 → signedDepth) := by
  let A : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  refine isPLMap_opens_of_isPLOn (U := normalIioOpens 1) (V := signedDepth) ?_
    (isPLOn_continuousAffineMap A.toContinuousAffineMap univ) fun t ↦ ?_
  · refine continuous_induced_rng.2 ?_
    simpa only [Function.comp_def, coe_depthOfNormal] using continuous_normalCoord
  · simp [A, coe_depthOfNormal]

private theorem isPLMap_negDepthOfNormal :
    IsPLMap (𝓡∂ 1) 𝓘(ℝ) (negDepthOfNormal : normalIioOpens 1 → signedDepth) := by
  let A : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  refine isPLMap_opens_of_isPLOn (U := normalIioOpens 1) (V := signedDepth) ?_
    (isPLOn_continuousAffineMap (-A).toContinuousAffineMap univ) fun t ↦ ?_
  · refine continuous_induced_rng.2 ?_
    have h : Continuous fun t : normalIioOpens 1 ↦ -(t : EuclideanHalfSpace 1).val 0 :=
      continuous_normalCoord.neg
    simpa only [Function.comp_def, coe_negDepthOfNormal] using h
  · simp [A, coe_negDepthOfNormal]

private def normalFromSignedDepth (t : signedDepth) : normalIioOpens 1 :=
  (homeomorphNormalIioOpens 1).symm
    ⟨|(t : ℝ)|, abs_nonneg _, abs_lt.2 (mem_signedDepth.1 t.property)⟩

private theorem isPLMap_normalFromSignedDepth :
    IsPLMap 𝓘(ℝ) (𝓡∂ 1) normalFromSignedDepth := by
  let A : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) := (PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 ↦ ℝ).symm
  have hPL : IsPLOn (fun t : ℝ => A |t|) univ :=
    (isPLOn_continuousAffineMap A.toContinuousLinearMap.toContinuousAffineMap univ).comp
      (isPLOn_abs univ) (fun _ _ => mem_univ _)
  refine isPLMap_opens_of_isPLOn (U := signedDepth) (V := normalIioOpens 1)
    ((homeomorphNormalIioOpens 1).symm.continuous.comp
      ((continuous_abs.comp continuous_subtypeVal).subtype_mk _)) hPL ?_
  intro t
  simp only [normalFromSignedDepth, coe_homeomorphNormalIioOpens_symm,
    modelWithCornersSelf_coe, id_eq]
  change (normalRay |(t : ℝ)|).val = A |(t : ℝ)|
  ext i
  rw [Subsingleton.elim i 0]
  simp [A]

private theorem normalFromSignedDepth_of_nonneg (t : signedDepth) (ht : 0 ≤ (t : ℝ)) :
    normalFromSignedDepth t =
      (homeomorphNormalIioOpens 1).symm ⟨t, ht, signedDepth_lt_one t⟩ := by
  apply congrArg (homeomorphNormalIioOpens 1).symm
  exact Subtype.ext (abs_of_nonneg ht)

private theorem normalFromSignedDepth_of_nonpos (t : signedDepth) (ht : (t : ℝ) ≤ 0) :
    normalFromSignedDepth t =
      (homeomorphNormalIioOpens 1).symm
        ⟨-(t : ℝ), neg_nonneg.mpr ht, by linarith [neg_one_lt_signedDepth t]⟩ := by
  apply congrArg (homeomorphNormalIioOpens 1).symm
  exact Subtype.ext (abs_of_nonpos ht)

private theorem isPLMapAt_readLeftToSeam
    (fallback : (𝓡∂ (n + 1)).boundary M × signedDepth)
    {x : (𝓡∂ (n + 1)).interior M} (hx : (x : M) ∈ c.image) :
    let := plCylinderChartedSpace (n := n) (M := M)
    IsPLMapAt (𝓡 (n + 1)) (𝓡 (n + 1)) (readLeftToSeam c fallback) x := by
  let := plCylinderChartedSpace (n := n) (M := M)
  have hprod := (isPLMap_id (I := 𝓡 n)
    (M := (𝓡∂ (n + 1)).boundary M)).prodMap isPLMap_depthOfNormal
  have hcomp := hprod.comp (c.isPL.symm (isConvexPolyhedron_range_collarModel n))
  let z : c.image := ⟨(x : M), hx⟩
  have hOpen := isPLMapAt_extend_opens _ fallback z (hcomp.isPLMapAt z)
  have hLocal :
      IsPLMapAt (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ)) (readLeftToSeam c fallback) x := by
    refine (hOpen.comp_interior_val (x := x)).congr_of_eventuallyEq ?_
    filter_upwards [(c.image.isOpen.preimage continuous_subtypeVal).mem_nhds hx] with w hw
    have hw' : (w : M) ∈ c.image := hw
    simp only [readLeftToSeam, Function.comp_apply, dite_eq_left hw']
    rfl
  simpa only [id_comp] using
    (isPLMap_id_plCylinderChartedSpace (n := n) (M := M)).isPLMapAt _ |>.comp hLocal

private theorem isPLMapAt_readRightToSeam
    (he : IsPLMap (𝓡 n) (𝓡 n) e.symm)
    (fallback : (𝓡∂ (n + 1)).boundary M × signedDepth)
    {x : (𝓡∂ (n + 1)).interior N} (hx : (x : N) ∈ d.image) :
    let := plCylinderChartedSpace (n := n) (M := M)
    IsPLMapAt (𝓡 (n + 1)) (𝓡 (n + 1)) (readRightToSeam d e fallback) x := by
  let := plCylinderChartedSpace (n := n) (M := M)
  have hcomp := (he.prodMap isPLMap_negDepthOfNormal).comp
    (d.isPL.symm (isConvexPolyhedron_range_collarModel n))
  let z : d.image := ⟨(x : N), hx⟩
  have hOpen := isPLMapAt_extend_opens _ fallback z (hcomp.isPLMapAt z)
  have hLocal :
      IsPLMapAt (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ)) (readRightToSeam d e fallback) x := by
    refine (hOpen.comp_interior_val (x := x)).congr_of_eventuallyEq ?_
    filter_upwards [(d.image.isOpen.preimage continuous_subtypeVal).mem_nhds hx] with w hw
    have hw' : (w : N) ∈ d.image := hw
    simp only [readRightToSeam, Function.comp_apply, dite_eq_left hw']
    rfl
  simpa only [id_comp] using
    (isPLMap_id_plCylinderChartedSpace (n := n) (M := M)).isPLMapAt _ |>.comp hLocal

private theorem isPLMapAt_readSeamToLeft
    (fallback : (𝓡∂ (n + 1)).interior M)
    {y : (𝓡∂ (n + 1)).boundary M × signedDepth} (hy : 0 < (y.2 : ℝ)) :
    let := plCylinderChartedSpace (n := n) (M := M)
    IsPLMapAt (𝓡 (n + 1)) (𝓡 (n + 1)) (readSeamToLeft c fallback) y := by
  let := plCylinderChartedSpace (n := n) (M := M)
  let f := c.homeomorph ∘ Prod.map id normalFromSignedDepth
  have hprod := (isPLMap_id (I := 𝓡 n)
    (M := (𝓡∂ (n + 1)).boundary M)).prodMap isPLMap_normalFromSignedDepth
  have h := (isPLMapAt_opens_val_comp_iff f y).2 ((c.isPL.comp hprod).isPLMapAt y)
  have hAmbient : IsPLMapAt (𝓡 (n + 1)) (𝓡∂ (n + 1)) (Subtype.val ∘ f) y := by
    simpa only [comp_id] using h.comp
      ((isPLMap_id_plCylinderChartedSpace_symm (n := n) (M := M)).isPLMapAt y)
  apply (isPLMapAt_interior_val_comp_iff (readSeamToLeft c fallback) y).1
  refine hAmbient.congr_of_eventuallyEq ?_
  filter_upwards [eventually_seam_depth_pos hy] with z hz
  rcases z with ⟨z, t⟩
  simp only [Function.comp_apply, readSeamToLeft, dite_eq_left hz, f, intervalMap,
    Prod.map_apply, id_eq, normalFromSignedDepth_of_nonneg t hz.le]

private theorem isPLMapAt_readSeamToRight
    (he : IsPLMap (𝓡 n) (𝓡 n) e)
    (fallback : (𝓡∂ (n + 1)).interior N)
    {y : (𝓡∂ (n + 1)).boundary M × signedDepth} (hy : (y.2 : ℝ) < 0) :
    let := plCylinderChartedSpace (n := n) (M := M)
    IsPLMapAt (𝓡 (n + 1)) (𝓡 (n + 1)) (readSeamToRight d e fallback) y := by
  let := plCylinderChartedSpace (n := n) (M := M)
  let f := d.homeomorph ∘ Prod.map e normalFromSignedDepth
  have h := (isPLMapAt_opens_val_comp_iff f y).2
    ((d.isPL.comp (he.prodMap isPLMap_normalFromSignedDepth)).isPLMapAt y)
  have hAmbient : IsPLMapAt (𝓡 (n + 1)) (𝓡∂ (n + 1)) (Subtype.val ∘ f) y := by
    simpa only [comp_id] using h.comp
      ((isPLMap_id_plCylinderChartedSpace_symm (n := n) (M := M)).isPLMapAt y)
  apply (isPLMapAt_interior_val_comp_iff (readSeamToRight d e fallback) y).1
  refine hAmbient.congr_of_eventuallyEq ?_
  filter_upwards [eventually_seam_depth_neg hy] with z hz
  rcases z with ⟨z, t⟩
  simp only [Function.comp_apply, readSeamToRight, dite_eq_left hz, f, intervalMap,
    Prod.map_apply, normalFromSignedDepth_of_nonpos t hz.le]

/-! ### The atlas -/

/-- The charts of the pieces: those of the interiors and the Euclidean boundary-product charts
of the seam cylinder. -/
@[instance_reducible]
private def Piece.chartedSpace (j : Piece) :
    ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) (Piece.carrier n M N j) :=
  match j with
  | .left => inferInstanceAs (ChartedSpace _ ((𝓡∂ (n + 1)).interior M))
  | .right => inferInstanceAs (ChartedSpace _ ((𝓡∂ (n + 1)).interior N))
  | .seam => plCylinderChartedSpace (n := n) (M := M)

attribute [local instance] Piece.chartedSpace

private theorem Piece.hasGroupoid
    [HasGroupoid M (PLGroupoid (𝓡∂ (n + 1)))]
    [HasGroupoid N (PLGroupoid (𝓡∂ (n + 1)))] (j : Piece) :
    HasGroupoid (Piece.carrier n M N j) (PLGroupoid (𝓡 (n + 1))) :=
  match j with
  | .left => inferInstanceAs (HasGroupoid ((𝓡∂ (n + 1)).interior M) (PLGroupoid (𝓡 (n + 1))))
  | .right => inferInstanceAs (HasGroupoid ((𝓡∂ (n + 1)).interior N) (PLGroupoid (𝓡 (n + 1))))
  | .seam => hasGroupoid_PLGroupoid_plCylinderChartedSpace (n := n) (M := M)

attribute [local instance] Piece.hasGroupoid

/-- The Euclidean atlas of the open interiors and the signed seam cylinder
on the native boundary pushout. -/
@[instance_reducible]
public def chartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) (BoundaryPushout e) :=
  chartedSpaceOfIsOpenEmbedding (isOpenEmbedding_pieceMap _ (isOpenEmbedding_seamMap c d e))
    (exists_pieceMap_eq _ (inl_boundary_mem_range_seamMap c d e))

/-- The native full-boundary pushout of two PL collars along a PL boundary homeomorphism
has a PL atlas in the Euclidean model. -/
public theorem hasGroupoid_PLGroupoid_chartedSpace
    [HasGroupoid M (PLGroupoid (𝓡∂ (n + 1)))]
    [HasGroupoid N (PLGroupoid (𝓡∂ (n + 1)))]
    (he : IsPLMap (𝓡 n) (𝓡 n) e) :
    let := chartedSpace c d e
    HasGroupoid (BoundaryPushout e) (PLGroupoid (𝓡 (n + 1))) := by
  refine hasGroupoid_PLGroupoid_chartedSpaceOfIsOpenEmbedding _ _
    (exists_transition_of_seam (seamMap c d e)
      (P := fun _ _ x T ↦ IsPLMapAt (𝓡 (n + 1)) (𝓡 (n + 1)) T x)
      (fun _ x ↦ isPLMap_id.isPLMapAt x) (fun x y hxy ↦ ?_) (fun x y hxy ↦ ?_))
  · change pushout.inl (seamInl M) (seamInr e) (x : M) = seamMap c d e y at hxy
    have hx := mem_leftCollar_of_seam_eq_inl c d e hxy.symm
    have hy := seam_depth_pos_of_eq_inl c d e hxy.symm
    exact ⟨⟨readLeftToSeam c y, isPLMapAt_readLeftToSeam c y hx,
      eventually_readLeftToSeam c d e y hx⟩,
      ⟨readSeamToLeft c x, isPLMapAt_readSeamToLeft c x hy,
        eventually_readSeamToLeft c d e x hy⟩⟩
  · change pushout.inr (seamInl M) (seamInr e) (x : N) = seamMap c d e y at hxy
    have hx := mem_rightCollar_of_seam_eq_inr c d e hxy.symm
    have hy := seam_depth_neg_of_eq_inr c d e hxy.symm
    have he_symm := he.symm (ModelWithCorners.isConvexPolyhedron_range (𝓡 n))
    exact ⟨⟨readRightToSeam d e y, isPLMapAt_readRightToSeam d e he_symm y hx,
      eventually_readRightToSeam c d e y hx⟩,
      ⟨readSeamToRight d e x, isPLMapAt_readSeamToRight d e he x hy,
        eventually_readSeamToRight c d e x hy⟩⟩

end PLCollar

end

end TauCeti
