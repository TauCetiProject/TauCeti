/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Pushout
public import TauCeti.Geometry.Manifold.Boundary.Collar.Topological
public import TauCeti.Geometry.Manifold.PLGroupoid.Boundary
public import TauCeti.Geometry.Manifold.PLGroupoid.Product
public import TauCeti.Geometry.Manifold.PLGroupoid.Interior
public import TauCeti.Geometry.Manifold.PLGroupoid.Inverse
public import TauCeti.Geometry.Manifold.PLGroupoid.OpenEmbedding
public import TauCeti.Geometry.Manifold.PLGroupoid.OpenSubsetMap
public import TauCeti.Geometry.Manifold.PLGroupoid.ProductMap
public import TauCeti.Geometry.Manifold.PLGroupoid.SignedCylinder

/-!
# The PL atlas on a full-boundary pushout of collared manifolds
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
def intervalMap (c : PLCollar n M) : (𝓡∂ (n + 1)).boundary M × Ico (0 : ℝ) 1 → M :=
  fun p => c.homeomorph (p.1, (homeomorphNormalIioOpens 1).symm p.2)

/-- Forgetting the charts of a PL collar gives a topological collar. -/
theorem isCollar (c : PLCollar n M) : IsCollar Subtype.val c.intervalMap := by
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
public def glueHomeomorph : ((𝓡∂ (n + 1)).boundary M × plSignedDepth) ≃ₜ opensGlue c d e :=
  IsCollar.glueHomeomorph (IsPushout.of_hasPushout (seamInl M) (seamInr e))
    (isCollar_left c) (isCollar_right d e)

/-- Nonnegative seam depth reads in the first collar. -/
theorem glueHomeomorph_signedInl (p : (𝓡∂ (n + 1)).boundary M × Ico (0 : ℝ) 1) :
    (glueHomeomorph c d e (IsCollar.signedInl p) : BoundaryPushout e) =
      pushout.inl (seamInl M) (seamInr e) (c.intervalMap p) := by
  let sq := IsPushout.of_hasPushout (seamInl M) (seamInr e)
  let hc := isCollar_left c
  let hd := isCollar_right d e
  exact (IsCollar.coe_glueHomeomorph_apply sq hc hd (IsCollar.signedInl p)).trans
    (IsCollar.glue_signedInl sq hc hd p)

/-- Nonpositive seam depth reads in the second collar after applying the attaching map. -/
theorem glueHomeomorph_signedInr (p : (𝓡∂ (n + 1)).boundary M × Ico (0 : ℝ) 1) :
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

private theorem inl_intervalMap_mem_opensGlue
    (p : (𝓡∂ (n + 1)).boundary M × Ico (0 : ℝ) 1) :
    pushout.inl (seamInl M) (seamInr e) (c.intervalMap p) ∈ opensGlue c d e := by
  rw [← glueHomeomorph_signedInl c d e p]
  exact (glueHomeomorph c d e (IsCollar.signedInl p)).property

private def seamMap (p : (𝓡∂ (n + 1)).boundary M × plSignedDepth) :
    BoundaryPushout e :=
  glueHomeomorph c d e p

private theorem isOpenEmbedding_seamMap : IsOpenEmbedding (seamMap c d e) :=
  (opensGlue c d e).isOpen.isOpenEmbedding_subtypeVal.comp (glueHomeomorph c d e).isOpenEmbedding

private inductive Piece
  | left | right | seam

private def Piece.carrier (n : ℕ) (M N : Type u) [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [ChartedSpace (EuclideanHalfSpace (n + 1)) N] :
    Piece → Type u
  | .left => (𝓡∂ (n + 1)).interior M
  | .right => (𝓡∂ (n + 1)).interior N
  | .seam => (𝓡∂ (n + 1)).boundary M × plSignedDepth

private instance Piece.instTopologicalSpace (j : Piece) :
    TopologicalSpace (Piece.carrier n M N j) :=
  match j with
  | .left => inferInstanceAs (TopologicalSpace ((𝓡∂ (n + 1)).interior M))
  | .right => inferInstanceAs (TopologicalSpace ((𝓡∂ (n + 1)).interior N))
  | .seam => inferInstanceAs (TopologicalSpace ((𝓡∂ (n + 1)).boundary M × plSignedDepth))

private def pieceMap : (j : Piece) → Piece.carrier n M N j → BoundaryPushout e
  | .left => ((𝓡∂ (n + 1)).interior M).domRestrict (pushout.inl (seamInl M) (seamInr e))
  | .right => ((𝓡∂ (n + 1)).interior N).domRestrict (pushout.inr (seamInl M) (seamInr e))
  | .seam => seamMap c d e

private theorem isOpenEmbedding_pieceMap : ∀ j, IsOpenEmbedding (pieceMap c d e j)
  | .left => isOpenEmbedding_inl_interior e
  | .right => isOpenEmbedding_inr_interior e
  | .seam => isOpenEmbedding_seamMap c d e

private theorem range_seamMap :
    range (seamMap c d e) = (opensGlue c d e : Set (BoundaryPushout e)) :=
  (glueHomeomorph c d e).surjective.range_comp Subtype.val |>.trans Subtype.range_val

private theorem exists_pieceMap_eq (z : BoundaryPushout e) :
    ∃ j y, pieceMap c d e j y = z := by
  by_cases hz : z ∈ opensGlue c d e
  · rw [← SetLike.mem_coe, ← range_seamMap c d e] at hz
    obtain ⟨p, hp⟩ := hz
    exact ⟨.seam, p, hp⟩
  have hs : z ∈ (range fun x : (𝓡∂ (n + 1)).boundary M ↦
      pushout.inl (seamInl M) (seamInr e) (x : M))ᶜ := by
    rintro ⟨x, rfl⟩
    let p : (𝓡∂ (n + 1)).boundary M × Ico (0 : ℝ) 1 := (x, ⟨0, by norm_num⟩)
    have h := inl_intervalMap_mem_opensGlue c d e p
    have hzero : c.intervalMap p = x := by
      obtain ⟨_, apply_zero⟩ := c.isCollar
      exact apply_zero x
    apply hz
    simpa only [hzero] using h
  rw [compl_seam_eq_union_interiors] at hs
  rcases hs with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
  · exact ⟨.left, ⟨x, hx⟩, rfl⟩
  · exact ⟨.right, ⟨y, hy⟩, rfl⟩

private theorem seam_depth_pos_of_eq_inl
    {y : (𝓡∂ (n + 1)).boundary M × plSignedDepth}
    {x : (𝓡∂ (n + 1)).interior M}
    (h : seamMap c d e y = pushout.inl (seamInl M) (seamInr e) x) :
    0 < (y.2 : ℝ) := by
  obtain ⟨p, rfl⟩ | ⟨p, rfl⟩ :=
    IsCollar.range_signedInl_union_range_signedInr.symm ▸ mem_univ y
  · change (glueHomeomorph c d e (IsCollar.signedInl p) : BoundaryPushout e) = _ at h
    rw [glueHomeomorph_signedInl] at h
    have hp := (isClosedEmbedding_inl e).injective h
    rw [IsCollar.coe_signedInl_snd, ← intervalMap_mem_interior_iff c, hp]
    exact x.property
  · change (glueHomeomorph c d e (IsCollar.signedInr p) : BoundaryPushout e) = _ at h
    rw [glueHomeomorph_signedInr] at h
    obtain ⟨hx, _⟩ := (inl_eq_inr_iff e).1 h.symm
    have hi : (x : M) ∈ ((𝓡∂ (n + 1)).boundary M)ᶜ := by
      rw [ModelWithCorners.compl_boundary]
      exact x.property
    exact (hi hx).elim

private theorem seam_depth_neg_of_eq_inr
    {y : (𝓡∂ (n + 1)).boundary M × plSignedDepth}
    {x : (𝓡∂ (n + 1)).interior N}
    (h : seamMap c d e y = pushout.inr (seamInl M) (seamInr e) x) :
    (y.2 : ℝ) < 0 := by
  obtain ⟨p, rfl⟩ | ⟨p, rfl⟩ :=
    IsCollar.range_signedInl_union_range_signedInr.symm ▸ mem_univ y
  · change (glueHomeomorph c d e (IsCollar.signedInl p) : BoundaryPushout e) = _ at h
    rw [glueHomeomorph_signedInl] at h
    obtain ⟨hx, he⟩ := (inl_eq_inr_iff e).1 h
    have hi : (x : N) ∈ ((𝓡∂ (n + 1)).boundary N)ᶜ := by
      rw [ModelWithCorners.compl_boundary]
      exact x.property
    exact (hi (he ▸ (e ⟨c.intervalMap p, hx⟩).property)).elim
  · change (glueHomeomorph c d e (IsCollar.signedInr p) : BoundaryPushout e) = _ at h
    rw [glueHomeomorph_signedInr] at h
    have hp := (isClosedEmbedding_inr e).injective h
    rw [IsCollar.coe_signedInr_snd, neg_lt_zero]
    exact (intervalMap_mem_interior_iff d (e p.1, p.2)).1 (hp ▸ x.property)

private theorem seamMap_eq_inl_intervalMap
    (y : (𝓡∂ (n + 1)).boundary M × plSignedDepth) (hy : 0 ≤ (y.2 : ℝ)) :
    seamMap c d e y =
      pushout.inl (seamInl M) (seamInr e) (c.intervalMap (y.1, ⟨y.2, hy, y.2.property.2⟩)) := by
  let p : (𝓡∂ (n + 1)).boundary M × Ico (0 : ℝ) 1 :=
    (y.1, ⟨y.2, hy, y.2.property.2⟩)
  have hp : IsCollar.signedInl p = y :=
    Prod.ext (IsCollar.signedInl_fst p) (Subtype.ext (IsCollar.coe_signedInl_snd p))
  calc
    seamMap c d e y = seamMap c d e (IsCollar.signedInl p) := congrArg _ hp.symm
    _ = _ := glueHomeomorph_signedInl c d e p

private theorem seamMap_eq_inr_intervalMap
    (y : (𝓡∂ (n + 1)).boundary M × plSignedDepth) (hy : (y.2 : ℝ) ≤ 0) :
    seamMap c d e y =
      pushout.inr (seamInl M) (seamInr e)
        (d.intervalMap (e y.1, ⟨-(y.2 : ℝ), neg_nonneg.mpr hy, by linarith [y.2.property.1]⟩)) := by
  let p : (𝓡∂ (n + 1)).boundary M × Ico (0 : ℝ) 1 :=
    (y.1, ⟨-(y.2 : ℝ), neg_nonneg.mpr hy, by linarith [y.2.property.1]⟩)
  have hp : IsCollar.signedInr p = y := Prod.ext (IsCollar.signedInr_fst p)
    (Subtype.ext ((IsCollar.coe_signedInr_snd p).trans (neg_neg _)))
  calc
    seamMap c d e y = seamMap c d e (IsCollar.signedInr p) := congrArg _ hp.symm
    _ = _ := glueHomeomorph_signedInr c d e p

private def normalDepthToSigned (t : normalIioOpens 1) : plSignedDepth :=
  let a := homeomorphNormalIioOpens 1 t
  ⟨a, (by norm_num : (-1 : ℝ) < 0).trans_le a.property.1, a.property.2⟩

private def normalDepthToSignedNeg (t : normalIioOpens 1) : plSignedDepth :=
  let a := homeomorphNormalIioOpens 1 t
  ⟨-(a : ℝ), by linarith [a.property.2], by linarith [a.property.1]⟩

private theorem seamMap_normalDepthToSigned
    (q : (𝓡∂ (n + 1)).boundary M × normalIioOpens 1) :
    seamMap c d e (q.1, normalDepthToSigned q.2) =
      pushout.inl (seamInl M) (seamInr e) (c.homeomorph q : M) := by
  have h := glueHomeomorph_signedInl c d e (q.1, homeomorphNormalIioOpens 1 q.2)
  have hp : IsCollar.signedInl (q.1, homeomorphNormalIioOpens 1 q.2) =
      (q.1, normalDepthToSigned q.2) :=
    Prod.ext (IsCollar.signedInl_fst _)
      (Subtype.ext (IsCollar.coe_signedInl_snd _))
  simpa [seamMap, hp, intervalMap] using h

private theorem seamMap_normalDepthToSignedNeg
    (q : (𝓡∂ (n + 1)).boundary N × normalIioOpens 1) :
    seamMap c d e (e.symm q.1, normalDepthToSignedNeg q.2) =
      pushout.inr (seamInl M) (seamInr e) (d.homeomorph q : N) := by
  have h := glueHomeomorph_signedInr c d e (e.symm q.1, homeomorphNormalIioOpens 1 q.2)
  have hp : IsCollar.signedInr (e.symm q.1, homeomorphNormalIioOpens 1 q.2) =
      (e.symm q.1, normalDepthToSignedNeg q.2) :=
    Prod.ext (IsCollar.signedInr_fst _)
      (Subtype.ext (IsCollar.coe_signedInr_snd _))
  simpa [seamMap, hp, intervalMap] using h

private theorem eventually_seam_depth_pos
    {y : (𝓡∂ (n + 1)).boundary M × plSignedDepth} (hy : 0 < (y.2 : ℝ)) :
    ∀ᶠ z in 𝓝 y, 0 < (z.2 : ℝ) :=
  (isOpen_Ioi.preimage (continuous_subtypeVal.comp continuous_snd)).mem_nhds hy

private theorem eventually_seam_depth_neg
    {y : (𝓡∂ (n + 1)).boundary M × plSignedDepth} (hy : (y.2 : ℝ) < 0) :
    ∀ᶠ z in 𝓝 y, (z.2 : ℝ) < 0 :=
  (isOpen_Iio.preimage (continuous_subtypeVal.comp continuous_snd)).mem_nhds hy

private def readLeftToSeam (fallback : (𝓡∂ (n + 1)).boundary M × plSignedDepth)
    (x : (𝓡∂ (n + 1)).interior M) : (𝓡∂ (n + 1)).boundary M × plSignedDepth := by
  classical
  exact if hx : (x : M) ∈ c.image then
      let p := c.homeomorph.symm ⟨x, hx⟩
      (p.1, normalDepthToSigned p.2)
    else fallback

private def readRightToSeam (fallback : (𝓡∂ (n + 1)).boundary M × plSignedDepth)
    (x : (𝓡∂ (n + 1)).interior N) : (𝓡∂ (n + 1)).boundary M × plSignedDepth := by
  classical
  exact if hx : (x : N) ∈ d.image then
      let p := d.homeomorph.symm ⟨x, hx⟩
      (e.symm p.1, normalDepthToSignedNeg p.2)
    else fallback

private theorem mem_leftCollar_of_seam_eq_inl
    {x : (𝓡∂ (n + 1)).interior M} {y : (𝓡∂ (n + 1)).boundary M × plSignedDepth}
    (h : seamMap c d e y = pushout.inl (seamInl M) (seamInr e) x) :
    (x : M) ∈ c.image := by
  have hy := (seam_depth_pos_of_eq_inl c d e h).le
  have heq := (isClosedEmbedding_inl e).injective
    ((seamMap_eq_inl_intervalMap c d e y hy).symm.trans h)
  rw [← heq]
  exact (c.homeomorph _).property

private theorem mem_rightCollar_of_seam_eq_inr
    {x : (𝓡∂ (n + 1)).interior N} {y : (𝓡∂ (n + 1)).boundary M × plSignedDepth}
    (h : seamMap c d e y = pushout.inr (seamInl M) (seamInr e) x) :
    (x : N) ∈ d.image := by
  have hy := (seam_depth_neg_of_eq_inr c d e h).le
  have heq := (isClosedEmbedding_inr e).injective
    ((seamMap_eq_inr_intervalMap c d e y hy).symm.trans h)
  rw [← heq]
  exact (d.homeomorph _).property

private theorem eventually_readLeftToSeam (y : (𝓡∂ (n + 1)).boundary M × plSignedDepth)
    {x : (𝓡∂ (n + 1)).interior M} (hx : (x : M) ∈ c.image) :
    seamMap c d e ∘ readLeftToSeam c y =ᶠ[𝓝 x]
      (pushout.inl (seamInl M) (seamInr e)) ∘ Subtype.val := by
  filter_upwards [(c.image.isOpen.preimage continuous_subtypeVal).mem_nhds hx] with z hz
  have hz' : (z : M) ∈ c.image := hz
  simp only [Function.comp_apply, readLeftToSeam, dite_eq_left hz']
  let q := c.homeomorph.symm ⟨z, hz'⟩
  have hq : c.homeomorph q = ⟨z, hz'⟩ := c.homeomorph.apply_symm_apply _
  change seamMap c d e (q.1, normalDepthToSigned q.2) = _
  rw [seamMap_normalDepthToSigned c d e q, hq]

private theorem eventually_readRightToSeam (y : (𝓡∂ (n + 1)).boundary M × plSignedDepth)
    {x : (𝓡∂ (n + 1)).interior N} (hx : (x : N) ∈ d.image) :
    seamMap c d e ∘ readRightToSeam d e y =ᶠ[𝓝 x]
      (pushout.inr (seamInl M) (seamInr e)) ∘ Subtype.val := by
  filter_upwards [(d.image.isOpen.preimage continuous_subtypeVal).mem_nhds hx] with z hz
  have hz' : (z : N) ∈ d.image := hz
  simp only [Function.comp_apply, readRightToSeam, dite_eq_left hz']
  let q := d.homeomorph.symm ⟨z, hz'⟩
  have hq : d.homeomorph q = ⟨z, hz'⟩ := d.homeomorph.apply_symm_apply _
  change seamMap c d e (e.symm q.1, normalDepthToSignedNeg q.2) = _
  rw [seamMap_normalDepthToSignedNeg c d e q, hq]

private def readSeamToLeft (fallback : (𝓡∂ (n + 1)).interior M)
    (y : (𝓡∂ (n + 1)).boundary M × plSignedDepth) : (𝓡∂ (n + 1)).interior M :=
  if hy : 0 < (y.2 : ℝ) then
    let p : (𝓡∂ (n + 1)).boundary M × Ico (0 : ℝ) 1 := (y.1, ⟨y.2, hy.le, y.2.property.2⟩)
    ⟨c.intervalMap p, (intervalMap_mem_interior_iff c p).2 hy⟩
  else fallback

private def readSeamToRight (fallback : (𝓡∂ (n + 1)).interior N)
    (y : (𝓡∂ (n + 1)).boundary M × plSignedDepth) : (𝓡∂ (n + 1)).interior N :=
  if hy : (y.2 : ℝ) < 0 then
    let p : (𝓡∂ (n + 1)).boundary N × Ico (0 : ℝ) 1 :=
      (e y.1, ⟨-(y.2 : ℝ), (neg_pos.mpr hy).le, by linarith [y.2.property.1]⟩)
    ⟨d.intervalMap p, (intervalMap_mem_interior_iff d p).2 (neg_pos.mpr hy)⟩
  else fallback

private theorem eventually_readSeamToLeft (x : (𝓡∂ (n + 1)).interior M)
    {y : (𝓡∂ (n + 1)).boundary M × plSignedDepth} (hy : 0 < (y.2 : ℝ)) :
    ((pushout.inl (seamInl M) (seamInr e)) ∘ Subtype.val) ∘ readSeamToLeft c x =ᶠ[𝓝 y]
      seamMap c d e := by
  filter_upwards [eventually_seam_depth_pos hy] with z hz
  simp only [Function.comp_apply, readSeamToLeft, dite_eq_left hz]
  exact (seamMap_eq_inl_intervalMap c d e z hz.le).symm

private theorem eventually_readSeamToRight (x : (𝓡∂ (n + 1)).interior N)
    {y : (𝓡∂ (n + 1)).boundary M × plSignedDepth} (hy : (y.2 : ℝ) < 0) :
    ((pushout.inr (seamInl M) (seamInr e)) ∘ Subtype.val) ∘ readSeamToRight d e x =ᶠ[𝓝 y]
      seamMap c d e := by
  filter_upwards [eventually_seam_depth_neg hy] with z hz
  simp only [Function.comp_apply, readSeamToRight, dite_eq_left hz]
  exact (seamMap_eq_inr_intervalMap c d e z hz.le).symm

private theorem isPLMap_normalDepthToSigned :
    IsPLMap (𝓡∂ 1) 𝓘(ℝ) (normalDepthToSigned : normalIioOpens 1 → plSignedDepth) := by
  let A : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  refine isPLMap_opens_of_isPLOn (U := normalIioOpens 1) (V := plSignedDepth)
    ?_ (isPLOn_continuousAffineMap A.toContinuousAffineMap univ) ?_
  · exact (continuous_subtypeVal.comp (homeomorphNormalIioOpens 1).continuous).subtype_mk _
  · intro t
    change (homeomorphNormalIioOpens 1 t : ℝ) = _
    rw [coe_homeomorphNormalIioOpens]
    rfl

private theorem isPLMap_normalDepthToSignedNeg :
    IsPLMap (𝓡∂ 1) 𝓘(ℝ) (normalDepthToSignedNeg : normalIioOpens 1 → plSignedDepth) := by
  let A : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  refine isPLMap_opens_of_isPLOn (U := normalIioOpens 1) (V := plSignedDepth)
    ?_ (isPLOn_continuousAffineMap (-A).toContinuousAffineMap univ) ?_
  · exact (continuous_subtypeVal.comp (homeomorphNormalIioOpens 1).continuous).neg.subtype_mk _
  · intro t
    change -(homeomorphNormalIioOpens 1 t : ℝ) = _
    rw [coe_homeomorphNormalIioOpens]
    rfl

private def normalFromSignedDepth (t : plSignedDepth) : normalIioOpens 1 :=
  (homeomorphNormalIioOpens 1).symm ⟨|(t : ℝ)|, abs_nonneg _, abs_lt.2 t.property⟩

private theorem isPLMap_normalFromSignedDepth :
    IsPLMap 𝓘(ℝ) (𝓡∂ 1) normalFromSignedDepth := by
  let A : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) := (PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 ↦ ℝ).symm
  have hAbs : IsPLOn (fun t : ℝ => |t|) univ := by
    refine ((isPLOn_unsignedNormalDepth (n := 0) univ).comp
      (isPLOn_continuousAffineMap A.toContinuousLinearMap.toContinuousAffineMap univ)
      (fun _ _ => mem_univ _)).congr ?_
    intro t _
    simp [A]
  have hPL : IsPLOn (fun t : ℝ => A |t|) univ :=
    (isPLOn_continuousAffineMap A.toContinuousLinearMap.toContinuousAffineMap univ).comp
      hAbs (fun _ _ => mem_univ _)
  refine isPLMap_opens_of_isPLOn (U := plSignedDepth) (V := normalIioOpens 1)
    ((homeomorphNormalIioOpens 1).symm.continuous.comp
      ((continuous_abs.comp continuous_subtypeVal).subtype_mk _)) hPL ?_
  intro t
  simp only [normalFromSignedDepth, coe_homeomorphNormalIioOpens_symm,
    modelWithCornersSelf_coe, id_eq]
  change (normalRay |(t : ℝ)|).val = A |(t : ℝ)|
  ext i
  rw [Subsingleton.elim i 0]
  simp [A]

private theorem normalFromSignedDepth_of_nonneg (t : plSignedDepth) (ht : 0 ≤ (t : ℝ)) :
    normalFromSignedDepth t =
      (homeomorphNormalIioOpens 1).symm ⟨t, ht, t.property.2⟩ := by
  apply congrArg (homeomorphNormalIioOpens 1).symm
  exact Subtype.ext (abs_of_nonneg ht)

private theorem normalFromSignedDepth_of_nonpos (t : plSignedDepth) (ht : (t : ℝ) ≤ 0) :
    normalFromSignedDepth t =
      (homeomorphNormalIioOpens 1).symm
        ⟨-(t : ℝ), neg_nonneg.mpr ht, by linarith [t.property.1]⟩ := by
  apply congrArg (homeomorphNormalIioOpens 1).symm
  exact Subtype.ext (abs_of_nonpos ht)

private theorem isPLMapAt_readLeftToSeam
    (fallback : (𝓡∂ (n + 1)).boundary M × plSignedDepth)
    {x : (𝓡∂ (n + 1)).interior M} (hx : (x : M) ∈ c.image) :
    let := plCylinderChartedSpace (n := n) (M := M)
    IsPLMapAt (𝓡 (n + 1)) (𝓡 (n + 1)) (readLeftToSeam c fallback) x := by
  let := plCylinderChartedSpace (n := n) (M := M)
  have hprod := (isPLMap_id (I := 𝓡 n)
    (M := (𝓡∂ (n + 1)).boundary M)).prodMap isPLMap_normalDepthToSigned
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
    (fallback : (𝓡∂ (n + 1)).boundary M × plSignedDepth)
    {x : (𝓡∂ (n + 1)).interior N} (hx : (x : N) ∈ d.image) :
    let := plCylinderChartedSpace (n := n) (M := M)
    IsPLMapAt (𝓡 (n + 1)) (𝓡 (n + 1)) (readRightToSeam d e fallback) x := by
  let := plCylinderChartedSpace (n := n) (M := M)
  have hcomp := (he.prodMap isPLMap_normalDepthToSignedNeg).comp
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
    {y : (𝓡∂ (n + 1)).boundary M × plSignedDepth} (hy : 0 < (y.2 : ℝ)) :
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
    {y : (𝓡∂ (n + 1)).boundary M × plSignedDepth} (hy : (y.2 : ℝ) < 0) :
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

private instance Piece.instChartedSpace (j : Piece) :
    ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) (Piece.carrier n M N j) :=
  match j with
  | .left => inferInstanceAs (ChartedSpace _ ((𝓡∂ (n + 1)).interior M))
  | .right => inferInstanceAs (ChartedSpace _ ((𝓡∂ (n + 1)).interior N))
  | .seam => plCylinderChartedSpace (n := n) (M := M)

private instance Piece.instHasGroupoid
    [HasGroupoid M (PLGroupoid (𝓡∂ (n + 1)))]
    [HasGroupoid N (PLGroupoid (𝓡∂ (n + 1)))] (j : Piece) :
    HasGroupoid (Piece.carrier n M N j) (PLGroupoid (𝓡 (n + 1))) :=
  match j with
  | .left => inferInstanceAs (HasGroupoid ((𝓡∂ (n + 1)).interior M) (PLGroupoid (𝓡 (n + 1))))
  | .right => inferInstanceAs (HasGroupoid ((𝓡∂ (n + 1)).interior N) (PLGroupoid (𝓡 (n + 1))))
  | .seam => hasGroupoid_PLGroupoid_plCylinderChartedSpace (n := n) (M := M)

/-- The Euclidean atlas of the open interiors and the signed seam cylinder
on the native boundary pushout. -/
@[instance_reducible]
public def chartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) (BoundaryPushout e) :=
  chartedSpaceOfIsOpenEmbedding (isOpenEmbedding_pieceMap c d e) (exists_pieceMap_eq c d e)

private theorem pieceMap_left_ne_right (x : (𝓡∂ (n + 1)).interior M)
    (y : (𝓡∂ (n + 1)).interior N) : pieceMap c d e .left x ≠ pieceMap c d e .right y := by
  intro h
  simp only [pieceMap, Set.domRestrict_apply] at h
  exact disjoint_left.1 (disjoint_image_inl_interior_image_inr_interior e)
    ⟨x, x.property, rfl⟩ ⟨y, y.property, h.symm⟩

private def HasPLTransition {j k : Piece} (x : Piece.carrier n M N j) : Prop :=
  ∃ T : Piece.carrier n M N j → Piece.carrier n M N k,
    IsPLMapAt (𝓡 (n + 1)) (𝓡 (n + 1)) T x ∧
      pieceMap c d e k ∘ T =ᶠ[𝓝 x] pieceMap c d e j

private theorem exists_transition_of_seam
    (hleft : ∀ (x : Piece.carrier n M N .left) (y : Piece.carrier n M N .seam),
      pieceMap c d e .left x = pieceMap c d e .seam y →
        HasPLTransition c d e (k := .seam) x ∧ HasPLTransition c d e (k := .left) y)
    (hright : ∀ (x : Piece.carrier n M N .right) (y : Piece.carrier n M N .seam),
      pieceMap c d e .right x = pieceMap c d e .seam y →
        HasPLTransition c d e (k := .seam) x ∧ HasPLTransition c d e (k := .right) y)
    (j k : Piece) (x : Piece.carrier n M N j) (y : Piece.carrier n M N k)
    (hxy : pieceMap c d e j x = pieceMap c d e k y) :
    HasPLTransition c d e (k := k) x := by
  cases j <;> cases k
  case left.left | right.right | seam.seam => exact ⟨id, isPLMap_id.isPLMapAt x, .rfl⟩
  case left.right => exact (pieceMap_left_ne_right c d e x y hxy).elim
  case right.left => exact (pieceMap_left_ne_right c d e y x hxy.symm).elim
  case left.seam => exact (hleft x y hxy).1
  case right.seam => exact (hright x y hxy).1
  case seam.left => exact (hleft y x hxy.symm).2
  case seam.right => exact (hright y x hxy.symm).2

private theorem hasGroupoid_of_seam_transitions
    [HasGroupoid M (PLGroupoid (𝓡∂ (n + 1)))]
    [HasGroupoid N (PLGroupoid (𝓡∂ (n + 1)))]
    (hleft : ∀ (x : Piece.carrier n M N .left) (y : Piece.carrier n M N .seam),
      pieceMap c d e .left x = pieceMap c d e .seam y →
        HasPLTransition c d e (k := .seam) x ∧ HasPLTransition c d e (k := .left) y)
    (hright : ∀ (x : Piece.carrier n M N .right) (y : Piece.carrier n M N .seam),
      pieceMap c d e .right x = pieceMap c d e .seam y →
        HasPLTransition c d e (k := .seam) x ∧ HasPLTransition c d e (k := .right) y) :
    let := chartedSpace c d e
    HasGroupoid (BoundaryPushout e) (PLGroupoid (𝓡 (n + 1))) :=
  hasGroupoid_PLGroupoid_chartedSpaceOfIsOpenEmbedding (isOpenEmbedding_pieceMap c d e)
    (exists_pieceMap_eq c d e) (exists_transition_of_seam c d e hleft hright)

/-- The native full-boundary pushout of two PL collars along a PL boundary homeomorphism
has a PL atlas in the Euclidean model. -/
public theorem hasGroupoid_PLGroupoid_chartedSpace
    [HasGroupoid M (PLGroupoid (𝓡∂ (n + 1)))]
    [HasGroupoid N (PLGroupoid (𝓡∂ (n + 1)))]
    (he : IsPLMap (𝓡 n) (𝓡 n) e) :
    let := chartedSpace c d e
    HasGroupoid (BoundaryPushout e) (PLGroupoid (𝓡 (n + 1))) := by
  apply hasGroupoid_of_seam_transitions c d e
  · intro x y hxy
    change (𝓡∂ (n + 1)).interior M at x
    change (𝓡∂ (n + 1)).boundary M × plSignedDepth at y
    change pushout.inl (seamInl M) (seamInr e) (x : M) = seamMap c d e y at hxy
    have hx := mem_leftCollar_of_seam_eq_inl c d e hxy.symm
    have hy := seam_depth_pos_of_eq_inl c d e hxy.symm
    exact ⟨⟨readLeftToSeam c y, isPLMapAt_readLeftToSeam c y hx,
      eventually_readLeftToSeam c d e y hx⟩,
      ⟨readSeamToLeft c x, isPLMapAt_readSeamToLeft c x hy,
        eventually_readSeamToLeft c d e x hy⟩⟩
  · intro x y hxy
    change (𝓡∂ (n + 1)).interior N at x
    change (𝓡∂ (n + 1)).boundary M × plSignedDepth at y
    change pushout.inr (seamInl M) (seamInr e) (x : N) = seamMap c d e y at hxy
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
