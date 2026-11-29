/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Smooth
public import TauCeti.Topology.Category.TopCat.OpenEmbedding
import TauCeti.Topology.ContinuousMap.Glue.ClosedEmbeddings
import TauCeti.Topology.Category.TopCat.Pushout
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Collars of a seam in a pushout

Two collars of the attaching maps of a topological pushout give an open cylindrical neighborhood
of the seam. Positive normal coordinates come from the left piece and negative coordinates from
the right piece. At depth zero the formulas coincide by the pushout square. Distinct boundary
types can be compared by reparametrizing one collar along the prescribed seam homeomorphism.

* `TauCeti.IsCollar.glueHomeomorph` identifies the signed cylinder with an open subset of
  the pushout of two collared attaching maps.
* `TauCeti.SmoothCollar.compare` extends a seam diffeomorphism to the two collar images.
* `TauCeti.SmoothCollar.glueHomeomorph` uses the actual boundary types and given smooth
  collars on two bordered manifolds.
* `TauCeti.SmoothCollar.compl_seam_eq_union_interiors` identifies the complement of the seam
  with the union of the two open embedded interiors.
-/

public noncomputable section

open CategoryTheory Limits Set Topology
open scoped ContDiff Manifold

namespace TauCeti.IsCollar

/-- Include a collar cylinder as the nonnegative half of the signed cylinder. -/
def signedInl {S : Type*} (p : S × Ico (0 : ℝ) 1) : S × Ioo (-1 : ℝ) 1 :=
  (p.1, ⟨p.2, (by norm_num : (-1 : ℝ) < 0).trans_le p.2.property.1, p.2.property.2⟩)

/-- Include a collar cylinder as the nonpositive half of the signed cylinder. -/
def signedInr {S : Type*} (p : S × Ico (0 : ℝ) 1) : S × Ioo (-1 : ℝ) 1 :=
  (p.1, ⟨-(p.2 : ℝ), by linarith [p.2.property.2], by linarith [p.2.property.1]⟩)

private theorem signedInl_isClosedEmbedding {S : Type*} [TopologicalSpace S] :
    IsClosedEmbedding (signedInl (S := S)) := by
  let h : Ico (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 1 := fun _ ht ↦
    ⟨(by norm_num : (-1 : ℝ) < 0).trans_le ht.1, ht.2⟩
  have hclosed : IsClosed {t : Ioo (-1 : ℝ) 1 | (t : ℝ) ∈ Ico 0 1} := by
    have hpre : {t : Ioo (-1 : ℝ) 1 | (t : ℝ) ∈ Ico 0 1} = Subtype.val ⁻¹' Ici (0 : ℝ) := by
      ext t
      exact ⟨fun ht ↦ ht.1, fun ht ↦ ⟨ht, t.property.2⟩⟩
    rw [hpre]
    exact isClosed_Ici.preimage continuous_subtypeVal
  exact IsClosedEmbedding.id.prodMap ⟨.inclusion h, by rwa [range_inclusion]⟩

private def signedReflection : Ioo (-1 : ℝ) 1 ≃ₜ Ioo (-1 : ℝ) 1 where
  toFun t := ⟨-(t : ℝ), by linarith [t.property.2], by linarith [t.property.1]⟩
  invFun t := ⟨-(t : ℝ), by linarith [t.property.2], by linarith [t.property.1]⟩
  left_inv t := Subtype.ext (neg_neg (t : ℝ))
  right_inv t := Subtype.ext (neg_neg (t : ℝ))
  continuous_toFun := (continuous_neg.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_neg.comp continuous_subtypeVal).subtype_mk _

private theorem signedInr_isClosedEmbedding {S : Type*} [TopologicalSpace S] :
    IsClosedEmbedding (signedInr (S := S)) :=
  (IsClosedEmbedding.id.prodMap signedReflection.isClosedEmbedding).comp signedInl_isClosedEmbedding

private theorem signed_range_union {S : Type*} :
    range (signedInl (S := S)) ∪ range signedInr = univ := by
  refine Set.eq_univ_of_forall ?_
  intro p
  by_cases h : 0 ≤ (p.2 : ℝ)
  · exact Or.inl ⟨(p.1, ⟨p.2, h, p.2.property.2⟩), rfl⟩
  · refine Or.inr ⟨(p.1, ⟨-(p.2 : ℝ), by linarith, by linarith [p.2.property.1]⟩), ?_⟩
    exact Prod.ext rfl (Subtype.ext (neg_neg (p.2 : ℝ)))

private theorem eq_zero_of_signedInl_eq_signedInr {S : Type*}
    {p q : S × Ico (0 : ℝ) 1} (h : signedInl p = signedInr q) :
    p.1 = q.1 ∧ (p.2 : ℝ) = 0 ∧ (q.2 : ℝ) = 0 := by
  have ht : (p.2 : ℝ) = -(q.2 : ℝ) := congrArg (fun x ↦ (x.2 : ℝ)) h
  exact ⟨congrArg (fun x : S × Ioo (-1 : ℝ) 1 ↦ x.1) h,
    by linarith [p.2.property.1, q.2.property.1],
    by linarith [p.2.property.1, q.2.property.1]⟩

universe u

variable {S X Y P : TopCat.{u}} {f : S ⟶ X} {g : S ⟶ Y} {j : X ⟶ P} {k : Y ⟶ P}
  {c : S × Ico (0 : ℝ) 1 → X} {d : S × Ico (0 : ℝ) 1 → Y}
  (sq : IsPushout f g j k) (hc : IsCollar f c) (hd : IsCollar g d)

include sq hc hd in
private theorem agree_on_signed_halves (p q : S × Ico (0 : ℝ) 1)
    (hpq : signedInl p = signedInr q) : j (c p) = k (d q) := by
  obtain ⟨h₁, h₂, h₃⟩ := eq_zero_of_signedInl_eq_signedInr hpq
  have hz (a : S × Ico (0 : ℝ) 1) (ha : (a.2 : ℝ) = 0) :
      a = (a.1, ⟨0, by norm_num⟩) := Prod.ext rfl (Subtype.ext ha)
  rw [hz p h₂, hz q h₃, hc.apply_zero, hd.apply_zero, h₁, sq.w_apply]

/-- The two collars in a pushout, read as a single signed cylinder using the actual inclusions
of the two pieces. -/
def glue (sq : IsPushout f g j k) (hc : IsCollar f c) (hd : IsCollar g d) :
    C(S × Ioo (-1 : ℝ) 1, P) :=
  ContinuousMap.glueClosedEmbeddings
    ⟨j ∘ c, j.hom.continuous.comp hc.isOpenEmbedding.continuous⟩
    ⟨k ∘ d, k.hom.continuous.comp hd.isOpenEmbedding.continuous⟩
    signedInl_isClosedEmbedding signedInr_isClosedEmbedding signed_range_union
    (agree_on_signed_halves sq hc hd)

/-- The nonnegative half of the signed cylinder is the original first collar in the pushout. -/
@[simp] theorem glue_signedInl (p : S × Ico (0 : ℝ) 1) :
    glue sq hc hd (signedInl p) = j (c p) :=
  ContinuousMap.glueClosedEmbeddings_apply_left _ _ _ _ _ _ p

/-- The nonpositive half of the signed cylinder is the original second collar in the pushout. -/
@[simp] theorem glue_signedInr (p : S × Ico (0 : ℝ) 1) :
    glue sq hc hd (signedInr p) = k (d p) :=
  ContinuousMap.glueClosedEmbeddings_apply_right _ _ _ _ _ _ p

include sq hc hd in
private theorem signed_halves_eq_of_glue_eq {p q : S × Ico (0 : ℝ) 1}
    (h : j (c p) = k (d q)) : signedInl p = signedInr q := by
  obtain ⟨x, hx, hy⟩ :=
    (Types.pushoutCocone_inl_eq_inr_iff_of_isColimit
      ((forget TopCat).map_isPushout sq).isColimit hc.injective (c p) (d q)).1 h
  have hp := hc.isOpenEmbedding.injective ((hc.apply_zero x).trans hx)
  have hq := hd.isOpenEmbedding.injective ((hd.apply_zero x).trans hy)
  rw [← hp, ← hq]
  exact Prod.ext rfl (Subtype.ext (by simp [signedInl, signedInr]))

include sq hd in
private theorem pushout_inl_injective : Function.Injective j :=
  Types.pushoutCocone_inr_injective_of_isColimit
    ((forget TopCat).map_isPushout sq.flip).isColimit hd.injective

include sq hc in
private theorem pushout_inr_injective : Function.Injective k :=
  Types.pushoutCocone_inr_injective_of_isColimit
    ((forget TopCat).map_isPushout sq).isColimit hc.injective

private theorem exists_signedInl_of_glue_eq (p : S × Ioo (-1 : ℝ) 1) {x : X}
    (h : glue sq hc hd p = j x) : ∃ y, signedInl y = p ∧ c y = x := by
  obtain ⟨q, rfl⟩ | ⟨q, rfl⟩ := signed_range_union.symm ▸ mem_univ p
  · exact ⟨q, rfl, pushout_inl_injective sq hd (by simpa using h)⟩
  rw [glue_signedInr] at h
  obtain ⟨a, ha, _⟩ :=
    (Types.pushoutCocone_inl_eq_inr_iff_of_isColimit
      ((forget TopCat).map_isPushout sq).isColimit hc.injective x (d q)).1 h.symm
  let y : S × Ico (0 : ℝ) 1 := (a, ⟨0, by norm_num⟩)
  have hy : c y = x := (hc.apply_zero a).trans ha
  exact ⟨y, signed_halves_eq_of_glue_eq sq hc hd ((congrArg j hy).trans h.symm), hy⟩

private theorem exists_signedInr_of_glue_eq (p : S × Ioo (-1 : ℝ) 1) {x : Y}
    (h : glue sq hc hd p = k x) : ∃ y, signedInr y = p ∧ d y = x := by
  obtain ⟨q, rfl⟩ | ⟨q, rfl⟩ := signed_range_union.symm ▸ mem_univ p
  · rw [glue_signedInl] at h
    obtain ⟨a, _, ha⟩ :=
      (Types.pushoutCocone_inl_eq_inr_iff_of_isColimit
        ((forget TopCat).map_isPushout sq).isColimit hc.injective (c q) x).1 h
    let y : S × Ico (0 : ℝ) 1 := (a, ⟨0, by norm_num⟩)
    have hy : d y = x := (hd.apply_zero a).trans ha
    exact ⟨y, (signed_halves_eq_of_glue_eq sq hc hd (h.trans (congrArg k hy).symm)).symm, hy⟩
  · exact ⟨q, rfl, pushout_inr_injective sq hc (by simpa using h)⟩

/-- The signed collar cylinder embeds as an open neighborhood in the pushout. -/
theorem isOpenEmbedding_glue : IsOpenEmbedding (glue sq hc hd) := by
  refine .of_continuous_injective_isOpenMap (glue sq hc hd).continuous ?_ ?_
  · intro p q hpq
    obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := signed_range_union.symm ▸ mem_univ p
    · obtain ⟨y, rfl, hy⟩ := exists_signedInl_of_glue_eq sq hc hd q
        (hpq.symm.trans (glue_signedInl sq hc hd x))
      exact congrArg signedInl (hc.isOpenEmbedding.injective hy).symm
    · obtain ⟨y, rfl, hy⟩ := exists_signedInr_of_glue_eq sq hc hd q
        (hpq.symm.trans (glue_signedInr sq hc hd x))
      exact congrArg signedInr (hd.isOpenEmbedding.injective hy).symm
  · intro U hU
    have hj : j ⁻¹' (glue sq hc hd '' U) = c '' (signedInl ⁻¹' U) := by
      ext x
      constructor
      · rintro ⟨p, hp, heq⟩
        obtain ⟨y, hy, hy'⟩ := exists_signedInl_of_glue_eq sq hc hd p heq
        exact ⟨y, by simpa only [mem_preimage, hy] using hp, hy'⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨signedInl y, hy, glue_signedInl sq hc hd y⟩
    have hk : k ⁻¹' (glue sq hc hd '' U) = d '' (signedInr ⁻¹' U) := by
      ext x
      constructor
      · rintro ⟨p, hp, heq⟩
        obtain ⟨y, hy, hy'⟩ := exists_signedInr_of_glue_eq sq hc hd p heq
        exact ⟨y, by simpa only [mem_preimage, hy] using hp, hy'⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨signedInr y, hy, glue_signedInr sq hc hd y⟩
    rw [← isClosed_compl_iff, TauCeti.TopCat.isClosed_iff_of_isPushout sq,
      preimage_compl, preimage_compl, hj, hk, isClosed_compl_iff, isClosed_compl_iff]
    exact ⟨hc.isOpenEmbedding.isOpenMap _ (hU.preimage signedInl_isClosedEmbedding.continuous),
      hd.isOpenEmbedding.isOpenMap _ (hU.preimage signedInr_isClosedEmbedding.continuous)⟩

/-- The open neighborhood occupied by the two collars in the pushout. -/
def opensGlue : TopologicalSpace.Opens P :=
  ⟨range (glue sq hc hd), (isOpenEmbedding_glue sq hc hd).isOpen_range⟩

/-- The signed collar as a homeomorphism onto its open seam neighborhood. -/
def glueHomeomorph : S × Ioo (-1 : ℝ) 1 ≃ₜ opensGlue sq hc hd :=
  (isOpenEmbedding_glue sq hc hd).isEmbedding.toHomeomorph

/-- The homeomorphism uses the actual pushout inclusions on both collar halves. -/
@[simp] theorem coe_glueHomeomorph_apply (p : S × Ioo (-1 : ℝ) 1) :
    (glueHomeomorph sq hc hd p : P) = glue sq hc hd p := (rfl)

/-- The open seam neighborhood is precisely the union of the two original collar images. -/
theorem coe_opensGlue :
    (opensGlue sq hc hd : Set P) = j '' range c ∪ k '' range d := by
  change range (glue sq hc hd) = _
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨q, rfl⟩ | ⟨q, rfl⟩ := signed_range_union.symm ▸ mem_univ p
    · exact Or.inl ⟨c q, mem_range_self q, (glue_signedInl sq hc hd q).symm⟩
    · exact Or.inr ⟨d q, mem_range_self q, (glue_signedInr sq hc hd q).symm⟩
  · rintro (⟨_, ⟨p, rfl⟩, rfl⟩ | ⟨_, ⟨p, rfl⟩, rfl⟩)
    · exact ⟨signedInl p, glue_signedInl sq hc hd p⟩
    · exact ⟨signedInr p, glue_signedInr sq hc hd p⟩

end TauCeti.IsCollar

namespace TauCeti.SmoothCollar

open _root_.TauCeti.EuclideanHalfSpace

universe u

variable {n : ℕ} {a b : ℕ∞ω} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [ChartedSpace (EuclideanHalfSpace (n + 1)) N]

/-- The first attaching map for a pushout of two bordered manifolds along their boundaries. -/
@[expose] def seamInl (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] :
    TopCat.of ((𝓡∂ (n + 1)).boundary M) ⟶ TopCat.of M :=
  TopCat.ofHom (ContinuousMap.subtypeVal _)

/-- The second attaching map applies the prescribed seam identification before inclusion. -/
@[expose] def seamInr (e : ((𝓡∂ (n + 1)).boundary M) ≃ₜ ((𝓡∂ (n + 1)).boundary N)) :
    TopCat.of ((𝓡∂ (n + 1)).boundary M) ⟶ TopCat.of N :=
  TopCat.ofHom ⟨Subtype.val ∘ e, continuous_subtypeVal.comp e.continuous⟩

/-- The topological pushout of two bordered manifolds along a prescribed boundary identification. -/
abbrev BoundaryPushout (e : ((𝓡∂ (n + 1)).boundary M) ≃ₜ ((𝓡∂ (n + 1)).boundary N)) : TopCat :=
  pushout (seamInl (n := n) M) (seamInr e)

section Interior

variable (e : ((𝓡∂ (n + 1)).boundary M) ≃ₜ ((𝓡∂ (n + 1)).boundary N))

private theorem range_seamInl : range (seamInl (n := n) M) = (𝓡∂ (n + 1)).boundary M :=
  Subtype.range_val

private theorem range_seamInr : range (seamInr e) = (𝓡∂ (n + 1)).boundary N := by
  rw [show (seamInr e : (TopCat.of ((𝓡∂ (n + 1)).boundary M)) → N) =
    Subtype.val ∘ e from rfl, range_comp, e.surjective.range_eq, image_univ, Subtype.range_val]

/-- The inclusion of the first interior is an open embedding into the boundary pushout. -/
theorem isOpenEmbedding_inl_interior :
    IsOpenEmbedding (((𝓡∂ (n + 1)).interior M).domRestrict
      (pushout.inl (seamInl M) (seamInr e))) := by
  have hc : IsClosed (range (seamInl (n := n) M)) := by
    rw [range_seamInl (n := n) (M := M)]
    exact (𝓡∂ (n + 1)).isClosed_boundary_of_finiteDimensional M
  have h := TauCeti.TopCat.isOpenEmbedding_domRestrict_compl_range_of_isPushout
    (IsPushout.of_hasPushout (seamInl M) (seamInr e)).flip hc
  change IsOpenEmbedding ((range (seamInl (n := n) M))ᶜ.domRestrict
    (pushout.inl (seamInl M) (seamInr e))) at h
  rwa [range_seamInl (n := n) (M := M), ModelWithCorners.compl_boundary] at h

/-- The inclusion of the second interior is an open embedding into the boundary pushout. -/
theorem isOpenEmbedding_inr_interior :
    IsOpenEmbedding (((𝓡∂ (n + 1)).interior N).domRestrict
      (pushout.inr (seamInl M) (seamInr e))) := by
  have hc : IsClosed (range (seamInr e)) := by
    rw [range_seamInr e]
    exact (𝓡∂ (n + 1)).isClosed_boundary_of_finiteDimensional N
  have h := TauCeti.TopCat.isOpenEmbedding_domRestrict_compl_range_of_isPushout
    (IsPushout.of_hasPushout (seamInl M) (seamInr e)) hc
  change IsOpenEmbedding ((range (seamInr e))ᶜ.domRestrict
    (pushout.inr (seamInl M) (seamInr e))) at h
  rwa [range_seamInr e, ModelWithCorners.compl_boundary] at h

/-- The first interior is precisely the complement of the image of the entire second piece. -/
theorem image_inl_interior :
    pushout.inl (seamInl M) (seamInr e) '' (𝓡∂ (n + 1)).interior M =
      (range (pushout.inr (seamInl M) (seamInr e)))ᶜ := by
  have h := TauCeti.TopCat.image_compl_range_of_isPushout
    (IsPushout.of_hasPushout (seamInl M) (seamInr e)).flip
  change pushout.inl (seamInl M) (seamInr e) '' (range (seamInl (n := n) M))ᶜ = _ at h
  rwa [range_seamInl, ModelWithCorners.compl_boundary] at h

/-- The second interior is precisely the complement of the image of the entire first piece. -/
theorem image_inr_interior :
    pushout.inr (seamInl M) (seamInr e) '' (𝓡∂ (n + 1)).interior N =
      (range (pushout.inl (seamInl M) (seamInr e)))ᶜ := by
  have h := TauCeti.TopCat.image_compl_range_of_isPushout
    (IsPushout.of_hasPushout (seamInl M) (seamInr e))
  change pushout.inr (seamInl M) (seamInr e) '' (range (seamInr e))ᶜ = _ at h
  rwa [range_seamInr, ModelWithCorners.compl_boundary] at h

/-- The two closed pieces meet exactly along the image of the identified boundaries. -/
theorem range_inl_inter_range_inr :
    range (pushout.inl (seamInl M) (seamInr e)) ∩ range (pushout.inr (seamInl M) (seamInr e)) =
      range (fun x : (𝓡∂ (n + 1)).boundary M ↦ pushout.inl (seamInl M) (seamInr e) (x : M)) := by
  let sq := IsPushout.of_hasPushout (seamInl M) (seamInr e)
  ext z
  constructor
  · rintro ⟨⟨x, rfl⟩, y, hy⟩
    obtain ⟨s, hs, _⟩ := (Types.pushoutCocone_inl_eq_inr_iff_of_isColimit
      ((forget TopCat).map_isPushout sq).isColimit Subtype.val_injective x y).1 hy.symm
    exact ⟨s, congrArg (pushout.inl (seamInl M) (seamInr e)) hs⟩
  · rintro ⟨s, rfl⟩
    exact ⟨mem_range_self _, e s, (sq.w_apply s).symm⟩

/-- The two interior images are disjoint in the boundary pushout. -/
theorem disjoint_interior_images :
    Disjoint
      (pushout.inl (seamInl M) (seamInr e) '' (𝓡∂ (n + 1)).interior M)
      (pushout.inr (seamInl M) (seamInr e) '' (𝓡∂ (n + 1)).interior N) := by
  rw [image_inl_interior]
  exact disjoint_compl_left_iff_subset.mpr (image_subset_range _ _)

/-- The complement of the seam is the union of the two open interiors. -/
theorem compl_seam_eq_union_interiors :
    (range (fun x : (𝓡∂ (n + 1)).boundary M ↦ pushout.inl (seamInl M) (seamInr e) (x : M)))ᶜ =
      (pushout.inl (seamInl M) (seamInr e) '' (𝓡∂ (n + 1)).interior M) ∪
        (pushout.inr (seamInl M) (seamInr e) '' (𝓡∂ (n + 1)).interior N) := by
  rw [← range_inl_inter_range_inr, compl_inter, image_inl_interior, image_inr_interior, union_comm]

end Interior

section Comparison

variable (c : SmoothCollar n a M) (d : SmoothCollar n a N)
  (e : (𝓡∂ (n + 1)).boundary M ≃ₘ^a⟮𝓡 n, 𝓡 n⟯ (𝓡∂ (n + 1)).boundary N)

/-- The prescribed seam diffeomorphism identifies the two original collar neighborhoods,
preserving inward depth. In the signed cylinder the same depth has opposite signs on the two
pieces. -/
def compare : c.opensRange ≃ₘ^a⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ d.opensRange :=
  c.diffeomorphOpensRange.symm.trans
    ((e.prodCongr (Diffeomorph.refl (𝓡∂ 1) (normalIioOpens 1) a)).trans d.diffeomorphOpensRange)

/-- In collar coordinates the comparison changes the seam point and keeps the inward depth. -/
@[simp] theorem compare_apply_collar (p : (𝓡∂ (n + 1)).boundary M × normalIioOpens 1) :
    (compare c d e (c.diffeomorphOpensRange p) : N) = d (e p.1, p.2) := by
  simp [compare]
  rfl

/-- The comparison extends the prescribed identification on the seam itself. -/
@[simp] theorem compare_apply_boundary (x : (𝓡∂ (n + 1)).boundary M) :
    (compare c d e ⟨x, c.mem_opensRange.2 ⟨_, c.apply_zero x⟩⟩ : N) = (e x : N) := by
  have hx : c.diffeomorphOpensRange (x, normalIioOpensZero one_pos) =
      ⟨x, c.mem_opensRange.2 ⟨_, c.apply_zero x⟩⟩ := Subtype.ext (by simp)
  rw [← hx, compare_apply_collar, d.apply_zero]

end Comparison

variable (c : SmoothCollar n a M) (d : SmoothCollar n b N)
  (e : ((𝓡∂ (n + 1)).boundary M) ≃ₜ ((𝓡∂ (n + 1)).boundary N))

private theorem isCollar_seamInl :
    IsCollar (seamInl (n := n) M) (c ∘ Prod.map id (homeomorphNormalIioOpens 1).symm) :=
  c.isCollar

private theorem isCollar_seamInr :
    IsCollar (seamInr e) (d ∘ Prod.map e (homeomorphNormalIioOpens 1).symm) :=
  d.isCollar.comp_isOpenEmbedding e.isOpenEmbedding

/-- The open neighborhood of the seam supplied by the two smooth collars. -/
def opensGlue : TopologicalSpace.Opens (BoundaryPushout e) :=
  IsCollar.opensGlue (IsPushout.of_hasPushout (seamInl M) (seamInr e))
    (isCollar_seamInl c) (isCollar_seamInr d e)

/-- A single signed collar for the two actual pieces of the boundary pushout. A prescribed smooth
seam diffeomorphism can be used through its underlying homeomorphism. -/
def glueHomeomorph : ((𝓡∂ (n + 1)).boundary M) × Ioo (-1 : ℝ) 1 ≃ₜ opensGlue c d e :=
  IsCollar.glueHomeomorph (IsPushout.of_hasPushout (seamInl M) (seamInr e))
    (isCollar_seamInl c) (isCollar_seamInr d e)

/-- Positive depth uses the original first collar and the first pushout inclusion. -/
@[simp] theorem glueHomeomorph_signedInl (p : ((𝓡∂ (n + 1)).boundary M) × Ico (0 : ℝ) 1) :
    (glueHomeomorph c d e (IsCollar.signedInl p) : BoundaryPushout e) =
      pushout.inl (seamInl M) (seamInr e) (c (p.1, (homeomorphNormalIioOpens 1).symm p.2)) := by
  exact (IsCollar.coe_glueHomeomorph_apply (IsPushout.of_hasPushout (seamInl M) (seamInr e))
    (isCollar_seamInl c) (isCollar_seamInr d e) _).trans
      (IsCollar.glue_signedInl (IsPushout.of_hasPushout (seamInl M) (seamInr e))
        (isCollar_seamInl c) (isCollar_seamInr d e) p)

/-- Negative depth uses the identified boundary point in the original second collar. -/
@[simp] theorem glueHomeomorph_signedInr (p : ((𝓡∂ (n + 1)).boundary M) × Ico (0 : ℝ) 1) :
    (glueHomeomorph c d e (IsCollar.signedInr p) : BoundaryPushout e) =
      pushout.inr (seamInl M) (seamInr e) (d (e p.1, (homeomorphNormalIioOpens 1).symm p.2)) := by
  exact (IsCollar.coe_glueHomeomorph_apply (IsPushout.of_hasPushout (seamInl M) (seamInr e))
    (isCollar_seamInl c) (isCollar_seamInr d e) _).trans
      (IsCollar.glue_signedInr (IsPushout.of_hasPushout (seamInl M) (seamInr e))
        (isCollar_seamInl c) (isCollar_seamInr d e) p)

/-- The seam is the zero section of the common signed collar as read from the first piece. -/
theorem mem_opensGlue_seam (x : (𝓡∂ (n + 1)).boundary M) :
    pushout.inl (seamInl M) (seamInr e) (x : M) ∈ opensGlue c d e := by
  let p : ((𝓡∂ (n + 1)).boundary M) × Ico (0 : ℝ) 1 := (x, ⟨0, by norm_num⟩)
  have hz := glueHomeomorph_signedInl c d e p
  rw [show c (p.1, (homeomorphNormalIioOpens 1).symm p.2) = (x : M) from by simp [p]] at hz
  exact hz ▸ (glueHomeomorph c d e (IsCollar.signedInl p)).property

end TauCeti.SmoothCollar
