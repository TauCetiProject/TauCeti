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

/-!
# Collars of a seam in a pushout

Two collars of the attaching maps of a topological pushout give an open cylindrical neighborhood
of the seam. Positive normal coordinates come from the left piece and negative coordinates from
the right piece. At depth zero the formulas coincide by the pushout square. Distinct boundary
types can be compared by reparametrizing one collar along the prescribed seam homeomorphism.

* `TauCeti.IsCollar.glueHomeomorph` identifies the signed cylinder with an open subset of
  the pushout of two collared attaching maps.
* `TauCeti.SmoothCollar.opensRangeDiffeomorph` extends a seam diffeomorphism to the two
  collar images.
* `TauCeti.SmoothCollar.glueHomeomorph` uses the actual boundary types and given smooth
  collars on two bordered manifolds.
* `TauCeti.BoundaryPushout.compl_seam_eq_union_interiors` identifies the complement of the seam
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

/-- The first signed half keeps the seam coordinate. -/
@[simp] theorem signedInl_fst {S : Type*} (p : S × Ico (0 : ℝ) 1) :
    (signedInl p).1 = p.1 := (rfl)

/-- The second signed half keeps the seam coordinate. -/
@[simp] theorem signedInr_fst {S : Type*} (p : S × Ico (0 : ℝ) 1) :
    (signedInr p).1 = p.1 := (rfl)

/-- The first signed half keeps the original depth. -/
@[simp] theorem coe_signedInl_snd {S : Type*} (p : S × Ico (0 : ℝ) 1) :
    ((signedInl p).2 : ℝ) = (p.2 : ℝ) := (rfl)

/-- The second signed half negates the original depth. -/
@[simp] theorem coe_signedInr_snd {S : Type*} (p : S × Ico (0 : ℝ) 1) :
    ((signedInr p).2 : ℝ) = -(p.2 : ℝ) := (rfl)

/-- The first signed half is the set of nonnegative depths. -/
theorem range_signedInl {S : Type*} :
    range (signedInl (S := S)) = {p | 0 ≤ (p.2 : ℝ)} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    simpa only [mem_ofPred_eq, coe_signedInl_snd] using q.2.property.1
  · intro hp
    exact ⟨(p.1, ⟨p.2, hp, p.2.property.2⟩), Prod.ext rfl (Subtype.ext rfl)⟩

/-- The second signed half is the set of nonpositive depths. -/
theorem range_signedInr {S : Type*} :
    range (signedInr (S := S)) = {p | (p.2 : ℝ) ≤ 0} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    simpa only [mem_ofPred_eq, coe_signedInr_snd, neg_nonpos] using q.2.property.1
  · intro hp
    refine ⟨(p.1, ⟨-(p.2 : ℝ), neg_nonneg.mpr hp, by linarith [p.2.property.1]⟩), ?_⟩
    exact Prod.ext rfl (Subtype.ext (neg_neg (p.2 : ℝ)))

/-- The nonnegative collar half is a closed embedding. -/
theorem isClosedEmbedding_signedInl {S : Type*} [TopologicalSpace S] :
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

private theorem signedInr_eq_prodMap_reflection_signedInl {S : Type*} :
    signedInr (S := S) = Prod.map id signedReflection ∘ signedInl := by
  funext p
  exact Prod.ext rfl (Subtype.ext rfl)

private theorem prodMap_reflection_signedInr {S : Type*} (p : S × Ico (0 : ℝ) 1) :
    Prod.map id signedReflection (signedInr p) = signedInl p :=
  Prod.ext rfl (Subtype.ext (neg_neg (p.2 : ℝ)))

/-- The nonpositive collar half is a closed embedding. -/
theorem isClosedEmbedding_signedInr {S : Type*} [TopologicalSpace S] :
    IsClosedEmbedding (signedInr (S := S)) := by
  rw [signedInr_eq_prodMap_reflection_signedInl]
  exact (IsClosedEmbedding.id.prodMap signedReflection.isClosedEmbedding).comp
    isClosedEmbedding_signedInl

/-- The two signed halves cover the full open cylinder. -/
theorem range_signedInl_union_range_signedInr {S : Type*} :
    range (signedInl (S := S)) ∪ range signedInr = univ := by
  rw [range_signedInl, range_signedInr]
  exact Set.eq_univ_of_forall fun p ↦ le_total 0 (p.2 : ℝ)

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
    isClosedEmbedding_signedInl isClosedEmbedding_signedInr range_signedInl_union_range_signedInr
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
    (TauCeti.TopCat.inl_eq_inr_iff_of_isPushout sq hc.injective (c p) (d q)).1 h
  have hp := hc.isOpenEmbedding.injective ((hc.apply_zero x).trans hx)
  have hq := hd.isOpenEmbedding.injective ((hd.apply_zero x).trans hy)
  rw [← hp, ← hq]
  exact Prod.ext rfl (Subtype.ext (by simp [signedInl, signedInr]))

private theorem exists_signedInl_of_glue_eq (p : S × Ioo (-1 : ℝ) 1) {x : X}
    (h : glue sq hc hd p = j x) : ∃ y, signedInl y = p ∧ c y = x := by
  obtain ⟨q, rfl⟩ | ⟨q, rfl⟩ := range_signedInl_union_range_signedInr.symm ▸ mem_univ p
  · exact ⟨q, rfl, TauCeti.TopCat.injective_of_isPushout sq hd.injective (by simpa using h)⟩
  rw [glue_signedInr] at h
  obtain ⟨a, ha, _⟩ :=
    (TauCeti.TopCat.inl_eq_inr_iff_of_isPushout sq hc.injective x (d q)).1 h.symm
  let y : S × Ico (0 : ℝ) 1 := (a, ⟨0, by norm_num⟩)
  have hy : c y = x := (hc.apply_zero a).trans ha
  exact ⟨y, signed_halves_eq_of_glue_eq sq hc hd ((congrArg j hy).trans h.symm), hy⟩

private theorem glue_flip_apply_reflection (p : S × Ioo (-1 : ℝ) 1) :
    glue sq.flip hd hc (Prod.map id signedReflection p) = glue sq hc hd p := by
  obtain ⟨q, rfl⟩ | ⟨q, rfl⟩ := range_signedInl_union_range_signedInr.symm ▸ mem_univ p
  · have h := congrFun (signedInr_eq_prodMap_reflection_signedInl (S := S)).symm q
    rw [Function.comp_apply] at h
    rw [h, glue_signedInr, glue_signedInl]
  · rw [prodMap_reflection_signedInr, glue_signedInl, glue_signedInr]

private theorem exists_signedInr_of_glue_eq (p : S × Ioo (-1 : ℝ) 1) {x : Y}
    (h : glue sq hc hd p = k x) : ∃ q, signedInr q = p ∧ d q = x := by
  obtain ⟨q, hq, hqx⟩ := exists_signedInl_of_glue_eq sq.flip hd hc
    (Prod.map id signedReflection p) ((glue_flip_apply_reflection sq hc hd p).trans h)
  refine ⟨q, ?_, hqx⟩
  rw [signedInr_eq_prodMap_reflection_signedInl, Function.comp_apply, hq]
  exact Prod.ext rfl (Subtype.ext (neg_neg (p.2 : ℝ)))

private theorem preimage_image_glue_of_signed_half {T : Type*} {inclusion : T → P}
    {collar : S × Ico (0 : ℝ) 1 → T} {signed : S × Ico (0 : ℝ) 1 → S × Ioo (-1 : ℝ) 1}
    (lift : ∀ p x, glue sq hc hd p = inclusion x → ∃ q, signed q = p ∧ collar q = x)
    (agrees : ∀ q, glue sq hc hd (signed q) = inclusion (collar q))
    (U : Set (S × Ioo (-1 : ℝ) 1)) :
    inclusion ⁻¹' (glue sq hc hd '' U) = collar '' (signed ⁻¹' U) := by
  ext x
  constructor
  · rintro ⟨p, hp, heq⟩
    obtain ⟨q, hq, hqx⟩ := lift p x heq
    exact ⟨q, by simpa only [mem_preimage, hq] using hp, hqx⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨signed q, hq, agrees q⟩

/-- The signed collar cylinder embeds as an open neighborhood in the pushout. -/
theorem isOpenEmbedding_glue : IsOpenEmbedding (glue sq hc hd) := by
  refine .of_continuous_injective_isOpenMap (glue sq hc hd).continuous ?_ ?_
  · intro p q hpq
    obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := range_signedInl_union_range_signedInr.symm ▸ mem_univ p
    · obtain ⟨y, rfl, hy⟩ := exists_signedInl_of_glue_eq sq hc hd q
        (hpq.symm.trans (glue_signedInl sq hc hd x))
      exact congrArg signedInl (hc.isOpenEmbedding.injective hy).symm
    · obtain ⟨y, rfl, hy⟩ := exists_signedInr_of_glue_eq sq hc hd q
        (hpq.symm.trans (glue_signedInr sq hc hd x))
      exact congrArg signedInr (hd.isOpenEmbedding.injective hy).symm
  · intro U hU
    have hj := preimage_image_glue_of_signed_half sq hc hd
      (fun p _ h ↦ exists_signedInl_of_glue_eq sq hc hd p h) (glue_signedInl sq hc hd) U
    have hk := preimage_image_glue_of_signed_half sq hc hd
      (fun p _ h ↦ exists_signedInr_of_glue_eq sq hc hd p h) (glue_signedInr sq hc hd) U
    rw [← isClosed_compl_iff, TauCeti.TopCat.isClosed_iff_of_isPushout sq,
      preimage_compl, preimage_compl, hj, hk, isClosed_compl_iff, isClosed_compl_iff]
    exact ⟨hc.isOpenEmbedding.isOpenMap _ (hU.preimage isClosedEmbedding_signedInl.continuous),
      hd.isOpenEmbedding.isOpenMap _ (hU.preimage isClosedEmbedding_signedInr.continuous)⟩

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
  rw [opensGlue, TopologicalSpace.Opens.coe_mk]
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨q, rfl⟩ | ⟨q, rfl⟩ := range_signedInl_union_range_signedInr.symm ▸ mem_univ p
    · exact Or.inl ⟨c q, mem_range_self q, (glue_signedInl sq hc hd q).symm⟩
    · exact Or.inr ⟨d q, mem_range_self q, (glue_signedInr sq hc hd q).symm⟩
  · rintro (⟨_, ⟨p, rfl⟩, rfl⟩ | ⟨_, ⟨p, rfl⟩, rfl⟩)
    · exact ⟨signedInl p, glue_signedInl sq hc hd p⟩
    · exact ⟨signedInr p, glue_signedInr sq hc hd p⟩

end TauCeti.IsCollar

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace

universe u

namespace BoundaryPushout

variable {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [ChartedSpace (EuclideanHalfSpace (n + 1)) N]

/-- The first attaching map for a pushout of two bordered manifolds along their boundaries. -/
def seamInl (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] :
    TopCat.of ((𝓡∂ (n + 1)).boundary M) ⟶ TopCat.of M :=
  TopCat.ofHom (ContinuousMap.subtypeVal _)

/-- The second attaching map applies the prescribed seam identification before inclusion. -/
def seamInr (e : ((𝓡∂ (n + 1)).boundary M) ≃ₜ ((𝓡∂ (n + 1)).boundary N)) :
    TopCat.of ((𝓡∂ (n + 1)).boundary M) ⟶ TopCat.of N :=
  TopCat.ofHom ⟨Subtype.val ∘ e, continuous_subtypeVal.comp e.continuous⟩

/-- The continuous first attaching map is the boundary inclusion. -/
theorem coe_seamInl : ⇑(seamInl (n := n) M) = Subtype.val := (rfl)

/-- The continuous second attaching map is the boundary inclusion after the seam identification. -/
theorem coe_seamInr (e : ((𝓡∂ (n + 1)).boundary M) ≃ₜ ((𝓡∂ (n + 1)).boundary N)) :
    ⇑(seamInr e) = Subtype.val ∘ e := (rfl)

/-- The first attaching map includes a boundary point in its original piece. -/
@[simp] theorem seamInl_apply (x : (𝓡∂ (n + 1)).boundary M) :
    seamInl M x = (x : M) :=
  congrFun coe_seamInl x

/-- The second attaching map includes the identified boundary point in its original piece. -/
@[simp] theorem seamInr_apply (e : ((𝓡∂ (n + 1)).boundary M) ≃ₜ ((𝓡∂ (n + 1)).boundary N))
    (x : (𝓡∂ (n + 1)).boundary M) : seamInr e x = (e x : N) :=
  congrFun (coe_seamInr e) x

/-- The range of the first attaching map is the original first boundary. -/
theorem range_seamInl : range (seamInl (n := n) M) = (𝓡∂ (n + 1)).boundary M := by
  rw [coe_seamInl, Subtype.range_val]

/-- The range of the second attaching map is the entire original second boundary. -/
theorem range_seamInr (e : ((𝓡∂ (n + 1)).boundary M) ≃ₜ ((𝓡∂ (n + 1)).boundary N)) :
    range (seamInr e) = (𝓡∂ (n + 1)).boundary N := by
  rw [coe_seamInr, range_comp, e.surjective.range_eq, image_univ, Subtype.range_val]

end BoundaryPushout

/-- The topological pushout of two bordered manifolds along a prescribed boundary identification. -/
abbrev BoundaryPushout {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) N]
    (e : ((𝓡∂ (n + 1)).boundary M) ≃ₜ ((𝓡∂ (n + 1)).boundary N)) : TopCat :=
  pushout (BoundaryPushout.seamInl (n := n) M) (BoundaryPushout.seamInr e)

namespace BoundaryPushout

variable {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [ChartedSpace (EuclideanHalfSpace (n + 1)) N]
  (e : ((𝓡∂ (n + 1)).boundary M) ≃ₜ ((𝓡∂ (n + 1)).boundary N))

/-- The two actual piece inclusions agree on boundary points identified by the seam map. -/
theorem inl_boundary_eq_inr (x : (𝓡∂ (n + 1)).boundary M) :
    pushout.inl (seamInl M) (seamInr e) (x : M) =
      pushout.inr (seamInl M) (seamInr e) (e x : N) := by
  calc
    _ = pushout.inl (seamInl M) (seamInr e) (seamInl M x) :=
      congrArg (pushout.inl (seamInl M) (seamInr e)) (seamInl_apply x).symm
    _ = pushout.inr (seamInl M) (seamInr e) (seamInr e x) :=
      (IsPushout.of_hasPushout (seamInl M) (seamInr e)).w_apply x
    _ = _ := congrArg (pushout.inr (seamInl M) (seamInr e)) (seamInr_apply e x)

/-- The complement of the first attaching range is the first interior. -/
theorem compl_range_seamInl :
    (range (seamInl (n := n) M))ᶜ = (𝓡∂ (n + 1)).interior M := by
  rw [range_seamInl, ModelWithCorners.compl_boundary]

/-- The complement of the second attaching range is the second interior. -/
theorem compl_range_seamInr :
    (range (seamInr e))ᶜ = (𝓡∂ (n + 1)).interior N := by
  rw [range_seamInr, ModelWithCorners.compl_boundary]

/-- The inclusion of the first interior is an open embedding into the boundary pushout. -/
theorem isOpenEmbedding_inl_interior :
    IsOpenEmbedding (((𝓡∂ (n + 1)).interior M).domRestrict
      (pushout.inl (seamInl M) (seamInr e))) := by
  have hc : IsClosed (range (seamInl (n := n) M)) := by
    rw [range_seamInl]
    exact (𝓡∂ (n + 1)).isClosed_boundary_of_finiteDimensional M
  rw [← compl_range_seamInl]
  exact TauCeti.TopCat.isOpenEmbedding_domRestrict_compl_range_of_isPushout
      (IsPushout.of_hasPushout (seamInl M) (seamInr e)).flip hc

/-- The inclusion of the second interior is an open embedding into the boundary pushout. -/
theorem isOpenEmbedding_inr_interior :
    IsOpenEmbedding (((𝓡∂ (n + 1)).interior N).domRestrict
      (pushout.inr (seamInl M) (seamInr e))) := by
  have hc : IsClosed (range (seamInr e)) := by
    rw [range_seamInr]
    exact (𝓡∂ (n + 1)).isClosed_boundary_of_finiteDimensional N
  rw [← compl_range_seamInr e]
  exact TauCeti.TopCat.isOpenEmbedding_domRestrict_compl_range_of_isPushout
      (IsPushout.of_hasPushout (seamInl M) (seamInr e)) hc

/-- The first interior is precisely the complement of the image of the entire second piece. -/
theorem image_inl_interior :
    pushout.inl (seamInl M) (seamInr e) '' (𝓡∂ (n + 1)).interior M =
      (range (pushout.inr (seamInl M) (seamInr e)))ᶜ := by
  rw [← compl_range_seamInl]
  exact TauCeti.TopCat.image_compl_range_of_isPushout
      (IsPushout.of_hasPushout (seamInl M) (seamInr e)).flip

/-- The second interior is precisely the complement of the image of the entire first piece. -/
theorem image_inr_interior :
    pushout.inr (seamInl M) (seamInr e) '' (𝓡∂ (n + 1)).interior N =
      (range (pushout.inl (seamInl M) (seamInr e)))ᶜ := by
  rw [← compl_range_seamInr e]
  exact TauCeti.TopCat.image_compl_range_of_isPushout
    (IsPushout.of_hasPushout (seamInl M) (seamInr e))

private theorem comp_inl_seamInl :
    ⇑(pushout.inl (seamInl M) (seamInr e)) ∘ seamInl M =
      (fun x : (𝓡∂ (n + 1)).boundary M ↦ pushout.inl (seamInl M) (seamInr e) (x : M)) := by
  funext x
  rw [Function.comp_apply, seamInl_apply]

/-- The two pieces meet exactly along the image of the identified boundaries. -/
theorem range_inl_inter_range_inr :
    range (pushout.inl (seamInl M) (seamInr e)) ∩ range (pushout.inr (seamInl M) (seamInr e)) =
      range (fun x : (𝓡∂ (n + 1)).boundary M ↦ pushout.inl (seamInl M) (seamInr e) (x : M)) := by
  rw [← comp_inl_seamInl e]
  exact TauCeti.TopCat.range_inter_range_of_isPushout
    (IsPushout.of_hasPushout (seamInl M) (seamInr e)).flip

/-- The two interior images are disjoint in the boundary pushout. -/
theorem disjoint_image_inl_interior_image_inr_interior :
    Disjoint
      (pushout.inl (seamInl M) (seamInr e) '' (𝓡∂ (n + 1)).interior M)
      (pushout.inr (seamInl M) (seamInr e) '' (𝓡∂ (n + 1)).interior N) := by
  rw [← compl_range_seamInl, ← compl_range_seamInr e]
  exact TauCeti.TopCat.disjoint_images_compl_ranges_of_isPushout
    (IsPushout.of_hasPushout (seamInl M) (seamInr e)).flip

/-- The complement of the seam is the union of the two open interiors. -/
theorem compl_seam_eq_union_interiors :
    (range (fun x : (𝓡∂ (n + 1)).boundary M ↦ pushout.inl (seamInl M) (seamInr e) (x : M)))ᶜ =
      (pushout.inl (seamInl M) (seamInr e) '' (𝓡∂ (n + 1)).interior M) ∪
        (pushout.inr (seamInl M) (seamInr e) '' (𝓡∂ (n + 1)).interior N) := by
  rw [← comp_inl_seamInl e, ← compl_range_seamInl, ← compl_range_seamInr e]
  exact TauCeti.TopCat.compl_range_comp_eq_union_image_compl_ranges_of_isPushout
    (IsPushout.of_hasPushout (seamInl M) (seamInr e)).flip

end BoundaryPushout

namespace SmoothCollar

open BoundaryPushout

variable {n : ℕ} {a b : ℕ∞ω} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [ChartedSpace (EuclideanHalfSpace (n + 1)) N]

variable (c : SmoothCollar n a M) (d : SmoothCollar n b N)
  (e : ((𝓡∂ (n + 1)).boundary M) ≃ₜ ((𝓡∂ (n + 1)).boundary N))

private theorem isCollar_seamInl :
    IsCollar (seamInl (n := n) M) (c ∘ Prod.map id (homeomorphNormalIioOpens 1).symm) := by
  rw [coe_seamInl]
  exact c.isCollar

private theorem isCollar_seamInr :
    IsCollar (seamInr e) (d ∘ Prod.map e (homeomorphNormalIioOpens 1).symm) := by
  rw [coe_seamInr]
  exact d.isCollar.comp_isOpenEmbedding e.isOpenEmbedding

/-- The open neighborhood of the seam supplied by the two smooth collars. -/
def opensGlue : TopologicalSpace.Opens (BoundaryPushout e) :=
  IsCollar.opensGlue (IsPushout.of_hasPushout (seamInl M) (seamInr e))
    (isCollar_seamInl c) (isCollar_seamInr d e)

/-- The open seam neighbourhood is precisely the union of the two included smooth collar images. -/
theorem coe_opensGlue :
    (opensGlue c d e : Set (BoundaryPushout e)) =
      pushout.inl (seamInl M) (seamInr e) '' range c ∪
        pushout.inr (seamInl M) (seamInr e) '' range d := by
  let depth := homeomorphNormalIioOpens 1
  have hL : range (c ∘ Prod.map id depth.symm) = range c := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨p, rfl⟩
      exact mem_range_self _
    · rintro _ ⟨p, rfl⟩
      refine ⟨(p.1, depth p.2), ?_⟩
      simp only [Function.comp_apply, Prod.map_apply, id_eq, Homeomorph.symm_apply_apply]
  have hR : range (d ∘ Prod.map e depth.symm) = range d := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨p, rfl⟩
      exact mem_range_self _
    · rintro _ ⟨p, rfl⟩
      refine ⟨(e.symm p.1, depth p.2), ?_⟩
      simp only [Function.comp_apply, Prod.map_apply, Homeomorph.apply_symm_apply,
        Homeomorph.symm_apply_apply]
  rw [opensGlue, IsCollar.coe_opensGlue, hL, hR]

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

end SmoothCollar

end TauCeti
