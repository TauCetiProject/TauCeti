/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Smooth
public import TauCeti.Geometry.Manifold.Boundary.Pushout
public import TauCeti.Topology.Order.Interval.Basic
import TauCeti.Topology.ContinuousMap.Glue.ClosedEmbeddings
import TauCeti.Topology.Category.TopCat.Pushout

/-!
# Collars of a seam in a pushout

Two collars of the attaching maps of a topological pushout give an open cylindrical neighborhood
of the seam. Positive normal coordinates come from the left piece and negative coordinates from
the right piece. At depth zero the formulas coincide by the pushout square. Distinct boundary
types are compared by reparametrizing one collar along the prescribed seam homeomorphism.

* `TauCeti.IsCollar.glueHomeomorph` identifies the signed cylinder with an open subset of
  the pushout of two collared attaching maps.
* `TauCeti.SmoothCollar.glueHomeomorph` does this for the boundary pushout
  (`TauCeti.BoundaryPushout`) of two bordered manifolds with given smooth collars, glued along a
  homeomorphism of their boundaries.
* `TauCeti.IsCollar.glue_flip_apply_prodMap_homeomorphNegIoo`: swapping the two pieces of the
  pushout reverses the sign of the depth coordinate.

The signed cylinder is the collar neighbourhood of the seam used in the textbook construction of
the smooth structure on two manifolds glued along their boundaries.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, Springer GTM 218, 2nd ed. (2013), Theorem 9.29.
* M. Hirsch, *Differential Topology*, Springer GTM 33 (1976), Chapter 8, Theorem 2.1.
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

private theorem signedInl_eq_prodMap_inclusion {S : Type*} :
    signedInl (S := S) = Prod.map id (Set.inclusion (Ico_subset_Ioo_left (by norm_num))) := by
  funext p
  exact Prod.ext rfl (Subtype.ext rfl)

/-- The nonnegative collar half is a closed embedding. -/
theorem isClosedEmbedding_signedInl {S : Type*} [TopologicalSpace S] :
    IsClosedEmbedding (signedInl (S := S)) := by
  have h : Ico (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 1 := Ico_subset_Ioo_left (by norm_num)
  have hclosed : IsClosed {t : Ioo (-1 : ℝ) 1 | (t : ℝ) ∈ Ico 0 1} := by
    have hpre : {t : Ioo (-1 : ℝ) 1 | (t : ℝ) ∈ Ico 0 1} = Subtype.val ⁻¹' Ici (0 : ℝ) := by
      ext t
      exact ⟨fun ht ↦ ht.1, fun ht ↦ ⟨ht, t.property.2⟩⟩
    rw [hpre]
    exact isClosed_Ici.preimage continuous_subtypeVal
  rw [signedInl_eq_prodMap_inclusion]
  exact IsClosedEmbedding.id.prodMap ⟨.inclusion h, by rwa [range_inclusion]⟩

/-- Negating the depth sends the nonnegative half to the nonpositive half. -/
@[simp] theorem prodMap_homeomorphNegIoo_signedInl {S : Type*} (p : S × Ico (0 : ℝ) 1) :
    Prod.map id (homeomorphNegIoo (1 : ℝ)) (signedInl p) = signedInr p :=
  Prod.ext rfl (Subtype.ext (by
    rw [Prod.map_snd, coe_homeomorphNegIoo_apply, coe_signedInl_snd, coe_signedInr_snd]))

/-- Negating the depth sends the nonpositive half to the nonnegative half. -/
@[simp] theorem prodMap_homeomorphNegIoo_signedInr {S : Type*} (p : S × Ico (0 : ℝ) 1) :
    Prod.map id (homeomorphNegIoo (1 : ℝ)) (signedInr p) = signedInl p :=
  Prod.ext rfl (Subtype.ext (by
    rw [Prod.map_snd, coe_homeomorphNegIoo_apply, coe_signedInr_snd, coe_signedInl_snd, neg_neg]))

/-- The nonpositive half is the nonnegative half followed by negation of the depth. -/
theorem signedInr_eq_prodMap_homeomorphNegIoo_comp_signedInl {S : Type*} :
    signedInr (S := S) = Prod.map id (homeomorphNegIoo (1 : ℝ)) ∘ signedInl :=
  funext fun p ↦ (prodMap_homeomorphNegIoo_signedInl p).symm

/-- The nonpositive collar half is a closed embedding. -/
theorem isClosedEmbedding_signedInr {S : Type*} [TopologicalSpace S] :
    IsClosedEmbedding (signedInr (S := S)) := by
  rw [signedInr_eq_prodMap_homeomorphNegIoo_comp_signedInl]
  exact (IsClosedEmbedding.id.prodMap (homeomorphNegIoo (1 : ℝ)).isClosedEmbedding).comp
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
  exact Prod.ext rfl (Subtype.ext (by simp only [coe_signedInl_snd, coe_signedInr_snd, neg_zero]))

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

/-- Swapping the two pieces of the pushout reverses the sign of the depth in the signed
cylinder. -/
theorem glue_flip_apply_prodMap_homeomorphNegIoo (p : S × Ioo (-1 : ℝ) 1) :
    glue sq.flip hd hc (Prod.map id (homeomorphNegIoo (1 : ℝ)) p) = glue sq hc hd p := by
  obtain ⟨q, rfl⟩ | ⟨q, rfl⟩ := range_signedInl_union_range_signedInr.symm ▸ mem_univ p
  · rw [prodMap_homeomorphNegIoo_signedInl, glue_signedInr, glue_signedInl]
  · rw [prodMap_homeomorphNegIoo_signedInr, glue_signedInl, glue_signedInr]

private theorem exists_signedInr_of_glue_eq (p : S × Ioo (-1 : ℝ) 1) {x : Y}
    (h : glue sq hc hd p = k x) : ∃ q, signedInr q = p ∧ d q = x := by
  obtain ⟨q, hq, hqx⟩ := exists_signedInl_of_glue_eq sq.flip hd hc
    (Prod.map id (homeomorphNegIoo (1 : ℝ)) p)
    ((glue_flip_apply_prodMap_homeomorphNegIoo sq hc hd p).trans h)
  refine ⟨q, ?_, hqx⟩
  rw [← prodMap_homeomorphNegIoo_signedInl, hq]
  exact Prod.ext rfl (Subtype.ext (by
    rw [Prod.map_snd, Prod.map_snd, coe_homeomorphNegIoo_apply, coe_homeomorphNegIoo_apply,
      neg_neg]))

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

/-- Every point of the first collar lies in the open seam neighbourhood. -/
theorem inl_apply_mem_opensGlue (p : S × Ico (0 : ℝ) 1) : j (c p) ∈ opensGlue sq hc hd := by
  rw [← glue_signedInl sq hc hd p]
  exact mem_range_self _

/-- Every point of the second collar lies in the open seam neighbourhood. -/
theorem inr_apply_mem_opensGlue (p : S × Ico (0 : ℝ) 1) : k (d p) ∈ opensGlue sq hc hd := by
  rw [← glue_signedInr sq hc hd p]
  exact mem_range_self _

/-- The inverse of the signed collar reads a point of the first collar at nonnegative depth. -/
@[simp] theorem glueHomeomorph_symm_inl (p : S × Ico (0 : ℝ) 1) :
    (glueHomeomorph sq hc hd).symm ⟨j (c p), inl_apply_mem_opensGlue sq hc hd p⟩ =
      signedInl p :=
  (glueHomeomorph sq hc hd).symm_apply_eq.2 (Subtype.ext (glue_signedInl sq hc hd p).symm)

/-- The inverse of the signed collar reads a point of the second collar at nonpositive depth. -/
@[simp] theorem glueHomeomorph_symm_inr (p : S × Ico (0 : ℝ) 1) :
    (glueHomeomorph sq hc hd).symm ⟨k (d p), inr_apply_mem_opensGlue sq hc hd p⟩ =
      signedInr p :=
  (glueHomeomorph sq hc hd).symm_apply_eq.2 (Subtype.ext (glue_signedInr sq hc hd p).symm)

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

namespace SmoothCollar

open BoundaryPushout

variable {n : ℕ} {a b : ℕ∞ω} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [ChartedSpace (EuclideanHalfSpace (n + 1)) N]

variable (c : SmoothCollar n a M) (d : SmoothCollar n b N)
  (e : ((𝓡∂ (n + 1)).boundary M) ≃ₜ ((𝓡∂ (n + 1)).boundary N))

/-- The first smooth collar, with depth read in the real interval `[0, 1)`, is a topological
collar of the first attaching map. -/
theorem isCollar_seamInl :
    IsCollar (seamInl (n := n) M) (c ∘ Prod.map id (homeomorphNormalIioOpens 1).symm) := by
  rw [coe_seamInl]
  exact c.isCollar

/-- The second smooth collar, reparametrized along the seam homeomorphism and with depth read in
the real interval `[0, 1)`, is a topological collar of the second attaching map. -/
theorem isCollar_seamInr :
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
  rw [opensGlue, IsCollar.coe_opensGlue,
    (Function.surjective_id.prodMap depth.symm.surjective).range_comp c,
    (e.surjective.prodMap depth.symm.surjective).range_comp d]

/-- Every point of the first smooth collar lies in the open seam neighbourhood. -/
theorem inl_apply_mem_opensGlue (q : (𝓡∂ (n + 1)).boundary M × normalIioOpens 1) :
    pushout.inl (seamInl M) (seamInr e) (c q) ∈ opensGlue c d e := by
  rw [← SetLike.mem_coe, coe_opensGlue]
  exact Or.inl ⟨c q, mem_range_self q, rfl⟩

/-- Every point of the second smooth collar lies in the open seam neighbourhood. -/
theorem inr_apply_mem_opensGlue (q : (𝓡∂ (n + 1)).boundary N × normalIioOpens 1) :
    pushout.inr (seamInl M) (seamInr e) (d q) ∈ opensGlue c d e := by
  rw [← SetLike.mem_coe, coe_opensGlue]
  exact Or.inr ⟨d q, mem_range_self q, rfl⟩

/-- A single signed collar for the two actual pieces of the boundary pushout. A prescribed smooth
seam diffeomorphism can be used through its underlying homeomorphism. -/
def glueHomeomorph : ((𝓡∂ (n + 1)).boundary M) × Ioo (-1 : ℝ) 1 ≃ₜ opensGlue c d e :=
  IsCollar.glueHomeomorph (IsPushout.of_hasPushout (seamInl M) (seamInr e))
    (isCollar_seamInl c) (isCollar_seamInr d e)

/-- Positive depth uses the original first collar and the first pushout inclusion. -/
@[simp] theorem coe_glueHomeomorph_signedInl (p : ((𝓡∂ (n + 1)).boundary M) × Ico (0 : ℝ) 1) :
    (glueHomeomorph c d e (IsCollar.signedInl p) : BoundaryPushout e) =
      pushout.inl (seamInl M) (seamInr e) (c (p.1, (homeomorphNormalIioOpens 1).symm p.2)) := by
  exact (IsCollar.coe_glueHomeomorph_apply (IsPushout.of_hasPushout (seamInl M) (seamInr e))
    (isCollar_seamInl c) (isCollar_seamInr d e) _).trans
      (IsCollar.glue_signedInl (IsPushout.of_hasPushout (seamInl M) (seamInr e))
        (isCollar_seamInl c) (isCollar_seamInr d e) p)

/-- Negative depth uses the identified boundary point in the original second collar. -/
@[simp] theorem coe_glueHomeomorph_signedInr (p : ((𝓡∂ (n + 1)).boundary M) × Ico (0 : ℝ) 1) :
    (glueHomeomorph c d e (IsCollar.signedInr p) : BoundaryPushout e) =
      pushout.inr (seamInl M) (seamInr e) (d (e p.1, (homeomorphNormalIioOpens 1).symm p.2)) := by
  exact (IsCollar.coe_glueHomeomorph_apply (IsPushout.of_hasPushout (seamInl M) (seamInr e))
    (isCollar_seamInl c) (isCollar_seamInr d e) _).trans
      (IsCollar.glue_signedInr (IsPushout.of_hasPushout (seamInl M) (seamInr e))
        (isCollar_seamInl c) (isCollar_seamInr d e) p)

/-- The inverse of the smooth signed collar reads a point of the first collar at its own depth. -/
@[simp] theorem glueHomeomorph_symm_inl (q : (𝓡∂ (n + 1)).boundary M × normalIioOpens 1) :
    (glueHomeomorph c d e).symm ⟨_, inl_apply_mem_opensGlue c d e q⟩ =
      IsCollar.signedInl (q.1, homeomorphNormalIioOpens 1 q.2) := by
  refine (glueHomeomorph c d e).symm_apply_eq.2 (Subtype.ext ?_)
  rw [coe_glueHomeomorph_signedInl, Homeomorph.symm_apply_apply]

/-- The inverse of the smooth signed collar reads a point of the second collar at minus its depth,
over the boundary point identified by the seam homeomorphism. -/
@[simp] theorem glueHomeomorph_symm_inr (q : (𝓡∂ (n + 1)).boundary N × normalIioOpens 1) :
    (glueHomeomorph c d e).symm ⟨_, inr_apply_mem_opensGlue c d e q⟩ =
      IsCollar.signedInr (e.symm q.1, homeomorphNormalIioOpens 1 q.2) := by
  refine (glueHomeomorph c d e).symm_apply_eq.2 (Subtype.ext ?_)
  rw [coe_glueHomeomorph_signedInr, Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]

/-- Every seam point of the first piece lies in the open collar neighbourhood `opensGlue`. -/
theorem inl_boundary_mem_opensGlue (x : (𝓡∂ (n + 1)).boundary M) :
    pushout.inl (seamInl M) (seamInr e) (x : M) ∈ opensGlue c d e := by
  rw [← c.apply_zero x]
  exact inl_apply_mem_opensGlue c d e _

/-- Every seam point of the second piece lies in the open collar neighbourhood `opensGlue`. -/
theorem inr_boundary_mem_opensGlue (y : (𝓡∂ (n + 1)).boundary N) :
    pushout.inr (seamInl M) (seamInr e) (y : N) ∈ opensGlue c d e := by
  rw [← d.apply_zero y]
  exact inr_apply_mem_opensGlue c d e _

end SmoothCollar

end TauCeti
