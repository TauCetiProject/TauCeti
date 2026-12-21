/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Subfunctor
import Mathlib.RingTheory.Localization.Ideal
import TauCeti.CategoryTheory.Subfunctor.Comp
import TauCeti.CategoryTheory.Subfunctor.Pullback
import TauCeti.RingTheory.Localization.Away.Gluing

/-!
# Composition of open and closed subfunctors, and relative representability

Let `F` be a presheaf on the algebraic affine site `(CommAlgCat R)ᵒᵖ`. A closed subfunctor `G ⊆ F`
is relatively representable: its pullback along a point `x ∈ F(A)` is the closed subfunctor
`V(I) ⊆ h_A`, which is represented by `A ⧸ I` through the quotient map. Closed subfunctors of closed
subfunctors are closed, and open subfunctors of open subfunctors are open.

## Main declarations

* `TauCeti.FunctorOfPoints.IsClosedSubfunctor.exists_isPullback`: the pullback of a closed
  subfunctor along a point `h_A ⟶ F` is `h_(A ⧸ I) ⟶ h_A`.
* `TauCeti.FunctorOfPoints.IsClosedSubfunctor.relativelyRepresentable`: the inclusion of a closed
  subfunctor is relatively representable.
* `TauCeti.FunctorOfPoints.IsClosedSubfunctor.image_ι`,
  `TauCeti.FunctorOfPoints.IsOpenSubfunctor.image_ι`: closed in closed is closed, and open in open
  is open.
* `TauCeti.FunctorOfPoints.IsOpenImmersion.id`, `TauCeti.FunctorOfPoints.IsOpenImmersion.of_isIso`,
  `TauCeti.FunctorOfPoints.IsOpenImmersion.comp`: identities, isomorphisms and composites of open
  immersions are open immersions; and `TauCeti.FunctorOfPoints.IsOpenImmersion.of_comp`: if
  `q ≫ p` and `p` are open immersions, so is `q`.

## References

* M. Demazure, P. Gabriel, *Groupes algébriques I*, I.1.3.6 and I.2.4.1.
* J. C. Jantzen, *Representations of algebraic groups*, I.1.7 and I.1.12.
-/

public section

open CategoryTheory Opposite Limits

universe u

namespace TauCeti.FunctorOfPoints

open _root_.CommAlgCat Subfunctor

variable {R : Type u} [CommRing R] {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}

/-- The pullback of a closed subfunctor `G ⊆ F` along the point `h_A ⟶ F` given by `x ∈ F(A)` is the
quotient map `h_(A ⧸ I) ⟶ h_A`, for the ideal `I` cutting out `G` at `x`. -/
theorem IsClosedSubfunctor.exists_isPullback {G : Subfunctor F} (hG : IsClosedSubfunctor G)
    {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    ∃ (I : Ideal A) (fst : yoneda.obj (op (of R (A ⧸ I))) ⟶ G.toFunctor),
      IsPullback fst (yoneda.map (quotientMk I).op) G.ι (yonedaEquiv.symm x) := by
  obtain ⟨I, hI⟩ := (isClosedSubfunctor_iff_preimage G).1 hG A x
  have hrange : Subfunctor.range (yoneda.map (quotientMk I).op ≫ yonedaEquiv.symm x) ≤ G := by
    rw [Subfunctor.range_comp, Subfunctor.image_le_iff, ← closedSubfunctor_eq_range, ← hI]
  refine ⟨I, Subfunctor.lift _ hrange, NatTrans.isPullback_of_preimage_range _ _ _ _
    (Subfunctor.lift_ι _ _) ?_⟩
  rw [Subfunctor.range_ι, hI, closedSubfunctor_eq_range]

/-- The inclusion of a closed subfunctor is relatively representable. -/
theorem IsClosedSubfunctor.relativelyRepresentable {G : Subfunctor F}
    (hG : IsClosedSubfunctor G) : yoneda.relativelyRepresentable G.ι := by
  intro a g
  obtain ⟨I, fst, h⟩ := hG.exists_isPullback (yonedaEquiv g)
  rw [Equiv.symm_apply_apply] at h
  exact ⟨_, _, fst, h⟩

/-- Restricting along `φ` and then `ψ` is restricting along `φ ≫ ψ`, in the form used for points
on the affine site. -/
private theorem op_op_comp {A B C : CommAlgCat.{u} R} (φ : A ⟶ B) (ψ : B ⟶ C) :
    φ.op.op ≫ ψ.op.op = (φ ≫ ψ).op.op := by
  rw [op_comp, op_comp]

/-- A closed subfunctor of a closed subfunctor is closed: at a point `x ∈ F(A)` where `G` is
`V(I)`, the composite is `V(J')` for the preimage `J'` in `A` of the ideal `J` of `A ⧸ I` that cuts
out `H` at the image of `x`. -/
theorem IsClosedSubfunctor.image_ι {G : Subfunctor F} (hG : IsClosedSubfunctor G)
    {H : Subfunctor G.toFunctor} (hH : IsClosedSubfunctor H) :
    IsClosedSubfunctor (H.image G.ι) := by
  rw [isClosedSubfunctor_iff]
  intro A x
  obtain ⟨I, hI⟩ := (isClosedSubfunctor_iff G).1 hG A x
  let q := quotientMk I
  have hx : F.map q.op.op x ∈ G.obj (op (op (of R (A ⧸ I)))) := (hI _ q).2 fun a ha ↦ by
    rw [quotientMk_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact ha
  obtain ⟨J, hJ⟩ := (isClosedSubfunctor_iff H).1 hH _ ⟨_, hx⟩
  refine ⟨J.comap q.hom, fun B φ ↦ ?_⟩
  -- Points of `G` over `A ⧸ I` restrict along `ψ` to `F.map (q ≫ ψ) x`.
  have hval (ψ : of R (A ⧸ I) ⟶ B) :
      (G.toFunctor.map ψ.op.op ⟨_, hx⟩).val = F.map (q ≫ ψ).op.op x :=
    congrArg Subtype.val (G.toFunctor_map_mk_of_comp_eq (op_op_comp _ _) hx)
  have hIK : I ≤ J.comap q.hom := fun a ha ↦ by
    rw [Ideal.mem_comap, RingHom.coe_coe, quotientMk_apply, Ideal.Quotient.eq_zero_iff_mem.2 ha]
    exact J.zero_mem
  constructor
  · rintro ⟨y, hy, hyx⟩
    obtain ⟨ψ, rfl⟩ : ∃ ψ, quotientMk I ≫ ψ = φ :=
      ⟨_, quotientMk_comp_quotientLift φ ((hI B φ).1 (hyx ▸ y.property))⟩
    have hyψ : y = G.toFunctor.map ψ.op.op ⟨_, hx⟩ := Subtype.ext (by rw [hval]; exact hyx)
    intro a ha
    rw [CommAlgCat.hom_comp, AlgHom.comp_apply]
    exact (hJ B ψ).1 (hyψ ▸ hy) _ ha
  · intro hφ
    obtain ⟨ψ, rfl⟩ : ∃ ψ, quotientMk I ≫ ψ = φ :=
      ⟨_, quotientMk_comp_quotientLift φ fun a ha ↦ hφ a (hIK ha)⟩
    refine ⟨G.toFunctor.map ψ.op.op ⟨_, hx⟩, (hJ B ψ).2 fun b hb ↦ ?_, hval ψ⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    have := hφ a (by rw [Ideal.mem_comap, RingHom.coe_coe, quotientMk_apply]; exact hb)
    rwa [CommAlgCat.hom_comp, AlgHom.comp_apply, quotientMk_apply] at this

/-! ### Open subfunctors of open subfunctors -/

section OpenComposition

/-! The two directions of `IsOpenSubfunctor.image_ι`, at a point `x ∈ F(A)` where `G` is `D(I)`.
For `f ∈ I`, the ideal `J f` of `A[1/f]` cuts out `H` along maps inverting `f` (`hkey`), and the
generators `T` of the composite ideal are products `f c` with `c / 1 ∈ J f`. -/

variable {G : Subfunctor F} {H : Subfunctor G.toFunctor} {A : CommAlgCat.{u} R}
  {x : F.obj (op (op A))} {I : Ideal A} {J : ∀ f : I, Ideal (Localization.Away (f : A))}
  {T : Set A}

/-- If the restriction of `x` along `φ` lies in the composite, then `(T)` maps onto the unit
ideal along `φ`. -/
private theorem image_ι_mp
    (hI : ∀ (B : CommAlgCat.{u} R) (φ : A ⟶ B),
      F.map φ.op.op x ∈ G.obj (op (op B)) ↔ I.map (φ.hom : A →+* B) = ⊤)
    (hkey : ∀ (f : I) {C : CommAlgCat.{u} R} (ψ : A ⟶ C) (hu : IsUnit (ψ.hom f))
      (hyG : F.map ψ.op.op x ∈ G.obj (op (op C))),
      (⟨_, hyG⟩ : G.toFunctor.obj (op (op C))) ∈ H.obj (op (op C)) ↔
        (J f).map ((awayLift (f : A) ψ hu).hom : Localization.Away (f : A) →+* C) = ⊤)
    (hJT : ∀ f : I, J f ≤ (Ideal.span T).map (algebraMap A (Localization.Away (f : A))))
    {B : CommAlgCat.{u} R} (φ : A ⟶ B) (hyG : F.map φ.op.op x ∈ G.obj (op (op B)))
    (hy : (⟨_, hyG⟩ : G.toFunctor.obj (op (op B))) ∈ H.obj (op (op B))) :
    (Ideal.span T).map (φ.hom : A →+* B) = ⊤ := by
  refine Ideal.eq_top_of_map_algebraMap_away_eq_top_of_span_eq_top
    (s := φ.hom '' I) ((hI B φ).1 hyG) ?_
  rintro _ ⟨f, hf, rfl⟩
  -- Over `B[1/φ f]`, the restriction of `x` lies in `H`, so `J f` maps onto the unit ideal.
  let ψ := φ ≫ principalLocalizationMap B (φ.hom f)
  have hu : IsUnit (ψ.hom f) := by
    rw [CommAlgCat.hom_comp, AlgHom.comp_apply]
    exact Category.comp_id (principalLocalizationMap B (φ.hom f)) ▸
      isUnit_principalLocalizationMap_comp_apply _ (𝟙 _)
  have hz := H.map (principalLocalizationMap B (φ.hom f)).op.op hy
  rw [Set.mem_preimage, G.toFunctor_map_mk_of_comp_eq (op_op_comp _ _), hkey ⟨f, hf⟩ ψ hu] at hz
  rw [← map_principalLocalizationMap_hom, Ideal.map_mapₐ, ← CommAlgCat.hom_comp, eq_top_iff, ← hz]
  calc (J ⟨f, hf⟩).map (RingHomClass.toRingHom (awayLift f ψ hu).hom)
      ≤ ((Ideal.span T).map (RingHomClass.toRingHom (principalLocalizationMap A f).hom)).map
          (RingHomClass.toRingHom (awayLift f ψ hu).hom) := by
        rw [map_principalLocalizationMap_hom]
        exact Ideal.map_mono (hJT ⟨f, hf⟩)
    _ = (Ideal.span T).map (RingHomClass.toRingHom ψ.hom) := by
        rw [Ideal.map_mapₐ, ← CommAlgCat.hom_comp, principalLocalizationMap_awayLift]

/-- If `(T)` maps onto the unit ideal along `φ`, then the restriction of `x` along `φ` lies in
`H`. -/
private theorem image_ι_mpr (hH : IsOpenSubfunctor H)
    (hkey : ∀ (f : I) {C : CommAlgCat.{u} R} (ψ : A ⟶ C) (hu : IsUnit (ψ.hom f))
      (hyG : F.map ψ.op.op x ∈ G.obj (op (op C))),
      (⟨_, hyG⟩ : G.toFunctor.obj (op (op C))) ∈ H.obj (op (op C)) ↔
        (J f).map ((awayLift (f : A) ψ hu).hom : Localization.Away (f : A) →+* C) = ⊤)
    (hT : ∀ t ∈ T, ∃ (f : I) (c : A), algebraMap A _ c ∈ J f ∧ t = f * c)
    {B : CommAlgCat.{u} R} (φ : A ⟶ B) (hyG : F.map φ.op.op x ∈ G.obj (op (op B)))
    (h : (Ideal.span T).map (φ.hom : A →+* B) = ⊤) :
    (⟨_, hyG⟩ : G.toFunctor.obj (op (op B))) ∈ H.obj (op (op B)) := by
  obtain ⟨Jy, hJy⟩ := (isOpenSubfunctor_iff H).1 hH B ⟨_, hyG⟩
  -- `Jy` is the unit ideal: it is so over `B[1/φ (f c)]` for each generator `f c` of `(T)`.
  have hJytop : Jy = ⊤ := by
    refine Ideal.eq_top_of_map_algebraMap_away_eq_top_of_span_eq_top
      (s := φ.hom '' T) (by simpa only [Ideal.map_span, RingHom.coe_coe] using h) ?_
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨f, c, hc, rfl⟩ := hT t ht
    let ψ := φ ≫ principalLocalizationMap B (φ.hom (f * c))
    have hg : IsUnit (ψ.hom f * ψ.hom c) := by
      rw [← map_mul, CommAlgCat.hom_comp, AlgHom.comp_apply]
      exact Category.comp_id (principalLocalizationMap B (φ.hom (f * c))) ▸
        isUnit_principalLocalizationMap_comp_apply _ (𝟙 _)
    have hu : IsUnit (ψ.hom f) := isUnit_of_mul_isUnit_left hg
    have hmem := (hkey f ψ hu (G.map_mem_of_comp_eq (op_op_comp _ _) hyG)).2 <|
      Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hc) <| by
        rw [RingHom.coe_coe, ← principalLocalizationMap_apply, ← CommAlgCat.comp_apply,
          principalLocalizationMap_awayLift]
        exact isUnit_of_mul_isUnit_right hg
    rw [← map_principalLocalizationMap_hom, ← hJy,
      G.toFunctor_map_mk_of_comp_eq (op_op_comp _ _)]
    exact hmem
  have := (hJy B (𝟙 B)).2 (by rw [hJytop, Ideal.map_top])
  simpa using this

end OpenComposition

/-- An open subfunctor of an open subfunctor is open. At a point `x ∈ F(A)` where `G` is `D(I)`,
let `Jf ⊆ A[1/f]` cut out `H` at the restriction of `x` to `A[1/f]`, for `f ∈ I`. The composite
is `D(K)` for the ideal `K` generated by the products `f c` with `f ∈ I` and `c / 1 ∈ Jf`. -/
theorem IsOpenSubfunctor.image_ι {G : Subfunctor F} (hG : IsOpenSubfunctor G)
    {H : Subfunctor G.toFunctor} (hH : IsOpenSubfunctor H) :
    IsOpenSubfunctor (H.image G.ι) := by
  rw [isOpenSubfunctor_iff]
  intro A x
  obtain ⟨I, hI⟩ := (isOpenSubfunctor_iff G).1 hG A x
  -- The restriction of `x` to `A[1/f]` lies in `G` for `f ∈ I`.
  have hxf (f : I) : F.map (principalLocalizationMap A f).op.op x ∈
      G.obj (op (op (of R (Localization.Away (f : A))))) :=
    (hI _ _).2 (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ f.property)
      (Category.comp_id (principalLocalizationMap A f) ▸
        isUnit_principalLocalizationMap_comp_apply (f : A) (𝟙 _)))
  choose J hJ using fun f : I ↦ (isOpenSubfunctor_iff H).1 hH _ ⟨_, hxf f⟩
  let T : Set A := {a | ∃ f : I, ∃ c : A,
    algebraMap A (Localization.Away (f : A)) c ∈ J f ∧ a = f * c}
  -- Along a map `ψ` inverting `f ∈ I`, membership in `H` is read off `J f`.
  have hkey (f : I) {C : CommAlgCat.{u} R} (ψ : A ⟶ C) (hu : IsUnit (ψ.hom f))
      (hyG : F.map ψ.op.op x ∈ G.obj (op (op C))) :
      (⟨_, hyG⟩ : G.toFunctor.obj (op (op C))) ∈ H.obj (op (op C)) ↔
        (J f).map ((awayLift (f : A) ψ hu).hom : Localization.Away (f : A) →+* C) = ⊤ := by
    have e : (⟨_, hyG⟩ : G.toFunctor.obj (op (op C))) =
        G.toFunctor.map (awayLift (f : A) ψ hu).op.op ⟨_, hxf f⟩ := by
      rw [G.toFunctor_map_mk_of_comp_eq (op_op_comp _ _)]
      congr 2
      rw [principalLocalizationMap_awayLift]
    rw [e]
    exact hJ f C _
  have hTI : Ideal.span T ≤ I := by
    rw [Ideal.span_le]
    rintro _ ⟨f, c, -, rfl⟩
    exact I.mul_mem_right c f.property
  refine ⟨Ideal.span T, fun B φ ↦ ?_⟩
  rw [Subfunctor.image_obj]
  refine ⟨fun ⟨z, hz, hzx⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hyG : F.map φ.op.op x ∈ G.obj (op (op B)) := hzx ▸ z.property
    obtain rfl : z = ⟨_, hyG⟩ := Subtype.ext hzx
    exact image_ι_mp (T := T) hI hkey
      (fun f ↦ IsLocalization.Away.le_map_of_mul_mem _ fun c hc ↦
        Ideal.subset_span (s := T) ⟨f, c, hc, rfl⟩)
      φ hyG hz
  · have hyG : F.map φ.op.op x ∈ G.obj (op (op B)) :=
      (hI B φ).2 (top_le_iff.1 (h.ge.trans (Ideal.map_mono hTI)))
    exact ⟨_, image_ι_mpr hH hkey (fun t ht ↦ ht) φ hyG h, rfl⟩

/-- An isomorphism of presheaves is an open immersion: it is bijective, with range all of `G`. -/
theorem IsOpenImmersion.of_isIso {G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} (p : F ⟶ G) [IsIso p] :
    IsOpenImmersion p where
  injective X := ((forget _).mapIso ((asIso p).app X)).toEquiv.injective
  isOpenSubfunctor_range := by
    rw [Subfunctor.range_eq_top]
    exact isOpenSubfunctor_top

/-- The identity of a presheaf is an open immersion: its range is all of `F`. -/
theorem IsOpenImmersion.id : IsOpenImmersion (𝟙 F) :=
  .of_isIso _

/-- A composite of open immersions is an open immersion. The open immersion `p` identifies `F'`
with the open subfunctor `range p` of `F`, and the range of `q ≫ p` with the open subfunctor of
`range p` corresponding to `range q`, which is open in `F` by `IsOpenSubfunctor.image_ι`. -/
theorem IsOpenImmersion.comp {F' F'' : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} {q : F'' ⟶ F'}
    {p : F' ⟶ F} (hq : IsOpenImmersion q) (hp : IsOpenImmersion p) :
    IsOpenImmersion (q ≫ p) where
  injective X _ _ h :=
    hq.injective X (hp.injective X (by simpa only [NatTrans.comp_app_apply] using h))
  isOpenSubfunctor_range := by
    have := hp.mono
    let e : F' ≅ (Subfunctor.range p).toFunctor := asIso (Subfunctor.toRange p)
    have h : ((Subfunctor.range q).preimage e.inv).image (Subfunctor.range p).ι =
        Subfunctor.range (q ≫ p) := by
      ext X x
      simp only [Subfunctor.image_obj, Subfunctor.preimage_obj, Subfunctor.range_obj,
        Set.mem_image, Set.mem_preimage, Set.mem_range, NatTrans.comp_app_apply]
      constructor
      · rintro ⟨y, ⟨z, hz⟩, rfl⟩
        refine ⟨z, ?_⟩
        rw [hz, ← Subfunctor.toRange_app_val]
        exact congrArg (fun y ↦ (Subfunctor.range p).ι.app X y) (e.inv_hom_id_app_apply X y)
      · rintro ⟨z, rfl⟩
        exact ⟨e.hom.app X (q.app X z), ⟨z, (e.hom_inv_id_app_apply X _).symm⟩, rfl⟩
    exact h ▸ hp.isOpenSubfunctor_range.image_ι (hq.isOpenSubfunctor_range.preimage e.inv)

/-- If `q ≫ p` and `p` are open immersions, so is `q`: it is injective since `q ≫ p` is, and its
range is the preimage under `p` of the open range of `q ≫ p`, as `p` is injective. -/
theorem IsOpenImmersion.of_comp {F' F'' : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} {q : F'' ⟶ F'}
    {p : F' ⟶ F} (hqp : IsOpenImmersion (q ≫ p)) (hp : IsOpenImmersion p) :
    IsOpenImmersion q where
  injective X _ _ h := hqp.injective X (by simp [h])
  isOpenSubfunctor_range := by
    have h : Subfunctor.range q = (Subfunctor.range (q ≫ p)).preimage p := by
      ext X x
      simp only [Subfunctor.range_obj, Subfunctor.preimage_obj, Set.mem_range, Set.mem_preimage,
        NatTrans.comp_app_apply]
      exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy ▸ rfl⟩, fun ⟨y, hy⟩ ↦ ⟨y, hp.injective X hy⟩⟩
    rw [h]
    exact hqp.isOpenSubfunctor_range.preimage p

end TauCeti.FunctorOfPoints
