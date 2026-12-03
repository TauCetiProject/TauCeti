/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosedSubfunctor
import Mathlib.RingTheory.Localization.Ideal
import TauCeti.CategoryTheory.Subfunctor.Pullback
import TauCeti.RingTheory.Localization.Away.Gluing

/-!
# Composition of open and closed subfunctors, and relative representability

Let `F` be a presheaf on the algebraic affine site `(CommAlgCat R)ᵒᵖ`. A closed subfunctor `G ⊆ F`
is relatively representable: its pullback along a point `x ∈ F(A)` is the closed subfunctor
`V(I) ⊆ h_A`, which is represented by `A ⧸ I` through the quotient map. Closed subfunctors of closed
subfunctors are closed, and open subfunctors of open subfunctors are open.

## Main declarations

* `TauCeti.FunctorOfPoints.IsClosedSubfunctor.isPullback`: the pullback of a closed subfunctor along
  a point `h_A ⟶ F` is `h_(A ⧸ I) ⟶ h_A`.
* `TauCeti.FunctorOfPoints.IsClosedSubfunctor.relativelyRepresentable`: the inclusion of a closed
  subfunctor is relatively representable.
* `TauCeti.FunctorOfPoints.IsClosedSubfunctor.image_ι`,
  `TauCeti.FunctorOfPoints.IsOpenSubfunctor.image_ι`: closed in closed is closed, and open in open
  is open.
-/

public section

open CategoryTheory Opposite Limits

universe u

namespace TauCeti.FunctorOfPoints

open _root_.CommAlgCat Subfunctor

variable {R : Type u} [CommRing R] {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}

/-- The pullback of a closed subfunctor `G ⊆ F` along the point `h_A ⟶ F` given by `x ∈ F(A)` is the
quotient map `h_(A ⧸ I) ⟶ h_A`, for the ideal `I` cutting out `G` at `x`. -/
theorem IsClosedSubfunctor.isPullback {G : Subfunctor F} (hG : IsClosedSubfunctor G)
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
  obtain ⟨I, fst, h⟩ := hG.isPullback (yonedaEquiv g)
  rw [Equiv.symm_apply_apply] at h
  exact ⟨_, _, fst, h⟩

/-- A map killing `I` factors through the quotient map `A ⟶ A ⧸ I`. -/
private theorem exists_quotientMk_comp_eq {A B : CommAlgCat.{u} R} {I : Ideal A} (φ : A ⟶ B)
    (hφ : ∀ a ∈ I, φ.hom a = 0) : ∃ ψ : of R (A ⧸ I) ⟶ B, quotientMk I ≫ ψ = φ :=
  ⟨ofHom (Ideal.Quotient.liftₐ I φ.hom hφ), by
    apply CommAlgCat.hom_ext
    rw [CommAlgCat.hom_comp, hom_quotientMk, CommAlgCat.hom_ofHom, Ideal.Quotient.liftₐ_comp]⟩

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
      (G.toFunctor.map ψ.op.op ⟨_, hx⟩).val = F.map (q ≫ ψ).op.op x := by
    rw [Subfunctor.toFunctor_map_val, ← types_comp_apply (F.map q.op.op), ← F.map_comp]
    rfl
  have hIK : I ≤ J.comap q.hom := fun a ha ↦ by
    rw [Ideal.mem_comap, quotientMk_apply, Ideal.Quotient.eq_zero_iff_mem.2 ha]
    exact J.zero_mem
  constructor
  · rintro ⟨y, hy, hyx⟩
    obtain ⟨ψ, rfl⟩ := exists_quotientMk_comp_eq φ ((hI B φ).1 (hyx ▸ y.property))
    have hyψ : y = G.toFunctor.map ψ.op.op ⟨_, hx⟩ := Subtype.ext (by rw [hval]; exact hyx)
    intro a ha
    rw [CommAlgCat.hom_comp, AlgHom.comp_apply]
    exact (hJ B ψ).1 (hyψ ▸ hy) _ ha
  · intro hφ
    obtain ⟨ψ, rfl⟩ := exists_quotientMk_comp_eq φ fun a ha ↦ hφ a (hIK ha)
    refine ⟨G.toFunctor.map ψ.op.op ⟨_, hx⟩, (hJ B ψ).2 fun b hb ↦ ?_, hval ψ⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    have := hφ a (by rw [Ideal.mem_comap, quotientMk_apply]; exact hb)
    rwa [CommAlgCat.hom_comp, AlgHom.comp_apply, quotientMk_apply] at this

/-! ### Open subfunctors of open subfunctors -/

/-- An ideal `J` of `B` is the unit ideal if it becomes the unit ideal in every `B[1/g]` for `g`
in a set generating the unit ideal. -/
private theorem eq_top_of_forall_mem {B : Type u} [CommRing B] {S : Set B}
    (hS : Ideal.span S = ⊤) {J : Ideal B}
    (hJ : ∀ g ∈ S, J.map (algebraMap B (Localization.Away g)) = ⊤) : J = ⊤ :=
  Ideal.eq_top_of_map_algebraMap_away_eq_top (f := ((↑) : S → B))
    (by rwa [Subtype.range_coe]) fun g ↦ hJ g g.property

/-- The image of `J` under `algebraMap B B[1/g]` is the image of the ideal under the localization
morphism of `CommAlgCat`. -/
private theorem map_principalLocalizationMap {B : CommAlgCat.{u} R} (g : B) (J : Ideal B) :
    J.map (principalLocalizationMap B g).hom = J.map (algebraMap B (Localization.Away g)) := by
  have e : ((principalLocalizationMap B g).hom : B →+* Localization.Away g) = algebraMap B _ :=
    RingHom.ext fun a ↦ principalLocalizationMap_apply B g a
  rw [← e]
  rfl

/-- A localization map sends its denominator to a unit. -/
private theorem isUnit_principalLocalizationMap_self (B : CommAlgCat.{u} R) (g : B) :
    IsUnit ((principalLocalizationMap B g).hom g) := by
  change IsUnit (principalLocalizationMap B g g)
  rw [principalLocalizationMap_apply]
  exact IsLocalization.Away.algebraMap_isUnit g

/-- A point of `G` stays in `G` after a further restriction. -/
private theorem map_comp_mem {G : Subfunctor F} {A B C : CommAlgCat.{u} R}
    {x : F.obj (op (op A))} {φ : A ⟶ B} (ψ : B ⟶ C) (h : F.map φ.op.op x ∈ G.obj (op (op B))) :
    F.map (φ ≫ ψ).op.op x ∈ G.obj (op (op C)) := by
  have := G.map ψ.op.op h
  rw [Set.mem_preimage, ← types_comp_apply (F.map _) (F.map _), ← F.map_comp] at this
  exact this

/-- Restricting a point `F.map φ x` of `G` along `ψ` gives `F.map (φ ≫ ψ) x`. -/
private theorem toFunctor_map_mk {G : Subfunctor F} {A B C : CommAlgCat.{u} R}
    {x : F.obj (op (op A))} {φ : A ⟶ B} (ψ : B ⟶ C) (h : F.map φ.op.op x ∈ G.obj (op (op B))) :
    G.toFunctor.map ψ.op.op ⟨_, h⟩ = ⟨_, map_comp_mem ψ h⟩ :=
  Subtype.ext (by
    rw [Subfunctor.toFunctor_map_val, ← types_comp_apply (F.map _) (F.map _), ← F.map_comp]
    rfl)

/-- If `f c ∈ (T)` whenever `c / 1 ∈ J`, then `J` lies in the image of `(T)` in `A[1/f]`. -/
private theorem le_map_span {A : Type u} [CommRing A] {f : A} (J : Ideal (Localization.Away f))
    {T : Set A} (hT : ∀ c, algebraMap A _ c ∈ J → f * c ∈ Ideal.span T) :
    J ≤ (Ideal.span T).map (algebraMap A (Localization.Away f)) := by
  rw [← IsLocalization.map_under (M := Submonoid.powers f) (J := J), Ideal.map_le_iff_le_comap]
  intro c hc
  have hfc := Ideal.mem_map_of_mem (algebraMap A (Localization.Away f)) (hT c hc)
  have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f) f
  have := Ideal.mul_mem_left _ (↑(hu.unit⁻¹)) hfc
  rwa [map_mul, ← mul_assoc, IsUnit.val_inv_mul, one_mul] at this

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
      F.map φ.op.op x ∈ G.obj (op (op B)) ↔ I.map φ.hom = ⊤)
    (hkey : ∀ (f : I) {C : CommAlgCat.{u} R} (ψ : A ⟶ C) (hu : IsUnit (ψ.hom f))
      (hyG : F.map ψ.op.op x ∈ G.obj (op (op C))),
      (⟨_, hyG⟩ : G.toFunctor.obj (op (op C))) ∈ H.obj (op (op C)) ↔
        (J f).map (awayLift (f : A) ψ hu).hom = ⊤)
    (hJT : ∀ f : I, J f ≤ (Ideal.span T).map (algebraMap A (Localization.Away (f : A))))
    {B : CommAlgCat.{u} R} (φ : A ⟶ B) (hyG : F.map φ.op.op x ∈ G.obj (op (op B)))
    (hy : (⟨_, hyG⟩ : G.toFunctor.obj (op (op B))) ∈ H.obj (op (op B))) :
    (Ideal.span T).map φ.hom = ⊤ := by
  refine eq_top_of_forall_mem (S := φ.hom '' I) ((hI B φ).1 hyG) ?_
  rintro _ ⟨f, hf, rfl⟩
  -- Over `B[1/φ f]`, the restriction of `x` lies in `H`, so `J f` maps onto the unit ideal.
  let ψ := φ ≫ principalLocalizationMap B (φ.hom f)
  have hu : IsUnit (ψ.hom f) := isUnit_principalLocalizationMap_self B (φ.hom f)
  have hz := H.map (principalLocalizationMap B (φ.hom f)).op.op hy
  rw [Set.mem_preimage, toFunctor_map_mk, hkey ⟨f, hf⟩ ψ hu] at hz
  rw [← map_principalLocalizationMap, Ideal.map_mapₐ, ← CommAlgCat.hom_comp, eq_top_iff, ← hz]
  calc (J ⟨f, hf⟩).map (awayLift f ψ hu).hom
      ≤ ((Ideal.span T).map (principalLocalizationMap A f).hom).map (awayLift f ψ hu).hom := by
        rw [map_principalLocalizationMap]
        exact Ideal.map_mono (hJT ⟨f, hf⟩)
    _ = (Ideal.span T).map ψ.hom := by
        rw [Ideal.map_mapₐ, ← CommAlgCat.hom_comp, principalLocalizationMap_awayLift]

/-- If `(T)` maps onto the unit ideal along `φ`, then the restriction of `x` along `φ` lies in
`H`. -/
private theorem image_ι_mpr (hH : IsOpenSubfunctor H)
    (hkey : ∀ (f : I) {C : CommAlgCat.{u} R} (ψ : A ⟶ C) (hu : IsUnit (ψ.hom f))
      (hyG : F.map ψ.op.op x ∈ G.obj (op (op C))),
      (⟨_, hyG⟩ : G.toFunctor.obj (op (op C))) ∈ H.obj (op (op C)) ↔
        (J f).map (awayLift (f : A) ψ hu).hom = ⊤)
    (hT : ∀ t ∈ T, ∃ (f : I) (c : A), algebraMap A _ c ∈ J f ∧ t = f * c)
    {B : CommAlgCat.{u} R} (φ : A ⟶ B) (hyG : F.map φ.op.op x ∈ G.obj (op (op B)))
    (h : (Ideal.span T).map φ.hom = ⊤) :
    (⟨_, hyG⟩ : G.toFunctor.obj (op (op B))) ∈ H.obj (op (op B)) := by
  obtain ⟨Jy, hJy⟩ := (isOpenSubfunctor_iff H).1 hH B ⟨_, hyG⟩
  -- `Jy` is the unit ideal: it is so over `B[1/φ (f c)]` for each generator `f c` of `(T)`.
  have hJytop : Jy = ⊤ := by
    refine eq_top_of_forall_mem (S := φ.hom '' T) (by rwa [← Ideal.map_span]) ?_
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨f, c, hc, rfl⟩ := hT t ht
    let ψ := φ ≫ principalLocalizationMap B (φ.hom (f * c))
    have hg : IsUnit (ψ.hom f * ψ.hom c) := by
      rw [← map_mul]
      exact isUnit_principalLocalizationMap_self B _
    have hu : IsUnit (ψ.hom f) := isUnit_of_mul_isUnit_left hg
    have hmem := (hkey f ψ hu (map_comp_mem _ hyG)).2 <|
      Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hc) <| by
        rw [← principalLocalizationMap_apply, ← CommAlgCat.comp_apply,
          principalLocalizationMap_awayLift]
        exact isUnit_of_mul_isUnit_right hg
    rw [← map_principalLocalizationMap, ← hJy, toFunctor_map_mk]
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
      (isUnit_principalLocalizationMap_self A f))
  choose J hJ using fun f : I ↦ (isOpenSubfunctor_iff H).1 hH _ ⟨_, hxf f⟩
  let T : Set A := {a | ∃ f : I, ∃ c : A,
    algebraMap A (Localization.Away (f : A)) c ∈ J f ∧ a = f * c}
  -- Along a map `ψ` inverting `f ∈ I`, membership in `H` is read off `J f`.
  have hkey (f : I) {C : CommAlgCat.{u} R} (ψ : A ⟶ C) (hu : IsUnit (ψ.hom f))
      (hyG : F.map ψ.op.op x ∈ G.obj (op (op C))) :
      (⟨_, hyG⟩ : G.toFunctor.obj (op (op C))) ∈ H.obj (op (op C)) ↔
        (J f).map (awayLift (f : A) ψ hu).hom = ⊤ := by
    have e : (⟨_, hyG⟩ : G.toFunctor.obj (op (op C))) =
        G.toFunctor.map (awayLift (f : A) ψ hu).op.op ⟨_, hxf f⟩ := by
      rw [toFunctor_map_mk]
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
      (fun f ↦ le_map_span _ fun c hc ↦
        Ideal.subset_span (show (f : A) * c ∈ T from ⟨f, c, hc, rfl⟩))
      φ hyG hz
  · have hyG : F.map φ.op.op x ∈ G.obj (op (op B)) :=
      (hI B φ).2 (top_le_iff.1 (h.ge.trans (Ideal.map_mono hTI)))
    exact ⟨_, image_ι_mpr hH hkey (fun t ht ↦ ht) φ hyG h, rfl⟩

end TauCeti.FunctorOfPoints
