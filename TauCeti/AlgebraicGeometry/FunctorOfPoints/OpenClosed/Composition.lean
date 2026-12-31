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
* `TauCeti.FunctorOfPoints.exists_ideal_forall_iff_map_eq_top`: an open condition on an open
  condition is open, for test algebras in a class closed under principal localizations.
* `TauCeti.FunctorOfPoints.IsClosedSubfunctor.image_ι`,
  `TauCeti.FunctorOfPoints.IsOpenSubfunctor.image_ι`: closed in closed is closed, and open in open
  is open.
* `TauCeti.FunctorOfPoints.IsOpenImmersion.id`, `TauCeti.FunctorOfPoints.IsOpenImmersion.of_isIso`,
  `TauCeti.FunctorOfPoints.IsOpenImmersion.comp`: identities, isomorphisms and composites of open
  immersions are open immersions; and `TauCeti.FunctorOfPoints.IsOpenImmersion.of_comp`: if
  `q ≫ p` is an open immersion and `p` is a monomorphism, `q` is an open immersion.
* `TauCeti.FunctorOfPoints.IsClosedImmersion.id`,
  `TauCeti.FunctorOfPoints.IsClosedImmersion.of_isIso`,
  `TauCeti.FunctorOfPoints.IsClosedImmersion.comp`,
  `TauCeti.FunctorOfPoints.IsClosedImmersion.of_comp`: the same for closed immersions.
* `TauCeti.FunctorOfPoints.IsClosedImmersion.whiskerRight_uliftFunctor`,
  `TauCeti.FunctorOfPoints.IsClosedImmersion.exists_iso_comp_uliftFunctor`: closed immersions
  remain closed when the values are lifted to a larger universe, and every closed immersion into
  such a lift arises from a closed subfunctor.

## References

* M. Demazure, P. Gabriel, *Groupes algébriques I*, I.1.3.6 and I.2.4.1.
* J. C. Jantzen, *Representations of algebraic groups*, I.1.7 and I.1.12.
-/

public section

open CategoryTheory Opposite Limits

universe u w w'

namespace TauCeti.FunctorOfPoints

open _root_.CommAlgCat Subfunctor

variable {R : Type u} [CommRing R] {F F' F'' : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type w}

/-- The pullback of a closed subfunctor `G ⊆ F` along the point `h_A ⟶ F` given by `x ∈ F(A)` is the
quotient map `h_(A ⧸ I) ⟶ h_A`, for the ideal `I` cutting out `G` at `x`. -/
theorem IsClosedSubfunctor.exists_isPullback {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}
    {G : Subfunctor F} (hG : IsClosedSubfunctor G) {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    ∃ (I : Ideal A) (fst : yoneda.obj (op (of R (A ⧸ I))) ⟶ G.toFunctor),
      IsPullback fst (yoneda.map (quotientMk I).op) G.ι (yonedaEquiv.symm x) := by
  obtain ⟨I, hI⟩ := (isClosedSubfunctor_iff_preimage G).1 hG A x
  have hrange : Subfunctor.range (yoneda.map (quotientMk I).op ≫ yonedaEquiv.symm x) ≤ G := by
    rw [Subfunctor.range_comp, Subfunctor.image_le_iff, ← closedSubfunctor_eq_range, ← hI]
  refine ⟨I, Subfunctor.lift _ hrange, NatTrans.isPullback_of_preimage_range _ _ _ _
    (Subfunctor.lift_ι _ _) ?_⟩
  rw [Subfunctor.range_ι, hI, closedSubfunctor_eq_range]

/-- The inclusion of a closed subfunctor is relatively representable. -/
theorem IsClosedSubfunctor.relativelyRepresentable {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}
    {G : Subfunctor F} (hG : IsClosedSubfunctor G) : yoneda.relativelyRepresentable G.ι := by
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

/-- **An open condition on an open condition is open.** Let `W` be a class of `R`-algebras closed
under principal localizations, let `A` be in `W` and let `P` be a condition on the maps from `A` to
algebras in `W`. Suppose that `P` implies that the ideal `I` of `A` generates the unit ideal, and
that `P` is an open condition over every algebra in which `I` does so. Then `P` is an open
condition. -/
theorem exists_ideal_forall_iff_map_eq_top {W : ObjectProperty (CommAlgCat.{u} R)}
    (hW : ∀ ⦃B : CommAlgCat.{u} R⦄, W B → ∀ b : B, W (of R (Localization.Away b)))
    {A : CommAlgCat.{u} R} (hA : W A) {I : Ideal A}
    {P : ∀ ⦃B : CommAlgCat.{u} R⦄, W B → (A ⟶ B) → Prop}
    (hPI : ∀ ⦃B : CommAlgCat.{u} R⦄ (hB : W B) (φ : A ⟶ B),
      P hB φ → I.map (φ.hom : A →+* B) = ⊤)
    (hP : ∀ ⦃B : CommAlgCat.{u} R⦄, W B → ∀ φ : A ⟶ B, I.map (φ.hom : A →+* B) = ⊤ →
      ∃ J : Ideal B, ∀ ⦃C : CommAlgCat.{u} R⦄ (hC : W C) (χ : B ⟶ C),
        P hC (φ ≫ χ) ↔ J.map (χ.hom : B →+* C) = ⊤) :
    ∃ J : Ideal A, ∀ ⦃B : CommAlgCat.{u} R⦄ (hB : W B) (φ : A ⟶ B),
      P hB φ ↔ J.map (φ.hom : A →+* B) = ⊤ := by
  -- `P` is stable under composition, since it is an open condition where it holds.
  have hcomp {B C : CommAlgCat.{u} R} (hB : W B) (hC : W C) (φ : A ⟶ B) (χ : B ⟶ C)
      (h : P hB φ) : P hC (φ ≫ χ) := by
    obtain ⟨J, hJ⟩ := hP hB φ (hPI hB φ h)
    have hJ' : J = ⊤ := by simpa using (hJ hB (𝟙 B)).1 (by rwa [Category.comp_id])
    exact (hJ hC χ).2 (by rw [hJ', Ideal.map_top])
  -- For `a ∈ I` let `J a ⊆ A[1/a]` cut out `P` on the maps inverting `a`. Then `P` is cut out by
  -- the products `a c` with `a ∈ I` and `c / 1 ∈ J a`.
  choose J hJ using fun a : I ↦ hP (hW hA a) (principalLocalizationMap A a)
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ a.property)
      (isUnit_principalLocalizationMap_apply _))
  let T : Set A := {t | ∃ (a : I) (c : A),
    algebraMap A (Localization.Away (a : A)) c ∈ J a ∧ t = a * c}
  refine ⟨Ideal.span T, fun B hB φ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · refine Ideal.eq_top_of_map_algebraMap_away_eq_top_of_span_eq_top (s := φ.hom '' I)
      (hPI hB φ h) ?_
    rintro _ ⟨a, ha, rfl⟩
    -- Over `B[1/φ a]` the map factors through `A[1/a]`, so `J a` generates the unit ideal.
    obtain ⟨ψ, hψ, _⟩ := (existsUnique_principalLocalizationMap_comp_eq_iff a
      (φ ≫ principalLocalizationMap B (φ a))).2 (isUnit_principalLocalizationMap_apply _)
    have hJa := (hJ ⟨a, ha⟩ (hW hB (φ a)) ψ).1 (hψ ▸ hcomp hB _ φ _ h)
    have hle : J ⟨a, ha⟩ ≤ (Ideal.span T).map (algebraMap A (Localization.Away a)) :=
      IsLocalization.Away.le_map_of_mul_mem _ fun c hc ↦ Ideal.subset_span ⟨⟨a, ha⟩, c, hc, rfl⟩
    rw [← map_principalLocalizationMap_hom, Ideal.map_mapₐ, ← CommAlgCat.hom_comp, ← hψ,
      CommAlgCat.hom_comp, ← Ideal.map_mapₐ, map_principalLocalizationMap_hom]
    exact top_le_iff.1 (hJa.ge.trans (Ideal.map_mono hle))
  · have hTI : Ideal.span T ≤ I :=
      Ideal.span_le.2 fun _ ⟨a, c, _, h⟩ ↦ h ▸ I.mul_mem_right c a.property
    obtain ⟨J', hJ'⟩ := hP hB φ (top_le_iff.1 (h.ge.trans (Ideal.map_mono hTI)))
    -- `J'` is the unit ideal: it is so over `B[1/φ (a c)]` for each generator `a c` of `(T)`.
    have hJtop : J' = ⊤ := by
      refine Ideal.eq_top_of_map_algebraMap_away_eq_top_of_span_eq_top (s := φ.hom '' T)
        (by simpa only [Ideal.map_span, RingHom.coe_coe] using h) ?_
      rintro _ ⟨_, ⟨a, c, hc, rfl⟩, rfl⟩
      let r := principalLocalizationMap B (φ (a * c))
      have hac : IsUnit ((φ ≫ r) a * (φ ≫ r) c) :=
        map_mul (φ ≫ r).hom (a : A) c ▸ isUnit_principalLocalizationMap_apply (φ (a * c))
      obtain ⟨ψ, hψ, _⟩ := (existsUnique_principalLocalizationMap_comp_eq_iff (a : A) _).2
        (isUnit_of_mul_isUnit_left hac)
      have hc' : IsUnit (ψ (algebraMap A (Localization.Away (a : A)) c)) := by
        rw [← principalLocalizationMap_apply, ← CommAlgCat.comp_apply, hψ]
        exact isUnit_of_mul_isUnit_right hac
      have := (hJ a (hW hB _) ψ).2 (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hc) hc')
      rw [← map_principalLocalizationMap_hom]
      exact (hJ' _ _).1 (hψ ▸ this)
    simpa using (hJ' hB (𝟙 B)).2 (by rw [hJtop, Ideal.map_top])

/-- An open subfunctor of an open subfunctor is open. -/
theorem IsOpenSubfunctor.image_ι {G : Subfunctor F} (hG : IsOpenSubfunctor G)
    {H : Subfunctor G.toFunctor} (hH : IsOpenSubfunctor H) :
    IsOpenSubfunctor (H.image G.ι) := by
  rw [isOpenSubfunctor_iff]
  intro A x
  obtain ⟨I, hI⟩ := (isOpenSubfunctor_iff G).1 hG A x
  suffices h : ∀ ⦃B : CommAlgCat.{u} R⦄, True → ∀ φ : A ⟶ B, I.map (φ.hom : A →+* B) = ⊤ →
      ∃ J : Ideal B, ∀ ⦃C : CommAlgCat.{u} R⦄, True → ∀ χ : B ⟶ C,
        F.map (φ ≫ χ).op.op x ∈ (H.image G.ι).obj (op (op C)) ↔ J.map (χ.hom : B →+* C) = ⊤ by
    obtain ⟨J, hJ⟩ := exists_ideal_forall_iff_map_eq_top (W := fun _ ↦ True) (I := I)
      (fun _ _ _ ↦ trivial) (A := A) trivial
      (P := fun B _ φ ↦ F.map φ.op.op x ∈ (H.image G.ι).obj (op (op B)))
      (fun B _ φ ⟨y, _, hy⟩ ↦ (hI B φ).1 (hy ▸ y.property)) h
    exact ⟨J, fun B φ ↦ hJ trivial φ⟩
  intro B _ φ hφ
  -- Over `B` the restriction of `x` lies in `G`, where `H` is open.
  have hx := (hI B φ).2 hφ
  obtain ⟨J, hJ⟩ := (isOpenSubfunctor_iff H).1 hH B ⟨_, hx⟩
  refine ⟨J, fun C _ χ ↦ .trans ?_ (hJ C χ)⟩
  rw [G.toFunctor_map_mk_of_comp_eq (op_op_comp φ χ) hx]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ (Subtype.ext hyx : y = ⟨_, _⟩) ▸ hy, fun h ↦ ⟨_, h, rfl⟩⟩

/-! ### Composites of open and of closed immersions -/

/-- Let `p : F' ⟶ F` be a monomorphism of presheaves and `q : F'' ⟶ F'` any morphism. If `F'` is
identified with the subfunctor `range p` of `F`, then `range q`, regarded as a subfunctor of
`range p`, is the range of `q ≫ p`. -/
private theorem image_ι_preimage_range (q : F'' ⟶ F') (p : F' ⟶ F) [Mono p] :
    ((Subfunctor.range q).preimage (inv (Subfunctor.toRange p))).image (Subfunctor.range p).ι =
      Subfunctor.range (q ≫ p) := by
  let e : F' ≅ (Subfunctor.range p).toFunctor := asIso (Subfunctor.toRange p)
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

/-- For a monomorphism `p`, the range of `q` is the preimage under `p` of the range of `q ≫ p`. -/
private theorem range_eq_preimage_range_comp (q : F'' ⟶ F') (p : F' ⟶ F) [Mono p] :
    Subfunctor.range q = (Subfunctor.range (q ≫ p)).preimage p := by
  rw [Subfunctor.range_comp]
  exact Subfunctor.ext (funext fun X ↦ (Set.preimage_image_eq _
    ((mono_iff_injective (p.app X)).1 inferInstance)).symm)

/-- An isomorphism of presheaves is an open immersion: it is bijective, with range all of `F`. -/
theorem IsOpenImmersion.of_isIso (p : F' ⟶ F) [IsIso p] :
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
theorem IsOpenImmersion.comp {q : F'' ⟶ F'} {p : F' ⟶ F} (hq : IsOpenImmersion q)
    (hp : IsOpenImmersion p) : IsOpenImmersion (q ≫ p) where
  injective X _ _ h :=
    hq.injective X (hp.injective X (by simpa only [NatTrans.comp_app_apply] using h))
  isOpenSubfunctor_range := by
    have := hp.mono
    exact image_ι_preimage_range q p ▸
      hp.isOpenSubfunctor_range.image_ι (hq.isOpenSubfunctor_range.preimage _)

/-- If `q ≫ p` is an open immersion and `p` is a monomorphism, `q` is an open immersion: it is
injective since `q ≫ p` is, and its range is the preimage under `p` of the open range of
`q ≫ p`, as `p` is injective. -/
theorem IsOpenImmersion.of_comp {q : F'' ⟶ F'} {p : F' ⟶ F} [Mono p]
    (hqp : IsOpenImmersion (q ≫ p)) : IsOpenImmersion q where
  injective X _ _ h := hqp.injective X (by simp [h])
  isOpenSubfunctor_range :=
    range_eq_preimage_range_comp q p ▸ hqp.isOpenSubfunctor_range.preimage p

/-- An isomorphism of presheaves is a closed immersion: it is bijective, with range all of `F`. -/
theorem IsClosedImmersion.of_isIso (p : F' ⟶ F) [IsIso p] : IsClosedImmersion p where
  injective X := ((forget _).mapIso ((asIso p).app X)).toEquiv.injective
  isClosedSubfunctor_range := by
    rw [Subfunctor.range_eq_top]
    exact isClosedSubfunctor_top

/-- The identity of a presheaf is a closed immersion: its range is all of `F`. -/
theorem IsClosedImmersion.id : IsClosedImmersion (𝟙 F) :=
  .of_isIso _

/-- A composite of closed immersions is a closed immersion, since a closed subfunctor of a closed
subfunctor is closed (`TauCeti.FunctorOfPoints.IsClosedSubfunctor.image_ι`). -/
theorem IsClosedImmersion.comp {q : F'' ⟶ F'} {p : F' ⟶ F} (hq : IsClosedImmersion q)
    (hp : IsClosedImmersion p) : IsClosedImmersion (q ≫ p) where
  injective X _ _ h :=
    hq.injective X (hp.injective X (by simpa only [NatTrans.comp_app_apply] using h))
  isClosedSubfunctor_range := by
    have := hp.mono
    exact image_ι_preimage_range q p ▸
      hp.isClosedSubfunctor_range.image_ι (hq.isClosedSubfunctor_range.preimage _)

/-- If `q ≫ p` is a closed immersion and `p` is a monomorphism, `q` is a closed immersion: its range
is the preimage under `p` of the closed range of `q ≫ p`. -/
theorem IsClosedImmersion.of_comp {q : F'' ⟶ F'} {p : F' ⟶ F} [Mono p]
    (hqp : IsClosedImmersion (q ≫ p)) : IsClosedImmersion q where
  injective X _ _ h := hqp.injective X (by simp [h])
  isClosedSubfunctor_range :=
    range_eq_preimage_range_comp q p ▸ hqp.isClosedSubfunctor_range.preimage p

/-- A closed immersion of presheaves remains one when the values are lifted to a larger universe. -/
theorem IsClosedImmersion.whiskerRight_uliftFunctor {p : F' ⟶ F} (hp : IsClosedImmersion p) :
    IsClosedImmersion (Functor.whiskerRight p uliftFunctor.{w'}) where
  injective X := ULift.map_injective.2 (hp.injective X)
  isClosedSubfunctor_range := (isClosedSubfunctor_iff _).2 fun A x ↦ by
    obtain ⟨I, hI⟩ := (isClosedSubfunctor_iff _).1 hp.isClosedSubfunctor_range A x.down
    exact ⟨I, fun B φ ↦ .trans ⟨fun ⟨y, hy⟩ ↦ ⟨y.down, congrArg ULift.down hy⟩,
      fun ⟨y, hy⟩ ↦ ⟨⟨y⟩, congrArg ULift.up hy⟩⟩ (hI B φ)⟩

/-- A presheaf with a closed immersion into the lift of `F` to a larger universe is itself, up to
isomorphism, the lift of a closed subfunctor of `F`. -/
theorem IsClosedImmersion.exists_iso_comp_uliftFunctor
    {G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type (max w w')} {p : G ⟶ F ⋙ uliftFunctor.{w'}}
    (hp : IsClosedImmersion p) :
    ∃ S : Subfunctor F, IsClosedSubfunctor S ∧ ∃ e : G ≅ S.toFunctor ⋙ uliftFunctor.{w'},
      e.hom ≫ Functor.whiskerRight S.ι uliftFunctor.{w'} = p := by
  have := hp.mono
  let S : Subfunctor F :=
    { obj A := {x | ULift.up x ∈ (Subfunctor.range p).obj A}
      map f _ hx := (Subfunctor.range p).map f hx }
  have hS : IsClosedSubfunctor S := (isClosedSubfunctor_iff S).2 fun A x ↦
    (isClosedSubfunctor_iff _).1 hp.isClosedSubfunctor_range A (ULift.up x)
  have := (hS.isClosedImmersion_ι.whiskerRight_uliftFunctor.{u, w, w'}).mono
  have hr : Subfunctor.range (Functor.whiskerRight S.ι uliftFunctor.{w'}) =
      Subfunctor.range p := by
    ext A x
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.down.property, fun hx ↦ ⟨⟨⟨x.down, hx⟩⟩, rfl⟩⟩
  refine ⟨S, hS, Subfunctor.isoOfRangeEq p rfl ≪≫ (Subfunctor.isoOfRangeEq _ hr).symm, ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc,
    (Iso.inv_comp_eq _).2 (Subfunctor.isoOfRangeEq_hom_ι _ hr).symm,
    Subfunctor.isoOfRangeEq_hom_ι]

end TauCeti.FunctorOfPoints
