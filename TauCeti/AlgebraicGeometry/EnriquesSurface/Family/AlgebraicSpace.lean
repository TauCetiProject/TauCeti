/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Proper
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Pullback
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Smooth
public import TauCeti.AlgebraicGeometry.EnriquesSurface.Family
import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleLocal.Descent
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Fpqc.Cover
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Points.Geometric
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Smooth.GeometricFiber
import TauCeti.AlgebraicGeometry.EnriquesSurface.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent

/-!
# Families of Enriques surfaces whose total space is an algebraic space

A **family of Enriques surfaces** over a scheme `S` is an algebraic space `Y` with a flat and proper
morphism `f : Y ⟶ S` of finite presentation whose geometric fibres are Enriques surfaces: for every
algebraically closed field `Ω` and every point `Spec Ω ⟶ S`, the fibre product `Y ×_S Spec Ω` is
represented by an Enriques surface over `Ω`. This is the predicate
`TauCeti.AlgebraicGeometry.Spaces.IsEnriquesFamilySpace` on morphisms of algebraic spaces; the base
can be any algebraic space, and a scheme `S` is included as `AlgSpace.ofScheme.obj S`. The total
space need not be a scheme. This is the notion of family in the moduli problem of Enriques surfaces,
in which fppf descent data for families are to be effective.

* If `f` is representable by schemes, for instance if `Y` and `S` are schemes, the notion agrees
  with the families `TauCeti.AlgebraicGeometry.IsEnriquesFamily` of schemes. Consequently a fibre
  over a field which is represented by a scheme is an Enriques surface, whether the field is
  algebraically closed or not.
* Families are smooth, and stable under base change along every morphism to `S`.
* Families descend along fppf covers `S' ⟶ S`: a geometric point of `S` lifts to `S'` over the same
  field, so the geometric fibres of `f` are geometric fibres of its base change to `S'`.

The families are the objects of a category `EnriquesFamilySpace`, whose arrows are the cartesian
squares; it is the category `CategoryTheory.MorphismProperty.CartesianArrow` for the property
`enriquesFamilySpaces`. The functor that remembers the base makes it a category fibred in groupoids
over algebraic spaces (`MorphismProperty.CartesianArrow.isFiberedInGroupoids_forget`). Its fibre
over a scheme `S` is the groupoid of families of Enriques surfaces over `S` and their isomorphisms
over `S` (`MorphismProperty.CartesianArrow.homOverIdEquivIsoOver`), the groupoid of `S`-points of
the moduli problem.

## Main declarations

* `TauCeti.AlgebraicGeometry.Spaces.IsEnriquesFamilySpace`: families of Enriques surfaces.
* `TauCeti.AlgebraicGeometry.Spaces.isEnriquesFamilySpace_ofScheme_map_iff` and
  `TauCeti.AlgebraicGeometry.Spaces.presheaf_isEnriquesFamily_iff`: agreement with families of
  schemes.
* `TauCeti.AlgebraicGeometry.Spaces.IsEnriquesFamilySpace.of_isPullback`: base change.
* `TauCeti.AlgebraicGeometry.Spaces.IsEnriquesFamilySpace.smoothSpace`: families are smooth.
* `TauCeti.AlgebraicGeometry.Spaces.IsEnriquesFamilySpace.of_isPullback_of_fppf`: fppf descent.
* `TauCeti.AlgebraicGeometry.Spaces.isEnriquesFamilySpace_iff_exists_iso`: over an algebraically
  closed field, the families are the Enriques surfaces.
* `TauCeti.AlgebraicGeometry.Spaces.EnriquesFamilySpace`: the category of families and cartesian
  squares, fibred in groupoids over algebraic spaces.

## References

* S. Schröer, *There is no Enriques surface over the integers*, Ann. of Math. 197 (2023), §5,
  p. 14; [arXiv:2004.07025v3](https://arxiv.org/abs/2004.07025v3).
-/

public section

open CategoryTheory Limits MorphismProperty

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

/-- A morphism of algebraic spaces `f : Y ⟶ S`, where `S` is for instance a scheme, is a **family of
Enriques surfaces** if it is flat, proper and locally of finite presentation, and for every point
`s : Spec Ω ⟶ S` with values in an algebraically closed field the fibre product `Y ×_S Spec Ω` is
represented by an Enriques surface over `Ω`. A proper morphism is quasi-compact and separated, so
such an `f` is of finite presentation. -/
structure IsEnriquesFamilySpace {Y S : AlgSpace.{u}} (f : Y ⟶ S) : Prop where
  /-- A family of Enriques surfaces is flat. -/
  flatSpace : FlatSpace f.hom
  /-- A family of Enriques surfaces is proper. -/
  isProperSpace : IsProperSpace f.hom
  /-- A family of Enriques surfaces is locally of finite presentation. -/
  locallyOfFinitePresentationSpace : LocallyOfFinitePresentationSpace f.hom
  /-- Every geometric fibre of a family of Enriques surfaces is represented by an Enriques
  surface. -/
  exists_isEnriques (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (s : AlgSpace.ofScheme.obj (Spec (.of Ω)) ⟶ S) :
    ∃ (Z : Scheme.{u}) (_ : Z.Over (Spec (.of Ω))) (p : AlgSpace.ofScheme.obj Z ⟶ Y),
      IsPullback p (AlgSpace.ofScheme.map (Z ↘ Spec (.of Ω))) f s ∧ IsEnriques Ω Z

/-- **Agreement with families of schemes.** A morphism of schemes is a family of Enriques surfaces
as a morphism of algebraic spaces exactly when it is a family of Enriques surfaces. -/
@[simp]
theorem isEnriquesFamilySpace_ofScheme_map_iff {Y S : Scheme.{u}} {f : Y ⟶ S} :
    IsEnriquesFamilySpace (AlgSpace.ofScheme.map f) ↔ IsEnriquesFamily f := by
  refine ⟨fun h ↦ ⟨FlatSpace.yoneda_map_iff.1 h.flatSpace,
    IsProperSpace.yoneda_map_iff.1 h.isProperSpace,
    LocallyOfFinitePresentationSpace.yoneda_map_iff.1 h.locallyOfFinitePresentationSpace,
    fun Ω _ _ s ↦ ?_⟩, fun h ↦ ⟨FlatSpace.yoneda_map_iff.2 h.flat,
    IsProperSpace.yoneda_map_iff.2 h.isProper,
    LocallyOfFinitePresentationSpace.yoneda_map_iff.2 h.locallyOfFinitePresentation,
    fun Ω _ _ s ↦ ?_⟩⟩
  · let : (pullback f s).Over (Spec (.of Ω)) := ⟨pullback.snd f s⟩
    obtain ⟨Z, _, p, H, hZ⟩ := h.exists_isEnriques Ω (AlgSpace.ofScheme.map s)
    obtain ⟨p, rfl⟩ := AlgSpace.ofScheme.map_surjective p
    have H' : IsPullback p (Z ↘ Spec (.of Ω)) f s := H.of_map_of_faithful AlgSpace.ofScheme
    have : H'.isoPullback.hom.IsOver (Spec (.of Ω)) := ⟨H'.isoPullback_hom_snd⟩
    exact (isEnriques_iff_of_isIso H'.isoPullback.hom).1 hZ
  · obtain ⟨s, rfl⟩ := AlgSpace.ofScheme.map_surjective s
    let : (pullback f s).Over (Spec (.of Ω)) := ⟨pullback.snd f s⟩
    exact ⟨pullback f s, this, AlgSpace.ofScheme.map (pullback.fst f s),
      (IsPullback.of_hasPullback f s).map AlgSpace.ofScheme,
      h.isEnriques_pullback_of_isAlgClosed Ω s⟩

namespace IsEnriquesFamilySpace

variable {Y Y' S S' : AlgSpace.{u}} {f : Y ⟶ S} {f' : Y' ⟶ S'} {g : Y' ⟶ Y} {b : S' ⟶ S}

/-- **Base change of families of Enriques surfaces.** The base change `f' : Y' ⟶ S'` of a family
`f : Y ⟶ S` along any morphism `b : S' ⟶ S`, given as a cartesian square, is a family. -/
theorem of_isPullback (h : IsEnriquesFamilySpace f) (sq : IsPullback g f' f b) :
    IsEnriquesFamilySpace f' where
  flatSpace :=
    h.flatSpace.of_isPullback (sq.map AlgSpace.toPresheaf) S'.property.exists_etaleAtlas
  isProperSpace :=
    h.isProperSpace.of_isPullback (sq.map AlgSpace.toPresheaf) S'.property.exists_etaleAtlas
  locallyOfFinitePresentationSpace := h.locallyOfFinitePresentationSpace.of_isPullback
    (sq.map AlgSpace.toPresheaf) S'.property.exists_etaleAtlas
  exists_isEnriques Ω _ _ s := by
    obtain ⟨Z, _, p, H, hZ⟩ := h.exists_isEnriques Ω (s ≫ b)
    exact ⟨Z, _, _, H.of_right' sq, hZ⟩

/-- Families of Enriques surfaces are stable under base change. -/
instance isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange @IsEnriquesFamilySpace.{u} where
  of_isPullback sq h := h.of_isPullback sq

/-- Being a family of Enriques surfaces is invariant under isomorphism. In particular an algebraic
space over `S` isomorphic over `S` to a family of Enriques surfaces is one. -/
instance respectsIso : MorphismProperty.RespectsIso @IsEnriquesFamilySpace.{u} :=
  MorphismProperty.IsStableUnderBaseChange.respectsIso

/-- **The fibres of a family of Enriques surfaces are Enriques surfaces**: if the fibre of a family
at a point `Spec K ⟶ S` with values in any field is represented by a scheme `Z`, then `Z` is an
Enriques surface over `K`. Over an algebraically closed field the fibre is always represented by a
scheme, by `IsEnriquesFamilySpace.exists_isEnriques`. -/
theorem isEnriques_of_isPullback (h : IsEnriquesFamilySpace f) {K : Type u} [Field K]
    {Z : Scheme.{u}} [Z.Over (Spec (.of K))] {p : AlgSpace.ofScheme.obj Z ⟶ Y}
    {s : AlgSpace.ofScheme.obj (Spec (.of K)) ⟶ S}
    (H : IsPullback p (AlgSpace.ofScheme.map (Z ↘ Spec (.of K))) f s) : IsEnriques K Z :=
  isEnriquesFamily_iff_isEnriques.1 (isEnriquesFamilySpace_ofScheme_map_iff.1 (h.of_isPullback H))

/-- **Families of Enriques surfaces are smooth**, because they are flat and locally of finite
presentation with smooth geometric fibres. -/
theorem smoothSpace (h : IsEnriquesFamilySpace f) : SmoothSpace f.hom := by
  refine .of_forall_pullback_snd_isAlgClosed h.flatSpace
    h.locallyOfFinitePresentationSpace fun Ω _ _ s ↦ ?_
  obtain ⟨Z, _, p, H, hZ⟩ := h.exists_isEnriques Ω (ObjectProperty.homMk s)
  have H' : IsPullback p.hom (yoneda.map (Z ↘ Spec (.of Ω))) f.hom s := H.map AlgSpace.toPresheaf
  have := hZ.smoothOfRelativeDimension
  rw [← H'.isoPullback_inv_snd]
  exact (SmoothSpace.cancel_left_of_respectsIso _ _).2
    (SmoothSpace.yoneda_map_iff.2 (SmoothOfRelativeDimension.smooth 2 _))

/-- **Fppf descent of families of Enriques surfaces.** Let `b : S' ⟶ S` be a morphism of algebraic
spaces representable by surjective flat morphisms locally of finite presentation, for instance an
fppf cover of schemes. If the base change `f' : Y' ⟶ S'` of a morphism `f : Y ⟶ S` along `b` is a
family of Enriques surfaces, then so is `f`. -/
theorem of_isPullback_of_fppf (sq : IsPullback g f' f b)
    (hb : MorphismProperty.presheaf (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) b.hom)
    (h : IsEnriquesFamilySpace f') : IsEnriquesFamilySpace f := by
  have hY := Y.property
  have hS := S.property
  have hb' := presheaf_isFpqcCover_of_fppf hb
  have key {P : MorphismProperty SchemePresheaf.{u}} [P.RespectsIso] (hP : P f'.hom) :
      P (pullback.snd f.hom b.hom) := by
    have sq' : IsPullback g.hom f'.hom f.hom b.hom := sq.map AlgSpace.toPresheaf
    rw [← sq'.isoPullback_inv_snd]
    exact (P.cancel_left_of_respectsIso _ _).2 hP
  refine ⟨?_, .of_pullback_snd_of_isFpqcCover hY.exists_etaleAtlas hY.representableDiagonal
    hS.exists_etaleAtlas hS.representableDiagonal hb' (key h.isProperSpace), ?_, fun Ω _ _ s ↦ ?_⟩
  · have := key h.flatSpace
    rw [flatSpace_def] at this ⊢
    exact .of_pullback_snd_of_isFpqcCover hb' hY.exists_etaleAtlas hS.exists_etaleAtlas
      hS.representableDiagonal this
  · have := key h.locallyOfFinitePresentationSpace
    rw [locallyOfFinitePresentationSpace_def] at this ⊢
    exact .of_pullback_snd_of_isFpqcCover hb' hY.exists_etaleAtlas hS.exists_etaleAtlas
      hS.representableDiagonal this
  · -- The geometric point `s` lifts to `S'`, so the fibre of `f` at `s` is a fibre of `f'`.
    obtain ⟨s', hs'⟩ := exists_comp_eq_of_presheaf_surjective_inf_locallyOfFiniteType
      (relative_monotone (fun _ _ _ ⟨⟨h₁, _⟩, _⟩ ↦ ⟨h₁, inferInstance⟩) _ hb) s.hom
    let t : AlgSpace.ofScheme.obj (Spec (.of Ω)) ⟶ S' := ObjectProperty.homMk s'
    obtain rfl : t ≫ b = s := by
      ext1
      exact hs'
    obtain ⟨Z, _, p, H, hZ⟩ := h.exists_isEnriques Ω t
    exact ⟨Z, _, _, H.paste_horiz sq, hZ⟩

/-- Being a family of Enriques surfaces descends along the morphisms of algebraic spaces
representable by surjective flat morphisms locally of finite presentation. -/
instance descendsAlong_fppf : MorphismProperty.DescendsAlong @IsEnriquesFamilySpace.{u}
    ((MorphismProperty.presheaf
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)).inverseImage AlgSpace.toPresheaf) where
  of_isPullback sq hb h := h.of_isPullback_of_fppf sq.flip hb

end IsEnriquesFamilySpace

/-- **Agreement on representable morphisms.** All base changes to schemes of a morphism of algebraic
spaces are represented by families of Enriques surfaces of schemes exactly when the morphism is
representable by schemes and is a family of Enriques surfaces. Every morphism from a scheme to an
algebraic space is representable by schemes. -/
theorem presheaf_isEnriquesFamily_iff {Y S : AlgSpace.{u}} {f : Y ⟶ S} :
    MorphismProperty.presheaf @IsEnriquesFamily f.hom ↔
      yoneda.relativelyRepresentable f.hom ∧ IsEnriquesFamilySpace f := by
  -- The squares exhibiting the base changes to schemes are cartesian squares of algebraic spaces.
  have sq (hf : yoneda.relativelyRepresentable f.hom) {T : Scheme.{u}}
      (t : AlgSpace.ofScheme.obj T ⟶ S) :
      IsPullback (ObjectProperty.homMk (hf.fst t.hom) : AlgSpace.ofScheme.obj _ ⟶ Y)
        (AlgSpace.ofScheme.map (hf.snd t.hom)) f t :=
    .of_map AlgSpace.toPresheaf.{u} (by ext1; exact hf.w t.hom) (hf.isPullback t.hom)
  refine ⟨fun h ↦ ⟨h.rep, ?_⟩, fun ⟨hf, h⟩ ↦ ?_⟩
  · have hS := S.property.exists_etaleAtlas
    refine ⟨(FlatSpace.iff_presheaf hS h.rep).2 (relative_monotone (fun _ _ _ h ↦ h.flat) _ h),
      (IsProperSpace.iff_presheaf hS h.rep).2 (relative_monotone (fun _ _ _ h ↦ h.isProper) _ h),
      (LocallyOfFinitePresentationSpace.iff_presheaf hS h.rep).2
        (relative_monotone (fun _ _ _ h ↦ h.locallyOfFinitePresentation) _ h), fun Ω _ _ s ↦ ?_⟩
    let : (h.rep.pullback s.hom).Over (Spec (.of Ω)) := ⟨h.rep.snd s.hom⟩
    exact ⟨_, this, _, sq h.rep s,
      isEnriquesFamily_iff_isEnriques.1 (h.property_snd s.hom)⟩
  · have : MorphismProperty.RespectsIso @IsEnriquesFamily.{u} :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    exact relative_of_snd hf fun T t ↦ isEnriquesFamilySpace_ofScheme_map_iff.1
      (h.of_isPullback (sq hf (ObjectProperty.homMk t)))

/-- **Families over an algebraically closed field.** An algebraic space `Y` over an algebraically
closed field `Ω` is a family of Enriques surfaces over `Spec Ω` exactly when it is represented by an
Enriques surface over `Ω`. -/
theorem isEnriquesFamilySpace_iff_exists_iso {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {Y : AlgSpace.{u}} {f : Y ⟶ AlgSpace.ofScheme.obj (Spec (.of Ω))} :
    IsEnriquesFamilySpace f ↔
      ∃ (Z : Scheme.{u}) (_ : Z.Over (Spec (.of Ω))) (e : AlgSpace.ofScheme.obj Z ≅ Y),
        e.hom ≫ f = AlgSpace.ofScheme.map (Z ↘ Spec (.of Ω)) ∧ IsEnriques Ω Z := by
  refine ⟨fun h ↦ ?_, fun ⟨Z, _, e, he, hZ⟩ ↦ ?_⟩
  · obtain ⟨Z, _, p, H, hZ⟩ := h.exists_isEnriques Ω (𝟙 _)
    have : IsIso p := H.isIso_fst_of_isIso
    exact ⟨Z, _, asIso p, H.w.trans (Category.comp_id _), hZ⟩
  · refine (MorphismProperty.cancel_left_of_respectsIso @IsEnriquesFamilySpace.{u} e.hom f).1 ?_
    rw [he]
    exact isEnriquesFamilySpace_ofScheme_map_iff.2 hZ.isEnriquesFamily

/-! ### The category of families -/

/-- The property of morphisms of algebraic spaces of being a family of Enriques surfaces. This is
`IsEnriquesFamilySpace` as a term of `MorphismProperty AlgSpace`, the form in which constructions
such as `MorphismProperty.CartesianArrow` take it. -/
abbrev enriquesFamilySpaces : MorphismProperty AlgSpace.{u} := @IsEnriquesFamilySpace

/-- The category of **families of Enriques surfaces** whose total space is an algebraic space, over
a varying base: its objects are the families `hom : total ⟶ base`, and its arrows are the cartesian
squares. The functor `MorphismProperty.CartesianArrow.forget` that remembers the base makes it a
category fibred in groupoids over algebraic spaces. The base change of a family along a morphism to
its base is `MorphismProperty.CartesianArrow.baseChange`, functorial by
`MorphismProperty.CartesianArrow.baseChangeMap`. -/
abbrev EnriquesFamilySpace := enriquesFamilySpaces.{u}.CartesianArrow

end TauCeti.AlgebraicGeometry.Spaces
