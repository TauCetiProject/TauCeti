/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EnriquesSurface.Basic
public import TauCeti.CategoryTheory.FiberedCategory.Fibered.CartesianArrow
public import Mathlib.CategoryTheory.MorphismProperty.Descent
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber
import TauCeti.AlgebraicGeometry.Descent.Proper
import TauCeti.AlgebraicGeometry.EnriquesSurface.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Families of Enriques surfaces

A morphism of schemes `f : Y ⟶ S` is a **family of Enriques surfaces**
(`TauCeti.AlgebraicGeometry.IsEnriquesFamily`) if it is flat, proper and locally of finite
presentation, and for every algebraically closed field `Ω` and every point `s : Spec Ω ⟶ S` the
geometric fibre `Y ×_S Spec Ω` is an Enriques surface over `Ω`.

The total space here is a scheme. In the moduli problem `M_Enr` of Enriques surfaces the total
space of a family over a scheme is allowed to be an algebraic space, because fppf descent data for
families are effective in general only among algebraic spaces.

Being an Enriques surface descends along field extensions
(`TauCeti.AlgebraicGeometry.isEnriques_of_isPullback`), so the fibre of a family at a point with
values in any field, algebraically closed or not, is an Enriques surface
(`IsEnriquesFamily.isEnriques_of_isPullback`). Consequently:

* a family is smooth of relative dimension two with geometrically integral fibres;
* families are stable under base change along every morphism `S' ⟶ S`, and they descend along
  surjective flat quasi-compact morphisms: if the base change of `f` along such a morphism is a
  family of Enriques surfaces, then so is `f`.

The families of Enriques surfaces are the objects of a category `EnriquesFamily`, whose arrows
`(Y' ⟶ S') ⟶ (Y ⟶ S)` are the cartesian squares; it is the category
`CategoryTheory.MorphismProperty.CartesianArrow` for the property `IsEnriquesFamily`, bundled as
`enriquesFamilies`. Since families
are stable under base change, the functor that remembers the base makes it a category fibred in
groupoids over schemes (`MorphismProperty.CartesianArrow.isFiberedInGroupoids_forget`), whose fibre
over `S` is the groupoid of families of Enriques surfaces over `S` and their isomorphisms over `S`
(`MorphismProperty.CartesianArrow.homOverIdEquivIsoOver`).

## Main declarations

* `TauCeti.AlgebraicGeometry.IsEnriquesFamily f`: `f` is a family of Enriques surfaces.
* `TauCeti.AlgebraicGeometry.isEnriquesFamily_iff_forall_field`: the fibres can be tested at the
  points with values in all fields.
* `TauCeti.AlgebraicGeometry.IsEnriquesFamily.smoothOfRelativeDimension`: a family is smooth of
  relative dimension two.
* `TauCeti.AlgebraicGeometry.IsEnriquesFamily.of_isPullback`: base change of families.
* `TauCeti.AlgebraicGeometry.IsEnriquesFamily.descendsAlong`: descent of families along
  surjective flat quasi-compact morphisms.
* `TauCeti.AlgebraicGeometry.isEnriquesFamily_iff_isEnriques`: over the spectrum of a field, the
  families are the Enriques surfaces.
* `TauCeti.AlgebraicGeometry.isEnriquesFamily_pullback_snd_iff`: the constant family `X ×_k T ⟶ T`
  over a nonempty `T` is a family exactly when `X` is an Enriques surface.
* `TauCeti.AlgebraicGeometry.EnriquesFamily`: the category of families and cartesian squares,
  fibred in groupoids over schemes.
* `TauCeti.AlgebraicGeometry.IsEnriques.constantFamily`: the constant family with fibre a given
  Enriques surface, as an object of `EnriquesFamily`.

## References

* S. Schröer, *There is no Enriques surface over the integers*, Ann. of Math. 197 (2023), §5,
  p. 14; [arXiv:2004.07025v3](https://arxiv.org/abs/2004.07025v3).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

/-- A morphism of schemes `f : Y ⟶ S` is a **family of Enriques surfaces** if it is flat, proper
and locally of finite presentation, and its base change along every point `Spec Ω ⟶ S` with values
in an algebraically closed field is an Enriques surface over `Ω`.

The total space `Y` is a scheme; the moduli problem `M_Enr` of Enriques surfaces also allows
families whose total space is an algebraic space. -/
class IsEnriquesFamily {Y S : Scheme.{u}} (f : Y ⟶ S) : Prop where
  /-- A family of Enriques surfaces is flat. -/
  flat : Flat f
  /-- A family of Enriques surfaces is proper. -/
  isProper : IsProper f
  /-- A family of Enriques surfaces is locally of finite presentation. -/
  locallyOfFinitePresentation : LocallyOfFinitePresentation f
  /-- Every geometric fibre of a family of Enriques surfaces is an Enriques surface. -/
  isEnriques_pullback_of_isAlgClosed (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (s : Spec (.of Ω) ⟶ S) :
    letI : (pullback f s).Over (Spec (.of Ω)) := ⟨pullback.snd f s⟩
    IsEnriques Ω (pullback f s)

variable {Y Y' S S' : Scheme.{u}} {f : Y ⟶ S} {f' : Y' ⟶ S'} {g : Y' ⟶ Y} {h : S' ⟶ S}

namespace IsEnriquesFamily

attribute [instance] flat isProper locallyOfFinitePresentation

section Fiber

variable {K : Type u} [Field K] {Z : Scheme.{u}} [Z.Over (Spec (.of K))] {p : Z ⟶ Y}
  {s : Spec (.of K) ⟶ S}

/-- The geometric fibres of a family, given as cartesian squares, are Enriques surfaces. This is
the defining condition transported along the comparison isomorphism with the fibre product; it is
subsumed by `IsEnriquesFamily.isEnriques_of_isPullback`. -/
private theorem isEnriques_of_isPullback_of_isAlgClosed [IsEnriquesFamily f] [IsAlgClosed K]
    (H : IsPullback p (Z ↘ Spec (.of K)) f s) : IsEnriques K Z := by
  let : (pullback f s).Over (Spec (.of K)) := ⟨pullback.snd f s⟩
  have : H.isoPullback.hom.IsOver (Spec (.of K)) := ⟨H.isoPullback_hom_snd⟩
  exact (isEnriques_iff_of_isIso H.isoPullback.hom).2 (isEnriques_pullback_of_isAlgClosed K s)

/-- **The fibres of a family of Enriques surfaces are Enriques surfaces**: if `Z` is the base
change of a family `f : Y ⟶ S` along a point `Spec K ⟶ S` with values in a field, given as a
cartesian square, then `Z` is an Enriques surface over `K`. The field need not be algebraically
closed. -/
theorem isEnriques_of_isPullback [IsEnriquesFamily f]
    (H : IsPullback p (Z ↘ Spec (.of K)) f s) : IsEnriques K Z := by
  let i : Spec (.of (AlgebraicClosure K)) ⟶ Spec (.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  let : (pullback (Z ↘ Spec (.of K)) i).Over (Spec (.of (AlgebraicClosure K))) :=
    ⟨pullback.snd _ i⟩
  have Hi : IsPullback (pullback.fst (Z ↘ Spec (.of K)) i)
      (pullback (Z ↘ Spec (.of K)) i ↘ Spec (.of (AlgebraicClosure K))) (Z ↘ Spec (.of K)) i :=
    .of_hasPullback _ i
  exact TauCeti.AlgebraicGeometry.isEnriques_of_isPullback Hi
    (isEnriques_of_isPullback_of_isAlgClosed (Hi.flip.paste_vert H.flip).flip)

end Fiber

/-- The scheme-theoretic fibre of a family of Enriques surfaces over a point `s` of the base is an
Enriques surface over the residue field `κ(s)`. -/
theorem isEnriques_fiber [IsEnriquesFamily f] (s : S) :
    letI : (f.fiber s).Over (Spec (.of (S.residueField s))) := ⟨f.fiberToSpecResidueField s⟩
    IsEnriques (S.residueField s) (f.fiber s) := by
  let : (f.fiber s).Over (Spec (.of (S.residueField s))) := ⟨f.fiberToSpecResidueField s⟩
  exact isEnriques_of_isPullback (p := f.fiberι s) (.of_hasPullback f (S.fromSpecResidueField s))

section Geometry

variable (f) [IsEnriquesFamily f]

/-- **Families of Enriques surfaces are smooth.** -/
instance smooth : Smooth f := by
  refine Smooth.of_smooth_fiberToSpecResidueField f fun s ↦ ?_
  let : (f.fiber s).Over (Spec (.of (S.residueField s))) := ⟨f.fiberToSpecResidueField s⟩
  have := (isEnriques_fiber (f := f) s).smoothOfRelativeDimension
  exact SmoothOfRelativeDimension.smooth 2 (f.fiber s ↘ Spec (.of (S.residueField s)))

/-- The fibres of a family of Enriques surfaces are geometrically integral. -/
instance geometricallyIntegral : GeometricallyIntegral f := by
  refine (GeometricallyIntegral.iff_geometricallyIntegral_fiber f).2 fun s ↦ ?_
  let : (f.fiber s).Over (Spec (.of (S.residueField s))) := ⟨f.fiberToSpecResidueField s⟩
  exact (isEnriques_fiber (f := f) s).geometricallyIntegral

/-- **Families of Enriques surfaces are smooth of relative dimension two.** -/
instance smoothOfRelativeDimension : SmoothOfRelativeDimension 2 f := by
  refine (smoothOfRelativeDimension_iff_forall_topologicalKrullDim_fiber_eq f).2 fun s ↦ ?_
  let : (f.fiber s).Over (Spec (.of (S.residueField s))) := ⟨f.fiberToSpecResidueField s⟩
  have := (isEnriques_fiber (f := f) s).smoothOfRelativeDimension
  exact topologicalKrullDim_eq_of_smoothOfRelativeDimension
    (f.fiber s ↘ Spec (.of (S.residueField s)))

end Geometry

/-- **Base change of families of Enriques surfaces.** The base change `f' : Y' ⟶ S'` of a family
`f : Y ⟶ S` along any morphism `h : S' ⟶ S`, given as a cartesian square, is a family. -/
theorem of_isPullback [IsEnriquesFamily f] (H : IsPullback g f' f h) : IsEnriquesFamily f' where
  flat := MorphismProperty.of_isPullback H inferInstance
  isProper := MorphismProperty.of_isPullback H inferInstance
  locallyOfFinitePresentation := MorphismProperty.of_isPullback H inferInstance
  isEnriques_pullback_of_isAlgClosed Ω _ _ s := by
    let : (pullback f' s).Over (Spec (.of Ω)) := ⟨pullback.snd f' s⟩
    have Hs : IsPullback (pullback.fst f' s) (pullback f' s ↘ Spec (.of Ω)) f' s :=
      .of_hasPullback f' s
    exact isEnriques_of_isPullback (Hs.flip.paste_vert H.flip).flip

instance pullback_snd [IsEnriquesFamily f] (h : S' ⟶ S) :
    IsEnriquesFamily (pullback.snd f h) :=
  .of_isPullback (.of_hasPullback f h)

instance pullback_fst [IsEnriquesFamily f] (h : S' ⟶ S) :
    IsEnriquesFamily (pullback.fst h f) :=
  .of_isPullback (IsPullback.of_hasPullback h f).flip

/-- Families of Enriques surfaces are stable under base change. -/
instance isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange @IsEnriquesFamily.{u} where
  of_isPullback H _ := .of_isPullback H

/-- **Descent of families of Enriques surfaces.** If the base change `f' : Y' ⟶ S'` of a morphism
`f : Y ⟶ S` along a surjective flat quasi-compact morphism `h : S' ⟶ S` is a family of Enriques
surfaces, then so is `f`. -/
theorem of_isPullback_of_surjective [Surjective h] [Flat h] [QuasiCompact h] [IsEnriquesFamily f']
    (H : IsPullback g f' f h) : IsEnriquesFamily f where
  flat := MorphismProperty.of_isPullback_of_surjective_of_flat_of_quasiCompact H.flip inferInstance
  isProper :=
    MorphismProperty.of_isPullback_of_surjective_of_flat_of_quasiCompact H.flip inferInstance
  locallyOfFinitePresentation :=
    MorphismProperty.of_isPullback_of_surjective_of_flat_of_quasiCompact H.flip inferInstance
  isEnriques_pullback_of_isAlgClosed Ω _ _ s := by
    -- The point `s` lifts to `S'` after an extension `K` of `Ω`.
    obtain ⟨K, _, _, _, r, hr⟩ := h.exists_comp_eq_specMap_comp_of_surjective s
    let : (pullback f s).Over (Spec (.of Ω)) := ⟨pullback.snd f s⟩
    let i := Spec.map (CommRingCat.ofHom (algebraMap Ω K))
    let : (pullback (pullback f s ↘ Spec (.of Ω)) i).Over (Spec (.of K)) := ⟨pullback.snd _ i⟩
    have Hi : IsPullback (pullback.fst (pullback f s ↘ Spec (.of Ω)) i)
        (pullback (pullback f s ↘ Spec (.of Ω)) i ↘ Spec (.of K)) _ i := .of_hasPullback _ i
    refine TauCeti.AlgebraicGeometry.isEnriques_of_isPullback Hi ?_
    -- The fibre over `K` is a base change of `f` along `Spec K ⟶ S' ⟶ S`, hence one of `f'`.
    have Hs : IsPullback (pullback.fst f s) (pullback f s ↘ Spec (.of Ω)) f s :=
      .of_hasPullback f s
    have HK := (Hi.flip.paste_vert Hs.flip).flip
    rw [← hr] at HK
    exact isEnriques_of_isPullback (IsPullback.of_right' HK H)

/-- Being a family of Enriques surfaces descends along surjective flat quasi-compact morphisms: if a
base change of `f` along such a morphism is a family of Enriques surfaces, then so is `f`. -/
instance descendsAlong :
    MorphismProperty.DescendsAlong @IsEnriquesFamily.{u} (@Surjective ⊓ @Flat ⊓ @QuasiCompact) where
  of_isPullback H h hf := by
    have := h.1.1
    have := h.1.2
    have := h.2
    exact .of_isPullback_of_surjective H.flip

end IsEnriquesFamily

/-- **The fibres of a family can be tested at the points with values in all fields**: a flat,
proper morphism locally of finite presentation is a family of Enriques surfaces exactly when its
base change along every point `Spec K ⟶ S` with values in a field is an Enriques surface. -/
theorem isEnriquesFamily_iff_forall_field [Flat f] [IsProper f] [LocallyOfFinitePresentation f] :
    IsEnriquesFamily f ↔ ∀ (K : Type u) [Field K] (s : Spec (.of K) ⟶ S),
      letI : (pullback f s).Over (Spec (.of K)) := ⟨pullback.snd f s⟩
      IsEnriques K (pullback f s) := by
  refine ⟨fun _ K _ s ↦ ?_, fun h ↦ ⟨‹_›, ‹_›, ‹_›, fun Ω _ _ s ↦ h Ω s⟩⟩
  let : (pullback f s).Over (Spec (.of K)) := ⟨pullback.snd f s⟩
  exact IsEnriquesFamily.isEnriques_of_isPullback (.of_hasPullback f s)

/-- **Constant families.** Let `X` be a scheme over a field `k` and `T` a nonempty scheme with a
morphism `t : T ⟶ Spec k`. If the constant family `X ×_k T ⟶ T` is a family of Enriques surfaces,
then `X` is an Enriques surface over `k`. -/
theorem isEnriques_of_isEnriquesFamily_pullback_snd {k : Type u} [Field k] {X T : Scheme.{u}}
    [X.Over (Spec (.of k))] [Nonempty T] (t : T ⟶ Spec (.of k))
    [IsEnriquesFamily (pullback.snd (X ↘ Spec (.of k)) t)] : IsEnriques k X := by
  have : Surjective t := ⟨Function.surjective_to_subsingleton t⟩
  -- The base `T` has a point with values in an extension `κ` of `k`.
  obtain ⟨κ, _, _, _, r, hr⟩ := t.exists_comp_eq_specMap_comp_of_surjective (𝟙 (Spec (.of k)))
  -- The fibre of the constant family at a `κ`-point of `T` is the base change of `X` to `κ`.
  let : (pullback (pullback.snd (X ↘ Spec (.of k)) t) r).Over (Spec (.of κ)) :=
    ⟨pullback.snd _ r⟩
  have H : IsPullback (pullback.fst _ r) (pullback (pullback.snd (X ↘ Spec (.of k)) t) r ↘ _)
      (pullback.snd (X ↘ Spec (.of k)) t) r := .of_hasPullback _ r
  have H' := (H.flip.paste_vert (IsPullback.of_hasPullback (X ↘ Spec (.of k)) t).flip).flip
  rw [hr, Category.comp_id] at H'
  exact isEnriques_of_isPullback H' (IsEnriquesFamily.isEnriques_of_isPullback H)

/-- **An Enriques surface is a family over its base field.** The structure morphism of an Enriques
surface over `k` is a family of Enriques surfaces over `Spec k`: each of its geometric fibres is a
base change of the surface along a field extension of `k`. -/
theorem IsEnriques.isEnriquesFamily {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (h : IsEnriques k X) : IsEnriquesFamily (X ↘ Spec (.of k)) where
  flat :=
    have := h.smoothOfRelativeDimension
    have := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of k))
    inferInstance
  isProper := h.isProper
  locallyOfFinitePresentation :=
    have := h.smoothOfRelativeDimension
    have := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of k))
    inferInstance
  isEnriques_pullback_of_isAlgClosed Ω _ _ s := by
    -- The geometric point `s` is a field extension `Ω / k`.
    obtain ⟨φ, rfl⟩ := Spec.map_surjective s
    let : Algebra k Ω := φ.hom.toAlgebra
    exact h.of_isPullback (.of_hasPullback _ _)

/-- **Families over a field.** The structure morphism of a scheme over a field `k` is a family of
Enriques surfaces exactly when the scheme is an Enriques surface over `k`. -/
theorem isEnriquesFamily_iff_isEnriques {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] : IsEnriquesFamily (X ↘ Spec (.of k)) ↔ IsEnriques k X :=
  ⟨fun _ ↦ IsEnriquesFamily.isEnriques_of_isPullback (.id_horiz _), fun h ↦ h.isEnriquesFamily⟩

/-- **Constant families.** If `X` is an Enriques surface over `k`, then the constant family
`X ×_k T ⟶ T` over a scheme `T` over `k`, reduced or not, is a family of Enriques surfaces. -/
theorem IsEnriques.isEnriquesFamily_pullback_snd {k : Type u} [Field k] {X T : Scheme.{u}}
    [X.Over (Spec (.of k))] (h : IsEnriques k X) (t : T ⟶ Spec (.of k)) :
    IsEnriquesFamily (pullback.snd (X ↘ Spec (.of k)) t) :=
  have := h.isEnriquesFamily
  inferInstance

/-- **Constant families.** Over a nonempty scheme `T` over a field `k`, the constant family
`X ×_k T ⟶ T` is a family of Enriques surfaces exactly when `X` is an Enriques surface over
`k`. -/
theorem isEnriquesFamily_pullback_snd_iff {k : Type u} [Field k] {X T : Scheme.{u}}
    [X.Over (Spec (.of k))] [Nonempty T] (t : T ⟶ Spec (.of k)) :
    IsEnriquesFamily (pullback.snd (X ↘ Spec (.of k)) t) ↔ IsEnriques k X :=
  ⟨fun _ ↦ isEnriques_of_isEnriquesFamily_pullback_snd t, fun h ↦ h.isEnriquesFamily_pullback_snd t⟩

/-! ### The category of families -/

/-- The property of morphisms of schemes of being a family of Enriques surfaces. This is
`IsEnriquesFamily` as a term of `MorphismProperty Scheme`, the form in which the constructions for
properties of morphisms, such as `MorphismProperty.CartesianArrow`, take it. -/
abbrev enriquesFamilies : MorphismProperty Scheme.{u} := @IsEnriquesFamily

/-- The category of **families of Enriques surfaces** over a varying base: its objects are the
families of Enriques surfaces `hom : total ⟶ base`, and its arrows are the cartesian squares. The
functor `MorphismProperty.CartesianArrow.forget` to schemes that remembers the base makes it a
category fibred in groupoids, the part of the moduli problem `M_Enr` of Enriques surfaces formed by
the families whose total space is a scheme. -/
abbrev EnriquesFamily := enriquesFamilies.{u}.CartesianArrow

/-- The structure morphism of an object of `EnriquesFamily` is a family of Enriques surfaces. -/
instance EnriquesFamily.isEnriquesFamily (X : EnriquesFamily.{u}) : IsEnriquesFamily X.hom :=
  X.prop

namespace IsEnriques

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] (h : IsEnriques k X)

/-- An Enriques surface `X` over a field `k`, as a family of Enriques surfaces over `Spec k`. -/
@[expose, simps]
noncomputable def toEnriquesFamily : EnriquesFamily.{u} where
  base := Spec (.of k)
  total := X
  hom := X ↘ Spec (.of k)
  prop := h.isEnriquesFamily

/-- The **constant family** `X ×_k T ⟶ T` with fibre an Enriques surface `X` over `k`, over a scheme
`T` with a morphism `t : T ⟶ Spec k`: the base change of `X` along `t`. Its morphism to `X`, lying
over `t`, is `MorphismProperty.CartesianArrow.baseChangeHom`. -/
noncomputable abbrev constantFamily {T : Scheme.{u}} (t : T ⟶ Spec (.of k)) : EnriquesFamily.{u} :=
  h.toEnriquesFamily.baseChange t

/-- The morphism from the constant family over `T'` to the constant family over `T` attached to a
morphism `q : T' ⟶ T` of schemes over `k`: it lies over `q` and is compatible with the projections
to `X` (`constantFamilyMap_comp_baseChangeHom`). -/
noncomputable def constantFamilyMap {T T' : Scheme.{u}} (t : T ⟶ Spec (.of k))
    (t' : T' ⟶ Spec (.of k)) (q : T' ⟶ T) (hq : q ≫ t = t') :
    h.constantFamily t' ⟶ h.constantFamily t :=
  MorphismProperty.CartesianArrow.lift (h.toEnriquesFamily.baseChangeHom t)
    (h.toEnriquesFamily.baseChangeHom t') q
    ((congrArg (q ≫ ·) (h.toEnriquesFamily.baseChangeHom_base t)).trans
      (hq.trans (h.toEnriquesFamily.baseChangeHom_base t').symm))

section

variable {T T' : Scheme.{u}} (t : T ⟶ Spec (.of k)) (t' : T' ⟶ Spec (.of k)) (q : T' ⟶ T)
  (hq : q ≫ t = t')

@[simp]
theorem constantFamilyMap_base : (h.constantFamilyMap t t' q hq).base = q :=
  MorphismProperty.CartesianArrow.lift_base _ _ _ _

@[reassoc (attr := simp)]
theorem constantFamilyMap_comp_baseChangeHom :
    h.constantFamilyMap t t' q hq ≫ h.toEnriquesFamily.baseChangeHom t =
      h.toEnriquesFamily.baseChangeHom t' :=
  MorphismProperty.CartesianArrow.lift_comp _ _ _ _

end

end IsEnriques

end TauCeti.AlgebraicGeometry
