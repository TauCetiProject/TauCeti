/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EnriquesSurface.Basic
public import TauCeti.CategoryTheory.FiberedCategory.Fibered.InGroupoids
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
`(Y' ⟶ S') ⟶ (Y ⟶ S)` are the cartesian squares. The functor `EnriquesFamily.forget` to schemes
that remembers the base makes it a category fibred in groupoids. An arrow over the identity of `S`
is the same as an isomorphism of schemes over `S` (`EnriquesFamily.homOverIdEquivIsoOver`), so the
fibre over `S` is the groupoid of families of Enriques surfaces over `S` and their isomorphisms.

## Main declarations

* `TauCeti.AlgebraicGeometry.IsEnriquesFamily f`: `f` is a family of Enriques surfaces.
* `TauCeti.AlgebraicGeometry.isEnriquesFamily_iff_forall_field`: the fibres can be tested at the
  points with values in all fields.
* `TauCeti.AlgebraicGeometry.IsEnriquesFamily.smoothOfRelativeDimension`: a family is smooth of
  relative dimension two.
* `TauCeti.AlgebraicGeometry.IsEnriquesFamily.of_isPullback`: base change of families.
* `TauCeti.AlgebraicGeometry.IsEnriquesFamily.descendsAlong`: descent of families along
  surjective flat quasi-compact morphisms.
* `TauCeti.AlgebraicGeometry.EnriquesFamily`: the category of families and cartesian squares.
* `TauCeti.AlgebraicGeometry.EnriquesFamily.isFiberedInGroupoids_forget`: it is fibred in
  groupoids over schemes.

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

/-- Families of Enriques surfaces satisfy fpqc descent. -/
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

/-! ### The category of families -/

/-- A **family of Enriques surfaces** over a varying base: a scheme `base`, a scheme `total` and a
morphism `hom : total ⟶ base` that is a family of Enriques surfaces. These are the objects of the
category fibred in groupoids `EnriquesFamily.forget`, the part of the moduli problem `M_Enr` of
Enriques surfaces formed by the families whose total space is a scheme. -/
structure EnriquesFamily where
  /-- The base of the family. -/
  base : Scheme.{u}
  /-- The total space of the family. -/
  total : Scheme.{u}
  /-- The structure morphism of the family. -/
  hom : total ⟶ base
  /-- The structure morphism is a family of Enriques surfaces. -/
  [isEnriquesFamily : IsEnriquesFamily hom]

namespace EnriquesFamily

attribute [instance] isEnriquesFamily

/-- An **arrow of families of Enriques surfaces** from `Y' ⟶ S'` to `Y ⟶ S`: a morphism of bases
`S' ⟶ S` and a morphism of total spaces `Y' ⟶ Y` forming a cartesian square. It exhibits the source
as the base change of the target along the morphism of bases. -/
@[ext]
structure Hom (X Y : EnriquesFamily.{u}) where
  /-- The morphism of bases. -/
  base : X.base ⟶ Y.base
  /-- The morphism of total spaces. -/
  total : X.total ⟶ Y.total
  /-- The square formed by the two morphisms and the structure morphisms is cartesian. -/
  isPullback : IsPullback total X.hom Y.hom base

/-- The category of families of Enriques surfaces, whose arrows are the cartesian squares. -/
instance category : Category.{u} EnriquesFamily.{u} where
  Hom := Hom
  id X := ⟨𝟙 X.base, 𝟙 X.total, .of_horiz_isIso ⟨by simp⟩⟩
  comp f g := ⟨f.base ≫ g.base, f.total ≫ g.total, f.isPullback.paste_horiz g.isPullback⟩
  id_comp f := Hom.ext (Category.id_comp f.base) (Category.id_comp f.total)
  comp_id f := Hom.ext (Category.comp_id f.base) (Category.comp_id f.total)
  assoc f g h := Hom.ext (Category.assoc f.base g.base h.base)
    (Category.assoc f.total g.total h.total)

variable {X Y Z : EnriquesFamily.{u}}

@[ext]
theorem hom_ext {φ ψ : X ⟶ Y} (hb : φ.base = ψ.base) (ht : φ.total = ψ.total) : φ = ψ :=
  Hom.ext hb ht

@[simp]
theorem id_base (X : EnriquesFamily.{u}) : Hom.base (𝟙 X) = 𝟙 X.base :=
  (rfl)

@[simp]
theorem id_total (X : EnriquesFamily.{u}) : Hom.total (𝟙 X) = 𝟙 X.total :=
  (rfl)

@[simp]
theorem comp_base (φ : X ⟶ Y) (ψ : Y ⟶ Z) : (φ ≫ ψ).base = φ.base ≫ ψ.base :=
  (rfl)

@[simp]
theorem comp_total (φ : X ⟶ Y) (ψ : Y ⟶ Z) : (φ ≫ ψ).total = φ.total ≫ ψ.total :=
  (rfl)

/-- The morphism of total spaces of an arrow lies over its morphism of bases. -/
@[reassoc (attr := simp)]
theorem total_hom (φ : X ⟶ Y) : φ.total ≫ Y.hom = X.hom ≫ φ.base :=
  φ.isPullback.w

/-- **The cartesian factorisation.** Given arrows `ψ : Y ⟶ Z` and `φ : X ⟶ Z` and a morphism of
bases `h` with `h ≫ ψ.base = φ.base`, this is the unique arrow `X ⟶ Y` over `h` whose composite
with `ψ` is `φ`. -/
noncomputable def lift (ψ : Y ⟶ Z) (φ : X ⟶ Z) (h : X.base ⟶ Y.base)
    (hh : h ≫ ψ.base = φ.base) : X ⟶ Y where
  base := h
  total := ψ.isPullback.lift φ.total (X.hom ≫ h) (by simp [hh])
  isPullback := .of_right (by simpa [hh] using φ.isPullback) (by simp) ψ.isPullback

section Lift

variable (ψ : Y ⟶ Z) (φ : X ⟶ Z) (h : X.base ⟶ Y.base) (hh : h ≫ ψ.base = φ.base)

@[simp]
theorem lift_base : (lift ψ φ h hh).base = h :=
  (rfl)

@[reassoc (attr := simp)]
theorem lift_comp : lift ψ φ h hh ≫ ψ = φ :=
  hom_ext hh (ψ.isPullback.lift_fst _ _ _)

/-- Uniqueness of the cartesian factorisation: two arrows with the same morphism of bases and the
same composite with an arrow `ψ` are equal. -/
theorem hom_ext_of_comp {χ χ' : X ⟶ Y} (hψ : χ ≫ ψ = χ' ≫ ψ) (hb : χ.base = χ'.base) : χ = χ' :=
  hom_ext hb (ψ.isPullback.hom_ext congr(Hom.total $hψ) (by simp [hb]))

end Lift

/-- The **forgetful functor** to schemes sends a family of Enriques surfaces to its base. -/
@[expose, simps]
def forget : EnriquesFamily.{u} ⥤ Scheme.{u} where
  obj X := X.base
  map φ := φ.base

/-- An arrow of families lies over a morphism of schemes exactly when that morphism is its morphism
of bases. -/
@[simp]
theorem isHomLift_forget_iff {φ : X ⟶ Y} {h : forget.obj X ⟶ forget.obj Y} :
    forget.IsHomLift h φ ↔ φ.base = h := by
  refine ⟨fun _ ↦ (IsHomLift.eq_of_isHomLift forget h φ).symm, fun hφ ↦ ?_⟩
  obtain rfl : forget.map φ = h := (forget_map φ).trans hφ
  infer_instance

/-- **Every arrow of families is strongly cartesian**: it exhibits its source as a base change of
its target. -/
instance isStronglyCartesian {R S : Scheme.{u}} (h : R ⟶ S) (φ : X ⟶ Y) [forget.IsHomLift h φ] :
    forget.IsStronglyCartesian h φ := by
  subst_hom_lift forget h φ
  refine { universal_property' := fun {W} k χ _ ↦ ?_ }
  have hb : k ≫ φ.base = χ.base := IsHomLift.eq_of_isHomLift forget (k ≫ forget.map φ) χ
  refine ⟨lift φ χ k hb, ⟨isHomLift_forget_iff.2 (lift_base _ _ _ _), lift_comp _ _ _ _⟩, ?_⟩
  rintro ω ⟨hω, hωφ⟩
  exact hom_ext_of_comp φ (hωφ.trans (lift_comp _ _ _ _).symm) (isHomLift_forget_iff.1 hω)

/-- The **base change** of a family of Enriques surfaces `X` along a morphism `h : T ⟶ X.base`. -/
@[expose, simps]
noncomputable def baseChange (X : EnriquesFamily.{u}) {T : Scheme.{u}} (h : T ⟶ X.base) :
    EnriquesFamily.{u} where
  base := T
  total := pullback X.hom h
  hom := pullback.snd X.hom h

/-- The arrow from the base change of `X` along `h` to `X`, lying over `h`. -/
noncomputable def baseChangeHom (X : EnriquesFamily.{u}) {T : Scheme.{u}} (h : T ⟶ X.base) :
    X.baseChange h ⟶ X where
  base := h
  total := pullback.fst X.hom h
  isPullback := .of_hasPullback X.hom h

section BaseChangeHom

variable (X : EnriquesFamily.{u}) {T : Scheme.{u}} (h : T ⟶ X.base)

@[simp]
theorem baseChangeHom_base : (X.baseChangeHom h).base = h :=
  (rfl)

@[simp]
theorem baseChangeHom_total : (X.baseChangeHom h).total = pullback.fst X.hom h :=
  (rfl)

end BaseChangeHom

/-- The arrow from the base change of `X` along `h` lies over `h`. -/
instance isHomLift_baseChangeHom (X : EnriquesFamily.{u}) {T : Scheme.{u}} (h : T ⟶ forget.obj X) :
    forget.IsHomLift h (X.baseChangeHom h) :=
  isHomLift_forget_iff.2 (X.baseChangeHom_base h)

/-- **Families of Enriques surfaces form a category fibred in groupoids over schemes**: every
morphism `T ⟶ S` has a lift with target a given family over `S`, namely its base change, and every
arrow is cartesian. -/
instance isFiberedInGroupoids_forget : forget.{u}.IsFiberedInGroupoids where
  exists_isCartesian' {X _} h := ⟨X.baseChange h, X.baseChangeHom h, inferInstance⟩
  isStronglyCartesian _ _ := inferInstance

/-- An arrow of families of Enriques surfaces is an isomorphism exactly when its morphism of bases
is. In particular an arrow over the identity of its base is an isomorphism. -/
theorem isIso_iff_isIso_base (φ : X ⟶ Y) : IsIso φ ↔ IsIso φ.base :=
  -- `forget.map φ` is `φ.base` by `forget_map`
  (isIso_iff_of_reflects_iso φ forget).symm

section Over

variable {S Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ S) (f₂ : Y₂ ⟶ S) [IsEnriquesFamily f₁]
  [IsEnriquesFamily f₂]

/-- **Arrows over the identity are isomorphisms over the base.** For two families of Enriques
surfaces over the same scheme `S`, the arrows between them lying over the identity of `S` are the
isomorphisms of their total spaces over `S`. Hence the fibre of `EnriquesFamily.forget` over `S` is
the groupoid of families of Enriques surfaces over `S` and isomorphisms over `S`. -/
@[expose, simps apply symm_apply_coe_base symm_apply_coe_total]
noncomputable def homOverIdEquivIsoOver :
    {φ : EnriquesFamily.mk S Y₁ f₁ ⟶ EnriquesFamily.mk S Y₂ f₂ // φ.base = 𝟙 S} ≃
      (Over.mk f₁ ≅ Over.mk f₂) where
  toFun φ :=
    have : IsIso φ.val.base := by
      rw [φ.property]
      infer_instance
    have : IsIso φ.val.total := φ.val.isPullback.isIso_fst_of_isIso
    Over.isoMk (asIso φ.val.total) (by simpa [φ.property] using total_hom φ.val)
  invFun e := ⟨⟨𝟙 S, e.hom.left, .of_horiz_isIso ⟨by simpa using Over.w e.hom⟩⟩, rfl⟩
  left_inv φ := Subtype.ext (hom_ext φ.property.symm rfl)
  right_inv e := by ext; rfl

end Over

end EnriquesFamily

end TauCeti.AlgebraicGeometry
