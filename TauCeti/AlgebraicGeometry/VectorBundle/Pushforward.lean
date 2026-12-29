/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import TauCeti.AlgebraicGeometry.Modules.Algebra.RegularFunctions
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.EquationalCriterion
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Pushforward.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.AlgebraicGeometry.Morphisms.Integral.TargetLocal
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk

/-!
# Pushforward of finite locally free sheaves along finite locally free morphisms

A morphism of schemes `f : X ⟶ Y` is *finite locally free* (Stacks, Lemma 29.48.2 (02KB)) if it is
finite, flat, and locally of finite presentation. This file shows that direct image `f_*` along such
a morphism preserves finite locally free sheaves, and proves the characterization of Stacks 02KB:
`f` is finite, flat, and locally of finite presentation if and only if `f` is affine and `f_* 𝒪_X`
is a finite locally free `𝒪_Y`-module.

Both directions reduce by flat base change (`Scheme.Modules.isIso_pushforwardBaseChange_app`) along
an affine open cover of `Y` (`Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback`), and then
along `X.isoSpec.inv` for the affine source `X`, to a morphism `Spec φ : Spec S ⟶ Spec R` of
spectra of commutative rings:

* When `Spec φ` is finite, flat, and locally of finite presentation, `S` is a finite, flat, and
  finitely presented `R`-algebra, hence finitely presented and projective as an `R`-module
  (`Module.Flat.projective_of_finitePresentation`). A finite locally free sheaf on `Spec S` is `M~`
  for a finitely generated projective `S`-module `M`
  (`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ`), whose
  restriction of scalars to `R` remains finitely generated and projective
  (`RingHom.finite_restrictScalars_iff_of_finite`,
  `RingHom.projective_restrictScalars_of_projective`);
  its associated sheaf on `Spec R` is finite locally free and agrees with `(Spec φ)_* (M~)`
  (`TauCeti.AlgebraicGeometry.tildeRestrictScalarsIsoPushforward`).
* Conversely, when `(Spec φ)_* 𝒪_{Spec S} ≅ (S|_R)~` is finite locally free on `Spec R`, `S` is a
  finitely generated projective `R`-module
  (`TauCeti.AlgebraicGeometry.isFiniteLocallyFree_tilde_iff`), hence flat and finitely presented as
  an `R`-module, and therefore finitely presented as an `R`-algebra
  (`Algebra.FinitePresentation.of_finitePresentation`).

Packaging stability under `f_*` on the full subcategory `FiniteLocallyFreeSheaf` gives the direct
image functor `FiniteLocallyFreeSheaf.pushforward f`, its adjunction
`FiniteLocallyFreeSheaf.pullbackPushforwardAdjunction f` with `FiniteLocallyFreeSheaf.pullback f`,
and its additivity and identity and composition comparisons. The direct image `f_* 𝒪_X` is a monoid
object of `FiniteLocallyFreeSheaf Y`, with the unit and multiplication of the algebra of regular
functions `Scheme.Hom.pushforwardStructureAlgebra f`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.isLocallyFree_pushforward` and
  `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_pushforward`: direct image along a finite,
  flat, locally finitely presented morphism preserves finite local freeness (combining local
  freeness with `isFinitePresentation_pushforward_of_isFinite_of_locallyOfFinitePresentation`);
* `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_pushforward_unit`: for such `f : X ⟶ Y`,
  `f_* 𝒪_X` is finite locally free;
* `AlgebraicGeometry.Scheme.Hom.isFinite_and_flat_and_locallyOfFinitePresentation_iff`:
  `f` is finite, flat, and locally of finite presentation if and only if `f` is affine and
  `f_* 𝒪_X` is finite locally free (Stacks 02KB);
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pushforward`: the direct image functor
  `FiniteLocallyFreeSheaf X ⥤ FiniteLocallyFreeSheaf Y`, with `pushforwardCompιIso`,
  `pullbackPushforwardAdjunction`, `pushforwardId`, and `pushforwardComp`;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackPushforwardIso`: the base change
  isomorphism for the direct image along a finite locally free morphism;
* `AlgebraicGeometry.Scheme.Hom.monObjPushforwardUnit`: the monoid structure on `f_* 𝒪_X`,
  with underlying unit and multiplication `one_pushforward_unit_hom` and
  `mul_pushforward_unit_hom`;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_pushforward_apply`: if `E` has rank `n` at
  all points over `y`, the rank of `f_* E` at `y` is `n` times Mathlib's rank
  `Scheme.Hom.finrank f y` of `f`. Over an affine open `U ∋ y` this is the tower formula for the
  sections of `E` over `f⁻¹ U` (`PrimeSpectrum.rankAtStalk_eq_mul_of_forall_comap_eq`);
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_pushforward_unit_apply`: the rank of
  `f_* 𝒪_X` at `y` is `Scheme.Hom.finrank f y`;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pushforwardUnitIsoFreeOfIsPullback`: if
  `p_* 𝒪_{S'} ≅ 𝒪_S^I` for a finite locally free `p : S' ⟶ S`, then `f_* 𝒪_X ≅ 𝒪_Y^I` for every
  base change `f : X ⟶ Y` of `p`;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pushforwardUnitSpecIsoFree`: for a finite
  free `R`-algebra `A` with a basis indexed by `I`, the direct image of `𝒪_{Spec A}` along
  `Spec A ⟶ Spec R` is free on `I`;
* `FiniteLocallyFreeSheaf.nonempty_pushforward_unit_iso_free_of_isPullback`:
  for the base change `f` of a finite locally free morphism to the spectrum of a local ring,
  `f_* 𝒪_X` is free.

## References

* [The Stacks Project, Lemma 29.48.2](https://stacks.math.columbia.edu/tag/02KB)
-/

public section

open CategoryTheory Limits MonoidalCategory

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry

section SpecMap

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

private lemma isFiniteLocallyFree_pushforward_specMap [IsFinite (Spec.map φ)] [Flat (Spec.map φ)]
    [LocallyOfFinitePresentation (Spec.map φ)] {M : (Spec S).Modules}
    (hM : isFiniteLocallyFree (Spec S) M) :
    isFiniteLocallyFree (Spec R) ((pushforward (Spec.map φ)).obj M) := by
  let : Algebra R S := φ.hom.toAlgebra
  have hfinRS : _root_.Module.Finite R S := (IsFinite.SpecMap_iff φ).mp ‹_›
  have : _root_.Module.Flat R S := Flat.SpecMap_iff.mp ‹_›
  have : Algebra.FinitePresentation R S := (LocallyOfFinitePresentation.SpecMap_iff φ).mp ‹_›
  have : _root_.Module.FinitePresentation R S :=
    _root_.Module.FinitePresentation.of_finite_of_finitePresentation R S
  have hprojRS : _root_.Module.Projective R S := _root_.Module.Flat.projective_of_finitePresentation
  have ⟨_, _⟩ := hM
  have : M.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation M
  let N : ModuleCat.{u} S := moduleSpecΓFunctor.obj M
  obtain ⟨hfinN, hprojN⟩ := FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ ⟨M, hM⟩
  have : _root_.Module.Finite R ((ModuleCat.restrictScalars φ.hom).obj N) :=
    (φ.hom.finite_restrictScalars_iff_of_finite hfinRS N).mpr hfinN
  have : _root_.Module.Projective R ((ModuleCat.restrictScalars φ.hom).obj N) :=
    φ.hom.projective_restrictScalars_of_projective hprojRS N
  have hcounit : IsIso (fromTildeΓ M) := isIso_fromTildeΓ_of_isQuasicoherent M
  let e : tilde ((ModuleCat.restrictScalars φ.hom).obj N) ≅ (pushforward (Spec.map φ)).obj M :=
    tildeRestrictScalarsIsoPushforward φ N ≪≫
      (pushforward (Spec.map φ)).mapIso (@asIso _ _ _ _ (fromTildeΓ M) hcounit)
  exact (isFiniteLocallyFree (Spec R)).prop_of_iso e (isFiniteLocallyFree_tilde _)

private lemma isFinite_and_flat_and_locallyOfFinitePresentation_specMap
    (h : isFiniteLocallyFree (Spec R) ((pushforward (Spec.map φ)).obj (𝟙_ (Spec S).Modules))) :
    IsFinite (Spec.map φ) ∧ Flat (Spec.map φ) ∧ LocallyOfFinitePresentation (Spec.map φ) := by
  let : Algebra R S := φ.hom.toAlgebra
  let e : tilde (ModuleCat.of R S) ≅
      (pushforward (Spec.map φ)).obj (𝟙_ (Spec S).Modules) :=
    (tilde.functor R).mapIso (ModuleCat.restrictScalarsAlgebraMapIso (R := R) (S := S) S).symm ≪≫
      tildeRestrictScalarsIsoPushforward φ (ModuleCat.of S S) ≪≫
      (pushforward (Spec.map φ)).mapIso (tildeSelf (R := S))
  obtain ⟨hfin, hproj⟩ : _root_.Module.Finite R S ∧ _root_.Module.Projective R S :=
    (isFiniteLocallyFree_tilde_iff (ModuleCat.of R S)).mp
      ((isFiniteLocallyFree (Spec R)).prop_of_iso e.symm h)
  have hflat : _root_.Module.Flat R S := inferInstance
  have : _root_.Module.FinitePresentation R S := _root_.Module.finitePresentation_of_projective R S
  have hfp : Algebra.FinitePresentation R S := Algebra.FinitePresentation.of_finitePresentation R S
  exact ⟨(IsFinite.SpecMap_iff φ).mpr hfin, Flat.SpecMap_iff.mpr hflat,
    (LocallyOfFinitePresentation.SpecMap_iff φ).mpr hfp⟩

end SpecMap

section AffineTarget

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Between affine schemes, any morphism `f : X ⟶ Y` factors through `X.isoSpec` and `Y.isoSpec` as
`Spec.map φ`, identifying `(Y.isoSpec.inv)^* (f_* M)` with
`(Spec.map φ)_* ((X.isoSpec.inv)^* M)` for quasi-coherent `M` by flat base change along
`Y.isoSpec.inv`. -/
private def pushforwardIsoSpecMap [IsAffine X] [IsAffine Y] (M : X.Modules)
    [M.IsQuasicoherent] :
    (pullback Y.isoSpec.inv).obj ((pushforward f).obj M) ≅
      (pushforward (Spec.map (Spec.preimage (X.isoSpec.inv ≫ f ≫ Y.isoSpec.hom)))).obj
        ((pullback X.isoSpec.inv).obj M) := by
  let φ := Spec.preimage (X.isoSpec.inv ≫ f ≫ Y.isoSpec.hom)
  have hφ : Spec.map φ = X.isoSpec.inv ≫ f ≫ Y.isoSpec.hom := Spec.map_preimage _
  have H : IsPullback X.isoSpec.inv (Spec.map φ) f Y.isoSpec.inv :=
    IsPullback.of_horiz_isIso ⟨by rw [hφ, Category.assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]⟩
  have := isIso_pushforwardBaseChange_app H M
  exact asIso ((pushforwardBaseChange H.toCommSq).app M)

private lemma isFiniteLocallyFree_pushforward_affine [IsAffine Y] [IsFinite f] [Flat f]
    [LocallyOfFinitePresentation f] {M : X.Modules} (hM : isFiniteLocallyFree X M) :
    isFiniteLocallyFree Y ((pushforward f).obj M) := by
  have : IsAffine X := isAffine_of_isAffineHom f
  obtain ⟨_, _⟩ := hM
  have : M.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation M
  let φ := Spec.preimage (X.isoSpec.inv ≫ f ≫ Y.isoSpec.hom)
  have hφ : Spec.map φ = X.isoSpec.inv ≫ f ≫ Y.isoSpec.hom := Spec.map_preimage _
  have : IsFinite (Spec.map φ) := by rw [hφ]; infer_instance
  have : Flat (Spec.map φ) := by rw [hφ]; infer_instance
  have : LocallyOfFinitePresentation (Spec.map φ) := by rw [hφ]; infer_instance
  obtain ⟨_, _⟩ : isFiniteLocallyFree (Spec Γ(Y, ⊤))
      ((pullback Y.isoSpec.inv).obj ((pushforward f).obj M)) :=
    (isFiniteLocallyFree (Spec Γ(Y, ⊤))).prop_of_iso (pushforwardIsoSpecMap f M).symm
      (isFiniteLocallyFree_pushforward_specMap φ ⟨inferInstance, inferInstance⟩)
  let e : (pullback Y.isoSpec.hom).obj ((pullback Y.isoSpec.inv).obj ((pushforward f).obj M)) ≅
      (pushforward f).obj M :=
    (pullbackComp Y.isoSpec.hom Y.isoSpec.inv).app ((pushforward f).obj M) ≪≫
      eqToIso (congrArg (fun g ↦ (pullback g).obj ((pushforward f).obj M)) Y.isoSpec.hom_inv_id) ≪≫
      (pullbackId Y).app ((pushforward f).obj M)
  exact (isFiniteLocallyFree Y).prop_of_iso e ⟨inferInstance, inferInstance⟩

private lemma isFinite_and_flat_and_locallyOfFinitePresentation_affine [IsAffine X] [IsAffine Y]
    (h : isFiniteLocallyFree Y ((pushforward f).obj (𝟙_ X.Modules))) :
    IsFinite f ∧ Flat f ∧ LocallyOfFinitePresentation f := by
  obtain ⟨_, _⟩ := h
  let φ := Spec.preimage (X.isoSpec.inv ≫ f ≫ Y.isoSpec.hom)
  have hφ : Spec.map φ = X.isoSpec.inv ≫ f ≫ Y.isoSpec.hom := Spec.map_preimage _
  let e : (pullback Y.isoSpec.inv).obj ((pushforward f).obj (𝟙_ X.Modules)) ≅
      (pushforward (Spec.map φ)).obj (𝟙_ (Spec Γ(X, ⊤)).Modules) :=
    (IsPullback.of_horiz_isIso (fst := X.isoSpec.inv) ⟨by simp [hφ]⟩).pullbackPushforwardUnitIso
  obtain ⟨hfin, hflat, hfp⟩ :=
    isFinite_and_flat_and_locallyOfFinitePresentation_specMap φ
      ((isFiniteLocallyFree (Spec Γ(Y, ⊤))).prop_of_iso e ⟨inferInstance, inferInstance⟩)
  have hf : f = X.isoSpec.hom ≫ Spec.map φ ≫ Y.isoSpec.inv := by
    rw [hφ, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Iso.hom_inv_id_assoc]
  rw [hf]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

end AffineTarget

section General

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Direct image along a finite, flat, locally finitely presented morphism preserves local freeness
of finitely presented `𝒪_X`-modules. -/
instance isLocallyFree_pushforward [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
    (M : X.Modules) [M.IsLocallyFree] [M.IsFinitePresentation] :
    ((pushforward f).obj M).IsLocallyFree := by
  let 𝒰 := Y.affineCover
  have : M.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation M
  refine ((isFiniteLocallyFree_iff_forall_pullback 𝒰 ((pushforward f).obj M)).mpr fun i ↦ ?_).1
  have H : IsPullback (Limits.pullback.fst f (𝒰.f i)) (Limits.pullback.snd f (𝒰.f i)) f (𝒰.f i) :=
    IsPullback.of_hasPullback f (𝒰.f i)
  have := isIso_pushforwardBaseChange_app H M
  exact (isFiniteLocallyFree (𝒰.X i)).prop_of_iso
    (asIso ((pushforwardBaseChange H.toCommSq).app M)).symm
    (isFiniteLocallyFree_pushforward_affine (Limits.pullback.snd f (𝒰.f i))
      ⟨inferInstance, inferInstance⟩)

/-- **Pushforward preserves finite locally free sheaves.** If `f : X ⟶ Y` is finite, flat, and
locally of finite presentation, then the direct image `f_* M` of every finite locally free
`𝒪_X`-module `M` is a finite locally free `𝒪_Y`-module. -/
theorem isFiniteLocallyFree_pushforward [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
    {M : X.Modules} (hM : isFiniteLocallyFree X M) :
    isFiniteLocallyFree Y ((pushforward f).obj M) := by
  have ⟨_, _⟩ := hM
  exact ⟨inferInstance, inferInstance⟩

/-- If `f : X ⟶ Y` is finite, flat, and locally of finite presentation, then `f_* 𝒪_X` is a finite
locally free `𝒪_Y`-module. -/
theorem isFiniteLocallyFree_pushforward_unit [IsFinite f] [Flat f]
    [LocallyOfFinitePresentation f] :
    isFiniteLocallyFree Y ((pushforward f).obj (𝟙_ X.Modules)) :=
  isFiniteLocallyFree_pushforward f (isMonoidal_isFiniteLocallyFree X).prop_unit

/-- **Characterization of finite locally free morphisms (Stacks, Lemma 29.48.2 (02KB)).** A
morphism of schemes `f : X ⟶ Y` is finite, flat, and locally of finite presentation if and only if
`f` is affine and `f_* 𝒪_X` is a finite locally free `𝒪_Y`-module. -/
@[stacks 02KB]
theorem _root_.AlgebraicGeometry.Scheme.Hom.isFinite_and_flat_and_locallyOfFinitePresentation_iff :
    IsFinite f ∧ Flat f ∧ LocallyOfFinitePresentation f ↔
      IsAffineHom f ∧ isFiniteLocallyFree Y ((pushforward f).obj (𝟙_ X.Modules)) := by
  refine ⟨fun ⟨_, _, _⟩ ↦ ⟨inferInstance, isFiniteLocallyFree_pushforward_unit f⟩,
    fun ⟨_, h⟩ ↦ ?_⟩
  let 𝒰 := Y.affineCover
  have : IsZariskiLocalAtTarget @LocallyOfFiniteType.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := @RingHom.FiniteType)
  have : IsZariskiLocalAtTarget @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := @RingHom.Flat)
  have : IsZariskiLocalAtTarget @LocallyOfFinitePresentation.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := @RingHom.FinitePresentation)
  rw [IsFinite.iff_isIntegralHom_and_locallyOfFiniteType,
    IsZariskiLocalAtTarget.iff_of_openCover (P := @IsIntegralHom) 𝒰,
    IsZariskiLocalAtTarget.iff_of_openCover (P := @LocallyOfFiniteType) 𝒰,
    IsZariskiLocalAtTarget.iff_of_openCover (P := @Flat) 𝒰,
    IsZariskiLocalAtTarget.iff_of_openCover (P := @LocallyOfFinitePresentation) 𝒰]
  have hcover (i : 𝒰.I₀) : IsFinite (Limits.pullback.snd f (𝒰.f i)) ∧
      Flat (Limits.pullback.snd f (𝒰.f i)) ∧
      LocallyOfFinitePresentation (Limits.pullback.snd f (𝒰.f i)) := by
    have : IsAffineHom (Limits.pullback.snd f (𝒰.f i)) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback f (𝒰.f i)) ‹_›
    have : IsAffine (Limits.pullback f (𝒰.f i)) :=
      isAffine_of_isAffineHom (Limits.pullback.snd f (𝒰.f i))
    have H : IsPullback (Limits.pullback.fst f (𝒰.f i)) (Limits.pullback.snd f (𝒰.f i))
        f (𝒰.f i) :=
      IsPullback.of_hasPullback f (𝒰.f i)
    exact isFinite_and_flat_and_locallyOfFinitePresentation_affine
      (Limits.pullback.snd f (𝒰.f i))
      ((isFiniteLocallyFree (𝒰.X i)).prop_of_iso H.pullbackPushforwardUnitIso
        ((isFiniteLocallyFree_iff_forall_pullback 𝒰 _).mp h i))
  exact ⟨⟨fun i ↦ by
        rw [Scheme.Cover.pullbackHom]
        exact ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mp (hcover i).1).1,
      fun i ↦ by
        rw [Scheme.Cover.pullbackHom]
        exact ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mp (hcover i).1).2⟩,
    fun i ↦ by rw [Scheme.Cover.pullbackHom]; exact (hcover i).2.1,
    fun i ↦ by rw [Scheme.Cover.pullbackHom]; exact (hcover i).2.2⟩

end General

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

variable {X Y Z : Scheme.{u}}

/-- Direct image of finite locally free sheaves along a finite, flat, locally finitely presented
morphism `f : X ⟶ Y`. -/
def pushforward (f : X ⟶ Y) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] :
    FiniteLocallyFreeSheaf X ⥤ FiniteLocallyFreeSheaf Y :=
  (Scheme.Modules.isFiniteLocallyFree Y).lift
    ((Scheme.Modules.isFiniteLocallyFree X).ι ⋙ Scheme.Modules.pushforward f)
    fun E ↦ Scheme.Modules.isFiniteLocallyFree_pushforward f E.property

/-- Direct image of finite locally free sheaves is the lift of module pushforward to the full
subcategories of finite locally free sheaves. -/
theorem pushforward_def (f : X ⟶ Y) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] :
    pushforward f = (Scheme.Modules.isFiniteLocallyFree Y).lift
      ((Scheme.Modules.isFiniteLocallyFree X).ι ⋙ Scheme.Modules.pushforward f)
      (fun E ↦ Scheme.Modules.isFiniteLocallyFree_pushforward f E.property) :=
  (rfl)

/-- The underlying `𝒪_Y`-module of `f_* E` is the module-level pushforward. -/
@[simp]
lemma pushforward_obj_obj (f : X ⟶ Y) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
    (E : FiniteLocallyFreeSheaf X) :
    ((pushforward f).obj E).obj = (Scheme.Modules.pushforward f).obj E.obj :=
  (rfl)

/-- Direct image of finite locally free sheaves along a finite locally free morphism commutes
with base change. -/
def pullbackPushforwardIso (f : X ⟶ Y) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
    {X' Y' : Scheme.{u}} {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {g' : X' ⟶ X}
    (H : IsPullback g' f' f g) [IsFinite f'] [Flat f'] [LocallyOfFinitePresentation f']
    (E : FiniteLocallyFreeSheaf X) :
    (pullback g).obj ((pushforward f).obj E) ≅
      (pushforward f').obj ((pullback g').obj E) := by
  letI := Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree E.obj E.property
  have := Scheme.Modules.isIso_pushforwardBaseChange_app_of_isAffineHom H E.obj
  exact ObjectProperty.isoMk _ (eqToIso (by rw [pullback_obj_obj, pushforward_obj_obj,
    Functor.comp_obj]) ≪≫
    asIso ((Scheme.Modules.pushforwardBaseChange H.toCommSq).app E.obj) ≪≫
    eqToIso (by rw [pushforward_obj_obj, pullback_obj_obj, Functor.comp_obj]))

/-- On underlying modules the comparison is the module base-change map. -/
@[simp]
theorem pullbackPushforwardIso_hom_hom (f : X ⟶ Y) [IsFinite f] [Flat f]
    [LocallyOfFinitePresentation f] {X' Y' : Scheme.{u}}
    {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {g' : X' ⟶ X} (H : IsPullback g' f' f g)
    [IsFinite f'] [Flat f'] [LocallyOfFinitePresentation f'] (E : FiniteLocallyFreeSheaf X) :
    (pullbackPushforwardIso f H E).hom.hom =
      eqToHom (by rw [pullback_obj_obj, pushforward_obj_obj, Functor.comp_obj]) ≫
        (Scheme.Modules.pushforwardBaseChange H.toCommSq).app E.obj ≫
        eqToHom (by rw [pushforward_obj_obj, pullback_obj_obj, Functor.comp_obj]) :=
  (rfl)

/-- Pushforward acts on morphisms of finite locally free sheaves by the underlying pushforward of
modules. -/
@[simp]
lemma pushforward_map_hom (f : X ⟶ Y) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
    {E F : FiniteLocallyFreeSheaf X} (φ : E ⟶ F) :
    ((pushforward f).map φ).hom =
      eqToHom (pushforward_obj_obj f E) ≫ (Scheme.Modules.pushforward f).map φ.hom ≫
        eqToHom (pushforward_obj_obj f F).symm := by
  cases pushforward_obj_obj f E
  cases pushforward_obj_obj f F
  unfold pushforward
  simp

/-- The base-change comparison for direct images of finite locally free sheaves is natural
in the sheaf. -/
@[reassoc]
theorem pullbackPushforwardIso_naturality (f : X ⟶ Y) [IsFinite f] [Flat f]
    [LocallyOfFinitePresentation f] {X' Y' : Scheme.{u}}
    {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {g' : X' ⟶ X} (H : IsPullback g' f' f g)
    [IsFinite f'] [Flat f'] [LocallyOfFinitePresentation f']
    {E F : FiniteLocallyFreeSheaf X} (φ : E ⟶ F) :
    (pullback g).map ((pushforward f).map φ) ≫ (pullbackPushforwardIso f H F).hom =
      (pullbackPushforwardIso f H E).hom ≫ (pushforward f').map ((pullback g').map φ) := by
  apply ObjectProperty.hom_ext
  have h := (Scheme.Modules.pushforwardBaseChange H.toCommSq).naturality φ.hom
  simp only [Functor.comp_map] at h
  simp only [ObjectProperty.FullSubcategory.comp_hom, pullbackPushforwardIso_hom_hom,
    pushforward_map_hom, pullback_map_hom, Functor.map_comp, eqToHom_map, Category.assoc,
    eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  rw [reassoc_of% h]

/-- Direct image of finite locally free sheaves commutes with the inclusion into all modules. -/
def pushforwardCompιIso (f : X ⟶ Y) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] :
    pushforward f ⋙ (Scheme.Modules.isFiniteLocallyFree Y).ι ≅
      (Scheme.Modules.isFiniteLocallyFree X).ι ⋙ Scheme.Modules.pushforward f :=
  ObjectProperty.liftCompιIso _ _ _

@[simp]
lemma pushforwardCompιIso_hom_app (f : X ⟶ Y) [IsFinite f] [Flat f]
    [LocallyOfFinitePresentation f] (E : FiniteLocallyFreeSheaf X) :
    (pushforwardCompιIso f).hom.app E = eqToHom (pushforward_obj_obj f E) :=
  (rfl)

@[simp]
lemma pushforwardCompιIso_inv_app (f : X ⟶ Y) [IsFinite f] [Flat f]
    [LocallyOfFinitePresentation f] (E : FiniteLocallyFreeSheaf X) :
    (pushforwardCompιIso f).inv.app E = eqToHom (pushforward_obj_obj f E).symm :=
  (rfl)

/-- Pullback of finite locally free sheaves along a finite, flat, locally finitely presented
morphism `f : X ⟶ Y` is left adjoint to direct image, restricting Mathlib's
`Scheme.Modules.pullbackPushforwardAdjunction`. -/
def pullbackPushforwardAdjunction (f : X ⟶ Y) [IsFinite f] [Flat f]
    [LocallyOfFinitePresentation f] :
    pullback f ⊣ pushforward f :=
  (Scheme.Modules.pullbackPushforwardAdjunction f).restrictFullyFaithful
    (Scheme.Modules.isFiniteLocallyFree Y).fullyFaithfulι
    (Scheme.Modules.isFiniteLocallyFree X).fullyFaithfulι
    (pullbackCompιIso f).symm (pushforwardCompιIso f).symm

/-- Pullback of finite locally free sheaves along a finite, flat, locally finitely presented
morphism is a left adjoint. -/
instance (f : X ⟶ Y) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] :
    (pullback f).IsLeftAdjoint :=
  (pullbackPushforwardAdjunction f).isLeftAdjoint

/-- Direct image of finite locally free sheaves along a finite, flat, locally finitely presented
morphism is a right adjoint. -/
instance (f : X ⟶ Y) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] :
    (pushforward f).IsRightAdjoint :=
  (pullbackPushforwardAdjunction f).isRightAdjoint

/-- On underlying modules, the unit of `pullbackPushforwardAdjunction` is the unit of Mathlib's
`Scheme.Modules.pullbackPushforwardAdjunction`. -/
@[simp]
theorem pullbackPushforwardAdjunction_unit_app_hom (f : X ⟶ Y) [IsFinite f] [Flat f]
    [LocallyOfFinitePresentation f] (E : FiniteLocallyFreeSheaf Y) :
    ((pullbackPushforwardAdjunction f).unit.app E).hom =
      (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E.obj ≫
        eqToHom ((pushforward_obj_obj f ((pullback f).obj E)).trans
          (congrArg (Scheme.Modules.pushforward f).obj (pullback_obj_obj f E))).symm := by
  have h :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).map_restrictFullyFaithful_unit_app
      (Scheme.Modules.isFiniteLocallyFree Y).fullyFaithfulι
      (Scheme.Modules.isFiniteLocallyFree X).fullyFaithfulι
      (L := pullback f) (R := pushforward f)
      (pullbackCompιIso f).symm (pushforwardCompιIso f).symm E
  exact h.trans (by simp [eqToHom_map])

/-- On underlying modules, the counit of `pullbackPushforwardAdjunction` is the counit of Mathlib's
`Scheme.Modules.pullbackPushforwardAdjunction`. -/
@[simp]
theorem pullbackPushforwardAdjunction_counit_app_hom (f : X ⟶ Y) [IsFinite f] [Flat f]
    [LocallyOfFinitePresentation f] (E : FiniteLocallyFreeSheaf X) :
    ((pullbackPushforwardAdjunction f).counit.app E).hom =
      eqToHom ((pullback_obj_obj f ((pushforward f).obj E)).trans
        (congrArg (Scheme.Modules.pullback f).obj (pushforward_obj_obj f E))) ≫
        (Scheme.Modules.pullbackPushforwardAdjunction f).counit.app E.obj := by
  have h :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).map_restrictFullyFaithful_counit_app
      (Scheme.Modules.isFiniteLocallyFree Y).fullyFaithfulι
      (Scheme.Modules.isFiniteLocallyFree X).fullyFaithfulι
      (L := pullback f) (R := pushforward f)
      (pullbackCompιIso f).symm (pushforwardCompιIso f).symm E
  exact h.trans (by simp [eqToHom_map])

/-- Direct image of finite locally free sheaves is additive. -/
instance pushforward_additive (f : X ⟶ Y) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] :
    (pushforward f).Additive where
  map_add := ObjectProperty.hom_ext _ ((Scheme.Modules.pushforward f).map_add)

/-- Direct image along the identity is naturally isomorphic to the identity functor on finite
locally free sheaves. -/
def pushforwardId (X : Scheme.{u}) : pushforward (𝟙 X) ≅ 𝟭 (FiniteLocallyFreeSheaf X) :=
  NatIso.ofComponents (fun E ↦
    ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree X)
      (eqToIso (pushforward_obj_obj (𝟙 X) E) ≪≫
        (Scheme.Modules.pushforwardId X).app E.obj)) fun {E F} φ ↦ by
    apply ObjectProperty.hom_ext
    simp [ObjectProperty.isoMk, ObjectProperty.homMk, pushforward_map_hom,
      Category.assoc, (Scheme.Modules.pushforwardId X).hom.naturality φ.hom]

/-- On underlying modules, the identity comparison is Mathlib's pushforward identity comparison. -/
@[simp]
theorem pushforwardId_hom_app_hom (X : Scheme.{u}) (E : FiniteLocallyFreeSheaf X) :
    ((pushforwardId X).hom.app E).hom =
      eqToHom (pushforward_obj_obj (𝟙 X) E) ≫
        (Scheme.Modules.pushforwardId X).hom.app E.obj := by
  simp only [pushforwardId, NatIso.ofComponents_hom_app, ObjectProperty.isoMk_hom,
    Iso.trans_hom, eqToIso.hom, ObjectProperty.homMk_hom, Iso.app_hom]

/-- The inverse identity comparison on underlying modules is Mathlib's inverse comparison. -/
@[simp]
theorem pushforwardId_inv_app_hom (X : Scheme.{u}) (E : FiniteLocallyFreeSheaf X) :
    ((pushforwardId X).inv.app E).hom =
      (Scheme.Modules.pushforwardId X).inv.app E.obj ≫
        eqToHom (pushforward_obj_obj (𝟙 X) E).symm := by
  simp only [pushforwardId, NatIso.ofComponents_inv_app, ObjectProperty.isoMk_inv,
    Iso.trans_inv, eqToIso.inv, ObjectProperty.homMk_hom, Iso.app_inv]

/-- The underlying `𝒪_Z`-module of successive direct images is the composite module pushforward. -/
lemma pushforwardComp_obj_obj (f : X ⟶ Y) (g : Y ⟶ Z) [IsFinite f] [Flat f]
    [LocallyOfFinitePresentation f] [IsFinite g] [Flat g] [LocallyOfFinitePresentation g]
    (E : FiniteLocallyFreeSheaf X) :
    ((pushforward f ⋙ pushforward g).obj E).obj =
      (Scheme.Modules.pushforward f ⋙ Scheme.Modules.pushforward g).obj E.obj :=
  (pushforward_obj_obj g ((pushforward f).obj E)).trans
    (congrArg (Scheme.Modules.pushforward g).obj (pushforward_obj_obj f E))

/-- Direct image along a composite is naturally isomorphic to successive direct image of finite
locally free sheaves. -/
def pushforwardComp (f : X ⟶ Y) (g : Y ⟶ Z) [IsFinite f] [Flat f]
    [LocallyOfFinitePresentation f] [IsFinite g] [Flat g] [LocallyOfFinitePresentation g] :
    pushforward f ⋙ pushforward g ≅ pushforward (f ≫ g) :=
  NatIso.ofComponents (fun E ↦
    ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree Z)
      (eqToIso (pushforwardComp_obj_obj f g E) ≪≫
        (Scheme.Modules.pushforwardComp f g).app E.obj ≪≫
        eqToIso (pushforward_obj_obj (f ≫ g) E).symm)) fun {E F} φ ↦ by
    apply ObjectProperty.hom_ext
    simp only [Functor.comp_obj, Functor.comp_map, ObjectProperty.isoMk_hom,
      Iso.trans_hom, eqToIso.hom, Iso.app_hom, ObjectProperty.FullSubcategory.comp_hom,
      pushforward_map_hom, Functor.map_comp, Category.assoc, ObjectProperty.homMk_hom,
      eqToHom_trans_assoc, eqToHom_refl, eqToHom_map, eqToHom_trans, Category.id_comp]
    have h := (Scheme.Modules.pushforwardComp f g).hom.naturality φ.hom
    simp only [Functor.comp_map] at h
    calc
      _ = eqToHom (pushforwardComp_obj_obj f g E) ≫
          ((Scheme.Modules.pushforward g).map ((Scheme.Modules.pushforward f).map φ.hom) ≫
            (Scheme.Modules.pushforwardComp f g).hom.app F.obj) ≫
          eqToHom (pushforward_obj_obj (f ≫ g) F).symm := by simp only [Category.assoc]
      _ = _ := by rw [h]; simp only [Category.assoc]

/-- On underlying modules, the composition comparison is Mathlib's pushforward composition
comparison. -/
@[simp]
theorem pushforwardComp_hom_app_hom (f : X ⟶ Y) (g : Y ⟶ Z) [IsFinite f] [Flat f]
    [LocallyOfFinitePresentation f] [IsFinite g] [Flat g] [LocallyOfFinitePresentation g]
    (E : FiniteLocallyFreeSheaf X) :
    ((pushforwardComp f g).hom.app E).hom =
      eqToHom (pushforwardComp_obj_obj f g E) ≫
        (Scheme.Modules.pushforwardComp f g).hom.app E.obj ≫
        eqToHom (pushforward_obj_obj (f ≫ g) E).symm := by
  simp only [pushforwardComp, NatIso.ofComponents_hom_app, ObjectProperty.isoMk_hom,
    Iso.trans_hom, eqToIso.hom, ObjectProperty.homMk_hom, Iso.app_hom]

/-- The inverse composition comparison on underlying modules is Mathlib's inverse comparison. -/
@[simp]
theorem pushforwardComp_inv_app_hom (f : X ⟶ Y) (g : Y ⟶ Z) [IsFinite f] [Flat f]
    [LocallyOfFinitePresentation f] [IsFinite g] [Flat g] [LocallyOfFinitePresentation g]
    (E : FiniteLocallyFreeSheaf X) :
    ((pushforwardComp f g).inv.app E).hom =
      eqToHom (pushforward_obj_obj (f ≫ g) E) ≫
        (Scheme.Modules.pushforwardComp f g).inv.app E.obj ≫
        eqToHom (pushforwardComp_obj_obj f g E).symm := by
  simp only [pushforwardComp, NatIso.ofComponents_inv_app, ObjectProperty.isoMk_inv,
    Iso.trans_inv, eqToIso.inv, ObjectProperty.homMk_hom, Iso.app_inv, Category.assoc]

section Monoid

open scoped MonObj

variable (f : X ⟶ Y) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]

/-- For a finite locally free morphism `f : X ⟶ Y`, the direct image `f_* 𝒪_X` is a monoid
object of vector bundles on `Y`: its multiplication and unit are those of the algebra of regular
functions `AlgebraicGeometry.Scheme.Hom.pushforwardStructureAlgebra f`. -/
instance _root_.AlgebraicGeometry.Scheme.Hom.monObjPushforwardUnit :
    MonObj ((pushforward f).obj (𝟙_ (FiniteLocallyFreeSheaf X))) :=
  letI : MonObj ((Scheme.Modules.isFiniteLocallyFree Y).ι.obj
      ((pushforward f).obj (𝟙_ (FiniteLocallyFreeSheaf X)))) :=
    MonObj.ofIso (M := f.pushforwardStructureAlgebra.X)
      (eqToIso (pushforward_obj_obj f (𝟙_ (FiniteLocallyFreeSheaf X))).symm)
  (Scheme.Modules.isFiniteLocallyFree Y).fullyFaithfulι.monObj _

-- The next two lemmas are not `simp` lemmas: `simp` already unfolds their left-hand sides through
-- the reducible `Functor.FullyFaithful.monObj`, to the unit and multiplication of `MonObj.ofIso`.
/-- On underlying modules, the unit of `f_* 𝒪_X` is that of the algebra of regular functions
`AlgebraicGeometry.Scheme.Hom.pushforwardStructureAlgebra f`, which is the map `𝒪_Y ⟶ f_* 𝒪_X` on
regular functions induced by `f`
(`AlgebraicGeometry.Scheme.Hom.pushforwardStructureAlgebra_one`). -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.one_pushforward_unit_hom :
    η[(pushforward f).obj (𝟙_ (FiniteLocallyFreeSheaf X))].hom =
      η[f.pushforwardStructureAlgebra.X] ≫
        eqToHom (f.pushforwardStructureAlgebra_X.trans (pushforward_obj_obj f (𝟙_ _)).symm) :=
  -- The unit comparison of the inclusion into all modules is by definition the identity, and
  -- `MonObj.ofIso` composes the unit of the function algebra with the given isomorphism.
  ((Scheme.Modules.isFiniteLocallyFree Y).fullyFaithfulι.map_preimage _).trans (Category.id_comp _)

/-- On underlying modules, the multiplication of `f_* 𝒪_X` is that of the algebra of regular
functions `AlgebraicGeometry.Scheme.Hom.pushforwardStructureAlgebra f`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.mul_pushforward_unit_hom :
    μ[(pushforward f).obj (𝟙_ (FiniteLocallyFreeSheaf X))].hom =
      (eqToHom ((pushforward_obj_obj f (𝟙_ _)).trans f.pushforwardStructureAlgebra_X.symm) ⊗ₘ
          eqToHom ((pushforward_obj_obj f (𝟙_ _)).trans f.pushforwardStructureAlgebra_X.symm)) ≫
        μ[f.pushforwardStructureAlgebra.X] ≫
          eqToHom (f.pushforwardStructureAlgebra_X.trans (pushforward_obj_obj f (𝟙_ _)).symm) :=
  -- The tensor comparison of the inclusion into all modules is by definition the identity, and
  -- `MonObj.ofIso` conjugates the multiplication of the function algebra by the given isomorphism.
  ((Scheme.Modules.isFiniteLocallyFree Y).fullyFaithfulι.map_preimage _).trans (Category.id_comp _)

end Monoid

/-- **The rank of a direct image.** Let `f : X ⟶ Y` be finite, flat and locally of finite
presentation, and let `E` be a finite locally free sheaf on `X` that has rank `n` at all points over
`y`. Then the rank of `f_* E` at `y` is `n` times the rank `Scheme.Hom.finrank f y` of `f`. -/
theorem rank_pushforward_apply (E : FiniteLocallyFreeSheaf X) (f : X ⟶ Y) [IsFinite f] [Flat f]
    [LocallyOfFinitePresentation f] {n : ℕ} (y : Y) (hE : ∀ x, f x = y → E.rank x = n) :
    ((pushforward f).obj E).rank y = n * f.finrank y := by
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top y)
  obtain ⟨p, rfl⟩ : y ∈ Set.range hU.fromSpec := by rwa [hU.range_fromSpec]
  have hV := hU.preimage f
  -- Over the affine open `U ∋ y`, `f` is the spectrum of the finite flat map
  -- `φ : Γ(Y, U) ⟶ Γ(X, f⁻¹ U)`, and the sections of `f_* E` over `U` are those of `E` over
  -- `f⁻¹ U`.
  have : (f.app U).hom.Finite := f.finite_app U hU
  have : (f.app U).hom.Flat := by
    rw [f.app_eq_appLE]
    exact f.flat_appLE hU hV le_rfl
  rw [f.finrank_fromSpec_eq_finrank_SpecMap_appLE hU p, ← f.app_eq_appLE,
    ← rankAtStalk_sections _ hU p, pushforward_obj_obj]
  algebraize [(f.app U).hom]
  let : _root_.Module Γ(Y, U) Γ(E.obj, f ⁻¹ᵁ U) := .compHom _ (f.app U).hom
  have : IsScalarTower Γ(Y, U) Γ(X, f ⁻¹ᵁ U) Γ(E.obj, f ⁻¹ᵁ U) :=
    IsScalarTower.of_compHom _ _ _
  let e : Γ((Scheme.Modules.pushforward f).obj E.obj, U) ≃ₗ[Γ(Y, U)] Γ(E.obj, f ⁻¹ᵁ U) :=
    { AddEquiv.refl _ with map_smul' := pushforward_obj_smul f E.obj }
  have ⟨_, _⟩ := E.obj.isFiniteLocallyFree_iff_forall_isAffineOpen.mp E.property _ hV
  rw [Module.rankAtStalk_eq_of_equiv e]
  refine (p.rankAtStalk_eq_mul_of_forall_comap_eq fun q hq ↦ ?_).trans
    (congrArg (n * ·) (Scheme.Hom.finrank_SpecMap_algebraMap _ _ p).symm)
  rw [rankAtStalk_sections _ hV]
  have h := congr($(IsAffineOpen.SpecMap_appLE_fromSpec f hU hV le_rfl) q)
  rw [← f.app_eq_appLE] at h
  exact hE _ (h.symm.trans (congrArg hU.fromSpec hq))

/-- **The rank of `f_* 𝒪_X` is the rank of `f`.** For a finite, flat, locally finitely presented
morphism `f : X ⟶ Y`, the rank of the finite locally free sheaf `f_* 𝒪_X` at `y` is Mathlib's rank
`Scheme.Hom.finrank f y` of the morphism `f` at `y`. -/
@[simp]
theorem rank_pushforward_unit_apply (f : X ⟶ Y) [IsFinite f] [Flat f]
    [LocallyOfFinitePresentation f] (y : Y) :
    ((pushforward f).obj (𝟙_ (FiniteLocallyFreeSheaf X))).rank y = f.finrank y := by
  rw [(𝟙_ (FiniteLocallyFreeSheaf X)).rank_pushforward_apply f y fun x _ ↦
    (isInvertible_iff_forall_rank_eq_one (𝟙_ (FiniteLocallyFreeSheaf X))).mp
      (SheafOfModules.isInvertible_tensorUnit X) x,
    one_mul]

/-- **Freeness of the direct image of the structure sheaf is stable under base change.** Let
`f : X ⟶ Y` be the base change of a finite, flat, locally finitely presented morphism
`p : S' ⟶ S` along `g : Y ⟶ S`. If `p_* 𝒪_{S'} ≅ 𝒪_S^I`, then `f_* 𝒪_X ≅ 𝒪_Y^I`: by affine base
change, `f_* 𝒪_X ≅ g^* p_* 𝒪_{S'}`. -/
def pushforwardUnitIsoFreeOfIsPullback {S S' : Scheme.{u}} {p : S' ⟶ S} [IsFinite p] [Flat p]
    [LocallyOfFinitePresentation p] {g : Y ⟶ S} {g' : X ⟶ S'} {f : X ⟶ Y} [IsFinite f] [Flat f]
    [LocallyOfFinitePresentation f] (H : IsPullback g' f p g) {I : Type u} [Finite I]
    (e : (pushforward p).obj (𝟙_ (FiniteLocallyFreeSheaf S')) ≅ free S I) :
    (pushforward f).obj (𝟙_ (FiniteLocallyFreeSheaf X)) ≅ free Y I :=
  (pushforward f).mapIso (pullbackUnitIso g').symm ≪≫ (pullbackPushforwardIso p H _).symm ≪≫
    (pullback g).mapIso e ≪≫ pullbackFreeIso g I

/-- `pushforwardUnitIsoFreeOfIsPullback` is the direct image of the inverse of `g'^* 𝒪_{S'} ≅ 𝒪_X`,
followed by the inverse of affine base change `g^* p_* ≅ f_* g'^*`, the pullback of `e` and
`g^* 𝒪_S^I ≅ 𝒪_Y^I`. -/
lemma pushforwardUnitIsoFreeOfIsPullback_def {S S' : Scheme.{u}} {p : S' ⟶ S} [IsFinite p]
    [Flat p] [LocallyOfFinitePresentation p] {g : Y ⟶ S} {g' : X ⟶ S'} {f : X ⟶ Y} [IsFinite f]
    [Flat f] [LocallyOfFinitePresentation f] (H : IsPullback g' f p g) {I : Type u} [Finite I]
    (e : (pushforward p).obj (𝟙_ (FiniteLocallyFreeSheaf S')) ≅ free S I) :
    pushforwardUnitIsoFreeOfIsPullback H e =
      (pushforward f).mapIso (pullbackUnitIso g').symm ≪≫ (pullbackPushforwardIso p H _).symm ≪≫
        (pullback g).mapIso e ≪≫ pullbackFreeIso g I :=
  (rfl)

/-- **The direct image of the structure sheaf along a finite free algebra is free.** If `b` is a
basis of the `R`-algebra `A` indexed by `I`, then the direct image of `𝒪_{Spec A}` along
`Spec A ⟶ Spec R` is the free sheaf on `I`: it is the sheaf associated with `A` regarded as an
`R`-module, and `b` identifies `A` with `I →₀ R`. -/
def pushforwardUnitSpecIsoFree {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [_root_.Module.FinitePresentation R A] [_root_.Module.Free R A] {I : Type u} [Finite I]
    (b : _root_.Module.Basis I R A) :
    (pushforward (Spec.map (CommRingCat.ofHom (algebraMap R A)))).obj
      (𝟙_ (FiniteLocallyFreeSheaf (Spec (.of A)))) ≅ free (Spec (.of R)) I :=
  ObjectProperty.isoMk _ (eqToIso (pushforward_obj_obj _ _) ≪≫
    (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom (algebraMap R A))
      (ModuleCat.of A A)).symm ≪≫
    (tilde.functor (CommRingCat.of R)).mapIso
      (ModuleCat.restrictScalarsAlgebraMapIso (R := R) (S := A) A ≪≫ b.repr.toModuleIso) ≪≫
    tildeFinsupp I ≪≫ eqToIso (free_obj (Spec (.of R)) I).symm)

/-- `pushforwardUnitSpecIsoFree` identifies the direct image of `𝒪_{Spec A}` with the sheaf
associated with `A` regarded as an `R`-module (`tildeRestrictScalarsIsoPushforward`), followed
by the sheafification of `b.repr : A ≃ (I →₀ R)` and `tildeFinsupp`. -/
lemma pushforwardUnitSpecIsoFree_hom {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [_root_.Module.FinitePresentation R A] [_root_.Module.Free R A] {I : Type u} [Finite I]
    (b : _root_.Module.Basis I R A) :
    (pushforwardUnitSpecIsoFree b).hom = ObjectProperty.homMk (eqToHom (pushforward_obj_obj _ _) ≫
      (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom (algebraMap R A))
        (ModuleCat.of A A)).inv ≫
      (tilde.functor (CommRingCat.of R)).map
        (ModuleCat.restrictScalarsAlgebraMapIso (R := R) (S := A) A ≪≫ b.repr.toModuleIso).hom ≫
      (tildeFinsupp I).hom ≫ eqToHom (free_obj (Spec (.of R)) I).symm) :=
  (rfl)

/-- **Over a local base, the direct image of the structure sheaf is free after base change.**
Let `f : X ⟶ Y` be the base change of a finite, flat, locally finitely presented morphism
`p : S' ⟶ Spec R` along `g : Y ⟶ Spec R`, with `R` a local ring. Then `f_* 𝒪_X ≅ 𝒪_Y^n`, where `n`
is the rank of `p` at the closed point. -/
theorem nonempty_pushforward_unit_iso_free_of_isPullback {R : CommRingCat.{u}} [IsLocalRing R]
    {S' : Scheme.{u}} {p : S' ⟶ Spec R} [IsFinite p] [Flat p] [LocallyOfFinitePresentation p]
    {g : Y ⟶ Spec R} {g' : X ⟶ S'} {f : X ⟶ Y} [IsFinite f] [Flat f]
    [LocallyOfFinitePresentation f] (H : IsPullback g' f p g) :
    Nonempty ((pushforward f).obj (𝟙_ (FiniteLocallyFreeSheaf X)) ≅
      free Y (ULift.{u} (Fin (p.finrank (IsLocalRing.closedPoint R))))) :=
  ⟨pushforwardUnitIsoFreeOfIsPullback H (isoFreeOfIsLocalRing _ (rank_pushforward_unit_apply p _))⟩

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

end
