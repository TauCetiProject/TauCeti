/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.Basic
public import TauCeti.AlgebraicGeometry.Modules.Biprod
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.CategoryTheory.Monoidal.Subcategory

/-!
# Finite locally free sheaves on a scheme

A sheaf of `𝒪_X`-modules on a scheme `X` is finite locally free if it is locally free and finitely
presented (`SheafOfModules.isFiniteLocallyFree`). These are the sheaves of sections of algebraic
vector bundles of finite rank. This file packages them as the full subcategory
`FiniteLocallyFreeSheaf X` of `X.Modules` and equips it with the structure inherited from
`X.Modules`:

* it is closed under isomorphisms, and its objects are quasi-coherent;
* it is a symmetric monoidal category, with the tensor product and unit `𝒪_X` of `X.Modules`, and
  its inclusion into `X.Modules` is braided monoidal;
* it is an additive category: it contains the zero sheaf and is closed under direct sums, so it
  has finite biproducts, computed in `X.Modules`;
* it is stable under pullback along an arbitrary morphism of schemes `f : X ⟶ Y`, giving the
  strong symmetric monoidal functor `FiniteLocallyFreeSheaf Y ⥤ FiniteLocallyFreeSheaf X`.

Invertible sheaves are finite locally free, and finite locally free sheaves are finitely
presented; the corresponding inclusions of full subcategories are fully faithful.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree X`: finite local freeness as a property
  of `𝒪_X`-modules;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf X`: the full subcategory of finite locally
  free sheaves in `X.Modules`;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free X I`: the free sheaf on a finite type
  `I`;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback f`: the pullback of finite locally
  free sheaves along a morphism of schemes `f`;
* `FiniteLocallyFreeSheaf.pullbackBraided`: pullback inherits its symmetric monoidal structure
  from `Scheme.Modules.pullbackBraided`, with comparison maps given by `pullback_δ_hom` and
  `pullback_η_hom`;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackFreeIso f I`: pullback of a finite
  free sheaf as a free sheaf on the same basis;
* `AlgebraicGeometry.Scheme.Modules.isMonoidal_isFiniteLocallyFree`: finite local freeness is a
  monoidal property of `𝒪_X`-modules;
* `AlgebraicGeometry.Scheme.Modules.containsZero_isFiniteLocallyFree` and
  `AlgebraicGeometry.Scheme.Modules.isClosedUnderFiniteProducts_isFiniteLocallyFree`, from which
  `FiniteLocallyFreeSheaf X` has finite biproducts;
* `AlgebraicGeometry.Scheme.isInvertible_le_isFiniteLocallyFree`: every invertible sheaf is
  finite locally free;
* `FiniteLocallyFreeSheaf.toFinitelyPresented` and `InvertibleSheaf.toFiniteLocallyFree`: the
  fully faithful inclusions;
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.trivialIsoFree X`: the trivial invertible sheaf is the
  free sheaf on `PUnit`.

## References

* [The Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
-/

public section

open CategoryTheory Limits MonoidalCategory

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable (X : Scheme.{u})

/-- Finite local freeness of `𝒪_X`-modules, as a property of objects of `X.Modules`: an
`𝒪_X`-module is finite locally free if it is locally free and finitely presented. -/
abbrev _root_.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree : ObjectProperty X.Modules :=
  _root_.SheafOfModules.isFiniteLocallyFree X.ringCatSheaf

variable {X} in
/-- A finite locally free `𝒪_X`-module is quasi-coherent. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree
    (E : X.Modules) (hE : Scheme.Modules.isFiniteLocallyFree X E) : E.IsQuasicoherent :=
  -- Instance search uses the underlying category of sheaves of modules here.
  let F : _root_.SheafOfModules X.ringCatSheaf := E
  have : F.IsLocallyFree := hE.1
  inferInstanceAs F.IsQuasicoherent

/-- Finite local freeness of `𝒪_X`-modules is invariant under isomorphism. -/
instance _root_.AlgebraicGeometry.Scheme.Modules.isClosedUnderIsomorphisms_isFiniteLocallyFree :
    (Scheme.Modules.isFiniteLocallyFree X).IsClosedUnderIsomorphisms :=
  inferInstanceAs
    (_root_.SheafOfModules.isFiniteLocallyFree X.ringCatSheaf).IsClosedUnderIsomorphisms

/-- Finite local freeness is a monoidal property of `𝒪_X`-modules: the structure sheaf is finite
locally free, and finite locally free sheaves are closed under tensor products. -/
instance _root_.AlgebraicGeometry.Scheme.Modules.isMonoidal_isFiniteLocallyFree :
    (Scheme.Modules.isFiniteLocallyFree X).IsMonoidal :=
  SheafOfModules.isMonoidal_isFiniteLocallyFree (R := X.sheaf)

/-- The zero `𝒪_X`-module is finite locally free. -/
instance _root_.AlgebraicGeometry.Scheme.Modules.containsZero_isFiniteLocallyFree :
    (Scheme.Modules.isFiniteLocallyFree X).ContainsZero :=
  SheafOfModules.containsZero_isFiniteLocallyFree (R := X.ringCatSheaf)

/-- Finite locally free `𝒪_X`-modules are closed under finite products, which are the finite
direct sums in `X.Modules`. -/
instance _root_.AlgebraicGeometry.Scheme.Modules.isClosedUnderFiniteProducts_isFiniteLocallyFree :
    (Scheme.Modules.isFiniteLocallyFree X).IsClosedUnderFiniteProducts :=
  SheafOfModules.isClosedUnderFiniteProducts_isFiniteLocallyFree (R := X.ringCatSheaf)

variable {X} in
/-- An `𝒪_X`-module is finite locally free (locally free and finitely presented) if and only if it
is locally free and of finite type. -/
theorem
    _root_.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_iff_isLocallyFree_and_isFiniteType
    (M : X.Modules) :
    Scheme.Modules.isFiniteLocallyFree X M ↔ M.IsLocallyFree ∧ M.IsFiniteType :=
  _root_.SheafOfModules.isFiniteLocallyFree_iff_isLocallyFree_and_isFiniteType (R := X.sheaf) M

/-- The free `𝒪_X`-module on a finite index type is finite locally free. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_free (I : Type u) [Finite I] :
    Scheme.Modules.isFiniteLocallyFree X (_root_.SheafOfModules.free I) :=
  SheafOfModules.isFiniteLocallyFree_free (R := X.ringCatSheaf) I

variable {X} in
/-- Pulling back a finite locally free `𝒪_X`-module along an arbitrary morphism of schemes produces
a finite locally free sheaf. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_pullback {Y : Scheme.{u}}
    (f : Y ⟶ X) {M : X.Modules} (hM : Scheme.Modules.isFiniteLocallyFree X M) :
    Scheme.Modules.isFiniteLocallyFree Y ((Scheme.Modules.pullback f).obj M) :=
  have := hM.1
  have := hM.2
  ⟨Scheme.Modules.isLocallyFree_pullback f M, Scheme.Modules.isFinitePresentation_pullback f M⟩

variable {X} in
/-- If `F` is finite locally free over an open `U`, then `g^* F` is finite locally free over
`g⁻¹(U)`. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_pullback_preimage
    {X' : Scheme.{u}} (g : X' ⟶ X) (F : X.Modules) (U : X.Opens)
    (hF : Scheme.Modules.isFiniteLocallyFree U ((Scheme.Modules.pullback U.ι).obj F)) :
    Scheme.Modules.isFiniteLocallyFree (g ⁻¹ᵁ U)
      ((Scheme.Modules.pullback (g ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback g).obj F)) :=
  (Scheme.Modules.isFiniteLocallyFree _).prop_of_iso
    ((Scheme.Modules.pullbackCompIsoOfCommSq ⟨morphismRestrict_ι g U⟩).app F)
    (Scheme.Modules.isFiniteLocallyFree_pullback (g ∣_ U) hF)

variable {X} in
/-- A pullback along a composite is finite locally free exactly when the iterated
pullback is finite locally free. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_pullback_comp_iff
    {Y Z : Scheme.{u}} (M : X.Modules) (f : Y ⟶ X) (g : Z ⟶ Y) :
    Scheme.Modules.isFiniteLocallyFree Z ((Scheme.Modules.pullback (g ≫ f)).obj M) ↔
      Scheme.Modules.isFiniteLocallyFree Z
        ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback f).obj M)) :=
  (Scheme.Modules.isFiniteLocallyFree Z).prop_iff_of_iso
    ((Scheme.Modules.pullbackComp g f).app M).symm

variable {X} in
/-- Restricting a finite locally free `𝒪_X`-module along an open immersion produces a finite
locally free sheaf. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_restrict {U : Scheme.{u}}
    (j : U ⟶ X) [IsOpenImmersion j] {M : X.Modules}
    (hM : Scheme.Modules.isFiniteLocallyFree X M) :
    Scheme.Modules.isFiniteLocallyFree U (M.restrict j) :=
  (Scheme.Modules.isFiniteLocallyFree U).prop_of_iso
    ((Scheme.Modules.restrictFunctorIsoPullback j).app M).symm
    (Scheme.Modules.isFiniteLocallyFree_pullback j hM)

/-- The full category of finite locally free sheaves on a scheme, that is, of locally free and
finitely presented `𝒪_X`-modules. Its morphisms are morphisms of `𝒪_X`-modules. -/
abbrev FiniteLocallyFreeSheaf : Type _ :=
  (Scheme.Modules.isFiniteLocallyFree X).FullSubcategory

namespace FiniteLocallyFreeSheaf

variable {X}

instance (E : FiniteLocallyFreeSheaf X) : E.obj.IsLocallyFree :=
  E.property.1

instance (E : FiniteLocallyFreeSheaf X) : E.obj.IsFinitePresentation :=
  E.property.2

/-- A finite locally free sheaf is of finite type. -/
instance (E : FiniteLocallyFreeSheaf X) : E.obj.IsFiniteType :=
  -- Finite presentation implies finite type for sheaves of modules, and instance search does not
  -- unfold `X.Modules`, so the underlying object is rebound with the type of sheaves of modules.
  let F : _root_.SheafOfModules X.ringCatSheaf := E.obj
  inferInstanceAs F.IsFiniteType

/-- A finite locally free sheaf is quasi-coherent. -/
instance (E : FiniteLocallyFreeSheaf X) : E.obj.IsQuasicoherent :=
  E.obj.isQuasicoherent_of_isFiniteLocallyFree E.property

/-- The category of finite locally free sheaves has finite biproducts, computed in
`X.Modules`; together with its preadditive structure this makes it an additive category. -/
instance : HasFiniteBiproducts (FiniteLocallyFreeSheaf X) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- The category of finite locally free sheaves has binary biproducts `E ⊞ F`, computed in
`X.Modules`. -/
instance : HasBinaryBiproducts (FiniteLocallyFreeSheaf X) :=
  hasBinaryBiproducts_of_finite_biproducts _

variable (X)

-- Exposed so that the underlying sheaf is definitionally Mathlib's free sheaf, whose basis
-- inclusions `SheafOfModules.ιFree` are morphisms into it.
/-- The free sheaf on a finite type, as a finite locally free sheaf. -/
@[expose]
def free (I : Type u) [Finite I] : FiniteLocallyFreeSheaf X :=
  ⟨_root_.SheafOfModules.free (R := X.ringCatSheaf) I,
    Scheme.Modules.isFiniteLocallyFree_free X I⟩

@[simp]
lemma free_obj (I : Type u) [Finite I] :
    (free X I).obj = _root_.SheafOfModules.free (R := X.ringCatSheaf) I :=
  (rfl)

variable {X} in
/-- The pullback of finite locally free sheaves along a morphism of schemes `f : X ⟶ Y`: the
pullback of a locally free and finitely presented `𝒪_Y`-module is a locally free and finitely
presented `𝒪_X`-module. -/
def pullback {Y : Scheme.{u}} (f : X ⟶ Y) : FiniteLocallyFreeSheaf Y ⥤ FiniteLocallyFreeSheaf X :=
  (Scheme.Modules.isFiniteLocallyFree X).lift
    ((Scheme.Modules.isFiniteLocallyFree Y).ι ⋙ Scheme.Modules.pullback f)
    fun E ↦ Scheme.Modules.isFiniteLocallyFree_pullback f E.property

variable {X} in
/-- The underlying sheaf of the pullback of a finite locally free sheaf is its pullback as an
`𝒪_Y`-module. -/
@[simp]
lemma pullback_obj_obj {Y : Scheme.{u}} (f : X ⟶ Y) (E : FiniteLocallyFreeSheaf Y) :
    ((pullback f).obj E).obj = (Scheme.Modules.pullback f).obj E.obj :=
  (rfl)

variable {X} in
/-- Pullback of a free sheaf, expressed in the finite locally free category. -/
noncomputable def pullbackFreeIso {Y : Scheme.{u}} (f : X ⟶ Y) (J : Type u) [Finite J] :
    (pullback f).obj (free Y J) ≅ free X J :=
  ObjectProperty.isoMk _
    (eqToIso (by rw [pullback_obj_obj, free_obj]; rfl) ≪≫
      SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom J)

variable {X} in
/-- On underlying modules, `pullbackFreeIso f J` is Mathlib's identification of the pullback of a
free sheaf. -/
@[simp]
lemma pullbackFreeIso_hom_hom {Y : Scheme.{u}} (f : X ⟶ Y) (J : Type u) [Finite J] :
    (pullbackFreeIso f J).hom.hom =
      eqToHom (by rw [pullback_obj_obj, free_obj]; rfl) ≫
        (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom J).hom :=
  (rfl)

variable {X} in
/-- On underlying modules, the inverse of `pullbackFreeIso f J` is the inverse of Mathlib's
identification of the pullback of a free sheaf. -/
@[simp]
lemma pullbackFreeIso_inv_hom {Y : Scheme.{u}} (f : X ⟶ Y) (J : Type u) [Finite J] :
    (pullbackFreeIso f J).inv.hom =
      (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom J).inv ≫
        eqToHom (by rw [pullback_obj_obj, free_obj]; rfl) :=
  (rfl)

variable {X} in
/-- The morphism of modules underlying `pullbackFreeIso` is Mathlib's comparison of the pullback of
a free sheaf with the free sheaf. -/
@[simp]
lemma pullbackFreeIso_hom_hom {Y : Scheme.{u}} (f : X ⟶ Y) (J : Type u) [Finite J] :
    (pullbackFreeIso f J).hom.hom = eqToHom (pullback_obj_obj f (free Y J)) ≫
      (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom J).hom :=
  (rfl)

variable {X} in
/-- The morphism of modules underlying the inverse of `pullbackFreeIso` is the inverse of Mathlib's
comparison of the pullback of a free sheaf with the free sheaf. -/
@[simp]
lemma pullbackFreeIso_inv_hom {Y : Scheme.{u}} (f : X ⟶ Y) (J : Type u) [Finite J] :
    (pullbackFreeIso f J).inv.hom =
      (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom J).inv ≫
        eqToHom (pullback_obj_obj f (free Y J)).symm :=
  (rfl)

variable {X} in
/-- Pullback of finite locally free sheaves is the lift of module pullback to the full subcategories
of finite locally free sheaves. -/
lemma pullback_def {Y : Scheme.{u}} (f : X ⟶ Y) :
    pullback f = (Scheme.Modules.isFiniteLocallyFree X).lift
      ((Scheme.Modules.isFiniteLocallyFree Y).ι ⋙ Scheme.Modules.pullback f)
      (fun E ↦ Scheme.Modules.isFiniteLocallyFree_pullback f E.property) :=
  (rfl)

variable {X} in
/-- Pullback of finite locally free sheaves is an additive functor. -/
instance pullback_additive {Y : Scheme.{u}} (f : X ⟶ Y) : (pullback f).Additive := by
  rw [pullback_def]
  infer_instance

variable {X} in
/-- Pullback acts on a morphism of finite locally free sheaves by the underlying pullback of
modules. -/
@[simp]
lemma pullback_map_hom {Y : Scheme.{u}} (f : X ⟶ Y) {E F : FiniteLocallyFreeSheaf Y}
    (φ : E ⟶ F) :
    ((pullback f).map φ).hom =
      eqToHom (pullback_obj_obj f E) ≫ (Scheme.Modules.pullback f).map φ.hom ≫
        eqToHom (pullback_obj_obj f F).symm := by
  cases pullback_obj_obj f E
  cases pullback_obj_obj f F
  unfold pullback
  simp

variable {X} in
/-- Pullback of finite locally free sheaves commutes with the inclusion into all modules. -/
def pullbackCompιIso {Y : Scheme.{u}} (f : X ⟶ Y) :
    pullback f ⋙ (Scheme.Modules.isFiniteLocallyFree X).ι ≅
      (Scheme.Modules.isFiniteLocallyFree Y).ι ⋙ Scheme.Modules.pullback f :=
  ObjectProperty.liftCompιIso _ _ _

variable {X} in
@[simp]
lemma pullbackCompιIso_hom_app {Y : Scheme.{u}} (f : X ⟶ Y) (E : FiniteLocallyFreeSheaf Y) :
    (pullbackCompιIso f).hom.app E = eqToHom (pullback_obj_obj f E) :=
  (rfl)

variable {X} in
@[simp]
lemma pullbackCompιIso_inv_app {Y : Scheme.{u}} (f : X ⟶ Y) (E : FiniteLocallyFreeSheaf Y) :
    (pullbackCompιIso f).inv.app E = eqToHom (pullback_obj_obj f E).symm :=
  (rfl)

section ModuleHom

variable {X Y : Scheme.{u}} {j : Y ⟶ X} {E F : FiniteLocallyFreeSheaf X}

/-- View a morphism between pullbacks of finite locally free sheaves as a morphism of
the corresponding pullbacks in the category of modules. -/
def toModuleHom (f : (pullback j).obj E ⟶ (pullback j).obj F) :
    (Scheme.Modules.pullback j).obj E.obj ⟶ (Scheme.Modules.pullback j).obj F.obj :=
  ((pullbackCompιIso j).app E).homCongr ((pullbackCompιIso j).app F) f.hom

theorem toModuleHom_def (f : (pullback j).obj E ⟶ (pullback j).obj F) :
    toModuleHom f = eqToHom (pullback_obj_obj j E).symm ≫ f.hom ≫ eqToHom (pullback_obj_obj j F) :=
  (rfl)

/-- Morphisms between pullbacks agree if their underlying module morphisms agree. -/
theorem hom_ext_of_toModuleHom_eq {f g : (pullback j).obj E ⟶ (pullback j).obj F}
    (h : toModuleHom f = toModuleHom g) : f = g :=
  ObjectProperty.hom_ext _ ((Iso.homCongr _ _).injective h)

@[simp] theorem toModuleHom_id (E : FiniteLocallyFreeSheaf X) :
    toModuleHom (𝟙 ((pullback j).obj E)) = 𝟙 _ := by
  simp [toModuleHom_def]

@[simp] theorem toModuleHom_comp {G : FiniteLocallyFreeSheaf X}
    (f : (pullback j).obj E ⟶ (pullback j).obj F)
    (g : (pullback j).obj F ⟶ (pullback j).obj G) :
    toModuleHom (f ≫ g) = toModuleHom f ≫ toModuleHom g :=
  Iso.homCongr_comp _ _ _ f.hom g.hom

instance (f : (pullback j).obj E ⟶ (pullback j).obj F) [IsIso f] :
    IsIso (toModuleHom f) := by
  rw [toModuleHom, Iso.homCongr_apply]
  infer_instance

/-- Passing to the underlying module morphism commutes with categorical inversion. -/
@[simp] theorem toModuleHom_inv (f : (pullback j).obj E ⟶ (pullback j).obj F) [IsIso f] :
    toModuleHom (inv f) = inv (toModuleHom f) := by
  apply IsIso.eq_inv_of_hom_inv_id
  rw [← toModuleHom_comp, IsIso.hom_inv_id, toModuleHom_id]

@[simp] theorem toModuleHom_map (f : E ⟶ F) :
    toModuleHom ((pullback j).map f) = (Scheme.Modules.pullback j).map f.hom := by
  rw [toModuleHom, Iso.homCongr_apply]
  have h := (pullbackCompιIso j).hom.naturality f
  dsimp only [Functor.comp_map, ObjectProperty.ι_map] at h
  simp only [Iso.app_hom, Iso.app_inv]
  rw [h, Iso.inv_hom_id_app_assoc]

end ModuleHom

/-- The fully faithful inclusion of finite locally free sheaves into finitely presented
sheaves. -/
abbrev toFinitelyPresented : FiniteLocallyFreeSheaf X ⥤ FinitelyPresentedSheaf X :=
  ObjectProperty.ιOfLE fun _ hE ↦ hE.2

-- The two full subcategories live in `X.Modules` and in the definitionally equal category of
-- sheaves of modules, which instance search does not identify; so the instances for `ιOfLE` are
-- applied explicitly.
instance : (toFinitelyPresented X).Full :=
  ObjectProperty.full_ιOfLE _

instance : (toFinitelyPresented X).Faithful :=
  ObjectProperty.faithful_ιOfLE _

variable {X} in
/-- The underlying sheaf of a finite locally free sheaf `E`, viewed as a finitely presented sheaf,
is that of `E`. -/
@[simp]
lemma toModules_obj_toFinitelyPresented_obj (E : FiniteLocallyFreeSheaf X) :
    (FinitelyPresentedSheaf.toModules X).obj ((toFinitelyPresented X).obj E) = E.obj :=
  (rfl)

variable {X} in
/-- The underlying morphism of a morphism `f` of finite locally free sheaves, viewed as a morphism
of finitely presented sheaves, is that of `f`. -/
@[simp]
lemma toModules_map_toFinitelyPresented_map {E F : FiniteLocallyFreeSheaf X} (f : E ⟶ F) :
    (FinitelyPresentedSheaf.toModules X).map ((toFinitelyPresented X).map f) = f.hom :=
  (rfl)

section Monoidal

open Functor.OplaxMonoidal Functor.LaxMonoidal

variable {X} {Y : Scheme.{u}} (f : X ⟶ Y)

private theorem isFiniteLocallyFree_pullback_of_finiteLocallyFree (E : FiniteLocallyFreeSheaf Y) :
    Scheme.Modules.isFiniteLocallyFree X ((Scheme.Modules.pullback f).obj E.obj) :=
  Scheme.Modules.isFiniteLocallyFree_pullback f E.property

/-- Pullback of finite locally free sheaves along any scheme morphism is strong symmetric
monoidal, lifted from `Scheme.Modules.pullbackBraided`. -/
instance pullbackBraided : (pullback f).Braided :=
  inferInstanceAs (((Scheme.Modules.isFiniteLocallyFree X).lift
    ((Scheme.Modules.isFiniteLocallyFree Y).ι ⋙ Scheme.Modules.pullback f)
    (fun E ↦ Scheme.Modules.isFiniteLocallyFree_pullback f E.property)).Braided)

instance isMonoidal_pullbackCompιIso_hom {X' Y' : Scheme.{u}} (f : X' ⟶ Y') :
    NatTrans.IsMonoidal (pullbackCompιIso f).hom :=
  ObjectProperty.isMonoidal_liftCompιIso_hom (Scheme.Modules.isFiniteLocallyFree X')
    ((Scheme.Modules.isFiniteLocallyFree Y').ι ⋙ Scheme.Modules.pullback f)
    (isFiniteLocallyFree_pullback_of_finiteLocallyFree f)

/-- The tensor comparison of pullback of finite locally free sheaves is the module
comparison `μ`, transported along `pullback_obj_obj`. -/
@[simp]
theorem pullback_μ_hom (E F : FiniteLocallyFreeSheaf Y) :
    (μ (pullback f) E F).hom =
      (eqToHom (pullback_obj_obj f E) ⊗ₘ eqToHom (pullback_obj_obj f F)) ≫
        μ (Scheme.Modules.pullback f) E.obj F.obj ≫
        eqToHom (pullback_obj_obj f (E ⊗ F)).symm := by
  refine (ObjectProperty.lift_ι_comp_μ_hom _ _ _
    (isFiniteLocallyFree_pullback_of_finiteLocallyFree f) E F).trans ?_
  unfold pullback
  simp only [ObjectProperty.lift_obj_obj, Functor.comp_obj, ObjectProperty.ι_obj,
    ObjectProperty.tensorObj_obj, eqToHom_refl, Category.comp_id]
  -- Each remaining cast identifies the underlying sheaf of a lifted pullback with
  -- the ambient pullback of that sheaf. These objects agree definitionally.
  erw [eqToHom_refl, eqToHom_refl, MonoidalCategory.tensorHom_id,
    MonoidalCategory.id_whiskerRight, Category.id_comp]

/-- The unit comparison of pullback of finite locally free sheaves inverts
`Scheme.Modules.pullbackObjUnitIso`. -/
@[simp]
theorem pullback_ε_hom :
    (ε (pullback f)).hom =
      (Scheme.Modules.pullbackObjUnitIso f).inv ≫ eqToHom (pullback_obj_obj f (𝟙_ _)).symm := by
  refine (ObjectProperty.lift_ι_comp_ε_hom _ _ _
    (isFiniteLocallyFree_pullback_of_finiteLocallyFree f)).trans ?_
  simp [pullback, Scheme.Modules.pullback_ε]

/-- The inverse tensor comparison of pullback of finite locally free sheaves is the module
comparison, transported along `pullback_obj_obj`. -/
@[simp]
theorem pullback_δ_hom (E F : FiniteLocallyFreeSheaf Y) :
    (δ (pullback f) E F).hom =
      eqToHom (pullback_obj_obj f (E ⊗ F)) ≫
        δ (Scheme.Modules.pullback f) E.obj F.obj ≫
        (eqToHom (pullback_obj_obj f E).symm ⊗ₘ eqToHom (pullback_obj_obj f F).symm) := by
  refine (ObjectProperty.lift_ι_comp_δ_hom _ _ _
    (isFiniteLocallyFree_pullback_of_finiteLocallyFree f) E F).trans ?_
  unfold pullback
  simp only [ObjectProperty.lift_obj_obj, Functor.comp_obj, ObjectProperty.ι_obj,
    ObjectProperty.tensorObj_obj, eqToHom_refl, MonoidalCategory.tensorHom_id,
    MonoidalCategory.id_whiskerRight, Category.comp_id]
  -- This cast is the identity after reducing the lifted pullback of the tensor product.
  erw [eqToHom_refl, Category.id_comp]

/-- The inverse unit comparison of pullback of finite locally free sheaves is
`Scheme.Modules.pullbackObjUnitIso`. -/
@[simp]
theorem pullback_η_hom :
    (η (pullback f)).hom =
      eqToHom (pullback_obj_obj f (𝟙_ _)) ≫ (Scheme.Modules.pullbackObjUnitIso f).hom := by
  refine (ObjectProperty.lift_ι_comp_η_hom _ _ _
    (isFiniteLocallyFree_pullback_of_finiteLocallyFree f)).trans ?_
  -- The underlying unit of the full subcategory is the ambient unit, so this cast is
  -- definitionally an identity on its pullback.
  erw [eqToHom_refl, Category.id_comp]
  exact Scheme.Modules.pullback_η f

end Monoidal

end FiniteLocallyFreeSheaf

/-- Every invertible `𝒪_X`-module is finite locally free. -/
theorem _root_.AlgebraicGeometry.Scheme.isInvertible_le_isFiniteLocallyFree :
    SheafOfModules.isInvertible X ≤ Scheme.Modules.isFiniteLocallyFree X := by
  intro M hM
  have : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) M := hM
  exact ⟨TauCeti.SheafOfModules.IsInvertible.isLocallyFree M,
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := M)⟩

/-- The fully faithful inclusion of invertible sheaves into finite locally free sheaves. -/
abbrev InvertibleSheaf.toFiniteLocallyFree : InvertibleSheaf X ⥤ FiniteLocallyFreeSheaf X :=
  ObjectProperty.ιOfLE X.isInvertible_le_isFiniteLocallyFree

instance : (InvertibleSheaf.toFiniteLocallyFree X).Full :=
  ObjectProperty.full_ιOfLE _

instance : (InvertibleSheaf.toFiniteLocallyFree X).Faithful :=
  ObjectProperty.faithful_ιOfLE _

/-- Forgetting invertibility preserves the underlying module map. -/
@[simp]
theorem InvertibleSheaf.toFiniteLocallyFree_map_hom {L M : InvertibleSheaf X} (φ : L ⟶ M) :
    ((InvertibleSheaf.toFiniteLocallyFree X).map φ).hom = φ.hom := by
  simp [InvertibleSheaf.toFiniteLocallyFree, ObjectProperty.ιOfLE_map]

/-- The trivial invertible sheaf, as a finite locally free sheaf, is the free sheaf on `PUnit`. -/
def InvertibleSheaf.trivialIsoFree :
    (InvertibleSheaf.toFiniteLocallyFree X).obj (InvertibleSheaf.trivial X) ≅
      FiniteLocallyFreeSheaf.free X PUnit :=
  ObjectProperty.isoMk _ (eqToIso ((InvertibleSheaf.trivial_obj X).trans
    (FiniteLocallyFreeSheaf.free_obj X PUnit).symm))

end

end AlgebraicGeometry

end TauCeti
