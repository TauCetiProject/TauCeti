/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Dual
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Subcategory

/-!
# The monoidal category of quasicoherent sheaves

For a scheme `X`, `QuasicoherentSheaf X` is the full subcategory of `X.Modules` on the
quasicoherent sheaves. It inherits the symmetric monoidal structure of `X.Modules`.

Finite free sheaves give the basic dualizable objects in the quasicoherent category. The free
sheaf on a finite type is self-dual there, with evaluation and coevaluation inherited from the
corresponding exact pairing in `X.Modules`.

Quasi-coherence is stable under pullback along an arbitrary morphism of schemes, so pullback of
modules restricts to quasicoherent sheaves.

Pullback of quasicoherent sheaves is compatible with identities and composition. In particular,
an isomorphism of schemes induces an equivalence of their quasicoherent-sheaf categories.

## Main declarations

* `TauCeti.AlgebraicGeometry.QuasicoherentSheaf X`: quasicoherent sheaves on `X`;
* `TauCeti.AlgebraicGeometry.QuasicoherentSheaf.toModules X`: the fully faithful, additive,
  strong symmetric monoidal inclusion of the quasicoherent sheaves on `X` into `X.Modules`;
* `TauCeti.AlgebraicGeometry.QuasicoherentSheaf.free`: the finite free quasicoherent sheaf;
* `TauCeti.AlgebraicGeometry.QuasicoherentSheaf.exactPairingFree`: finite free quasicoherent
  sheaves are self-dual;
* `TauCeti.AlgebraicGeometry.QuasicoherentSheaf.pullback f`: the pullback of quasicoherent
  sheaves along a morphism of schemes `f`, an additive functor which commutes with the inclusion
  into all modules (`TauCeti.AlgebraicGeometry.QuasicoherentSheaf.pullbackCompιIso`).
-/

-- The pullback comparisons follow the full-subcategory construction in
-- `TauCeti/AlgebraicGeometry/VectorBundle/Functoriality.lean`, which in turn follows
-- `TauCeti/AlgebraicGeometry/LineBundle/Functoriality.lean`.
-- The inclusion `toModules` follows `FinitelyPresentedSheaf.toModules` in
-- `TauCeti/AlgebraicGeometry/FinitelyPresentedSheaf/Basic.lean`.

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable (X : Scheme.{u})

attribute [local instance] monoidalCategorySheafOfModules

/-- The symmetry of `X.Modules`, stated for the unfolded type `SheafOfModules X.ringCatSheaf`,
which typeclass search does not see through the definition of `Scheme.Modules`. -/
local instance symmetricCategorySheafOfModules : SymmetricCategory
    (_root_.SheafOfModules X.ringCatSheaf) :=
  _root_.AlgebraicGeometry.Scheme.Modules.instSymmetricCategory X

/-- Quasi-coherence is a monoidal property of `SheafOfModules X.ringCatSheaf`, stated for that
unfolded type rather than for `X.Modules`. -/
local instance isMonoidalIsQuasicoherent : ObjectProperty.IsMonoidal
    (_root_.SheafOfModules.isQuasicoherent X.ringCatSheaf) :=
  _root_.AlgebraicGeometry.Scheme.Modules.isMonoidal_isQuasicoherent X

/-- The full category of quasicoherent sheaves of modules on a scheme. -/
abbrev QuasicoherentSheaf : Type _ :=
  (_root_.SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory

/-- The symmetric monoidal structure on quasicoherent sheaves inherited from `X.Modules`. -/
instance : MonoidalCategory (QuasicoherentSheaf X) :=
  @ObjectProperty.fullMonoidalSubcategory X.Modules _
    (_root_.AlgebraicGeometry.Scheme.Modules.instMonoidalCategory X)
    (_root_.SheafOfModules.isQuasicoherent X.ringCatSheaf)
    (_root_.AlgebraicGeometry.Scheme.Modules.isMonoidal_isQuasicoherent X)

/-- The symmetry on quasicoherent sheaves inherited from `X.Modules`. -/
instance : SymmetricCategory (QuasicoherentSheaf X) :=
  ObjectProperty.fullSymmetricSubcategory _

namespace QuasicoherentSheaf

/-- The inclusion of the quasicoherent sheaves on a scheme `X` into the category `X.Modules` of all
sheaves of modules on `X`. It is the inclusion `ObjectProperty.ι` of the full subcategory, but with
target `X.Modules` in place of `SheafOfModules X.ringCatSheaf`. Typeclass search does not identify
these two categories. For example, it finds that `toModules X` followed by pullback of modules is
additive, but not that `ObjectProperty.ι` followed by pullback of modules is. -/
-- Exposed because the statement of `toModules_map` typechecks only if `(toModules X).obj E` unfolds
-- to `E.obj`.
-- Implicit-reducible, like `ObjectProperty.ι`, so that `simp` and instance search match the
-- implicit arguments `(toModules X).obj E` and `E.obj`, for example in the tensor comparisons of
-- pullback.
@[expose, implicit_reducible]
def toModules : QuasicoherentSheaf X ⥤ X.Modules :=
  (_root_.SheafOfModules.isQuasicoherent X.ringCatSheaf).ι

-- As for `FinitelyPresentedSheaf.toModules`, the next two lemmas are not simp lemmas: their
-- right-hand sides live in `SheafOfModules X.ringCatSheaf`, and simp lemmas about `X.Modules` do
-- not apply to them.
/-- The value of `toModules` on an object is the underlying sheaf. -/
lemma toModules_obj (E : QuasicoherentSheaf X) : (toModules X).obj E = E.obj :=
  (rfl)

/-- The value of `toModules` on a morphism is the underlying morphism of sheaves of modules. -/
lemma toModules_map {E F : QuasicoherentSheaf X} (φ : E ⟶ F) : (toModules X).map φ = φ.hom :=
  (rfl)

/-- Every morphism between the underlying modules is a morphism of quasicoherent sheaves. -/
instance : (toModules X).Full :=
  inferInstanceAs (_root_.SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.Full

/-- A morphism of quasicoherent sheaves is determined by the morphism of underlying modules. -/
instance : (toModules X).Faithful :=
  inferInstanceAs (_root_.SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.Faithful

/-- The inclusion of quasicoherent sheaves into all modules is additive. -/
instance : (toModules X).Additive :=
  inferInstanceAs (_root_.SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.Additive

/-- The inclusion of quasicoherent sheaves into all modules is strong symmetric monoidal. -/
instance : (toModules X).Braided :=
  @ObjectProperty.instBraidedFullSubcategoryι X.Modules _ _
    (_root_.SheafOfModules.isQuasicoherent X.ringCatSheaf)
    (Scheme.Modules.isMonoidal_isQuasicoherent X) _

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The unit comparison of the inclusion of quasicoherent sheaves is the identity. -/
@[simp]
lemma toModules_ε :
    ε (toModules X) = 𝟙 (𝟙_ X.Modules) :=
  (rfl)

/-- The inverse unit comparison of the inclusion of quasicoherent sheaves is the identity. -/
@[simp]
lemma toModules_η :
    η (toModules X) = 𝟙 (𝟙_ X.Modules) :=
  (rfl)

variable {X} in
/-- The tensor comparison of the inclusion of quasicoherent sheaves is the identity. -/
@[simp]
lemma toModules_μ (E F : QuasicoherentSheaf X) :
    μ (toModules X) E F = 𝟙 (E.obj ⊗ F.obj : X.Modules) :=
  (rfl)

variable {X} in
/-- The inverse tensor comparison of the inclusion of quasicoherent sheaves is the identity. -/
@[simp]
lemma toModules_δ (E F : QuasicoherentSheaf X) :
    δ (toModules X) E F = 𝟙 (E.obj ⊗ F.obj : X.Modules) :=
  (rfl)

/-- The underlying sheaf of a quasicoherent sheaf, as an object of `X.Modules`, is
quasicoherent. -/
instance (E : QuasicoherentSheaf X) : ((toModules X).obj E).IsQuasicoherent :=
  E.property

/-- The free sheaf on a finite type, as a quasicoherent sheaf.

This is an abbreviation so that instance search sees its underlying finite free sheaf and hence
the exact self-pairing on that sheaf. -/
abbrev free (I : Type u) [Finite I] : QuasicoherentSheaf X :=
  ⟨_root_.SheafOfModules.free (R := X.ringCatSheaf) I, by
    let F : _root_.SheafOfModules X.ringCatSheaf :=
      _root_.SheafOfModules.free (R := X.ringCatSheaf) I
    have : F.IsLocallyFree := inferInstance
    exact inferInstanceAs F.IsQuasicoherent⟩

@[simp]
theorem free_obj (I : Type u) [Finite I] :
    (free X I).obj = _root_.SheafOfModules.free (R := X.ringCatSheaf) I :=
  rfl

/-- The free quasicoherent sheaf on a finite type is self-dual. -/
instance exactPairingFree (I : Type u) [Finite I] :
    ExactPairing (free X I) (free X I) :=
  ObjectProperty.exactPairingFullSubcategory _ _

/-- The chosen left dual of a finite free quasicoherent sheaf is itself. -/
instance hasLeftDualFree (I : Type u) [Finite I] : HasLeftDual (free X I) where
  leftDual := free X I

/-- The chosen right dual of a finite free quasicoherent sheaf is itself. -/
instance hasRightDualFree (I : Type u) [Finite I] : HasRightDual (free X I) where
  rightDual := free X I

@[simp]
theorem leftDual_free (I : Type u) [Finite I] :
    HasLeftDual.leftDual (Y := free X I) = free X I :=
  rfl

@[simp]
theorem rightDual_free (I : Type u) [Finite I] :
    HasRightDual.rightDual (X := free X I) = free X I :=
  rfl

/-- The evaluation of the self-duality of a finite free quasicoherent sheaf is the evaluation of
the underlying finite free sheaf of modules. -/
@[simp]
theorem evaluation_free_hom (I : Type u) [Finite I] :
    (ε_ (free X I) (free X I)).hom =
      ε_ (free X I).obj (free X I).obj :=
  ObjectProperty.exactPairingFullSubcategory_evaluation_hom _ _

/-- The coevaluation of the self-duality of a finite free quasicoherent sheaf is the
coevaluation of the underlying finite free sheaf of modules. -/
@[simp]
theorem coevaluation_free_hom (I : Type u) [Finite I] :
    (η_ (free X I) (free X I)).hom =
      η_ (free X I).obj (free X I).obj :=
  ObjectProperty.exactPairingFullSubcategory_coevaluation_hom _ _

variable {X} in
/-- The pullback of quasicoherent sheaves along a morphism of schemes `f : X ⟶ Y`. -/
def pullback {Y : Scheme.{u}} (f : X ⟶ Y) :
    QuasicoherentSheaf Y ⥤ QuasicoherentSheaf X :=
  (_root_.SheafOfModules.isQuasicoherent X.ringCatSheaf).lift
    (toModules Y ⋙ Scheme.Modules.pullback f)
    fun E ↦ Scheme.Modules.isQuasicoherent_pullback f E.obj

variable {X} in
/-- Pullback of quasicoherent sheaves is the lift of pullback of modules to the full
subcategories of quasicoherent sheaves. -/
lemma pullback_def {Y : Scheme.{u}} (f : X ⟶ Y) :
    pullback f = (_root_.SheafOfModules.isQuasicoherent X.ringCatSheaf).lift
      (toModules Y ⋙ Scheme.Modules.pullback f)
      fun E ↦ Scheme.Modules.isQuasicoherent_pullback f E.obj :=
  (rfl)

variable {X} in
/-- The underlying sheaf of the pullback of a quasicoherent sheaf is its pullback as an
`𝒪_Y`-module. -/
@[simp]
lemma pullback_obj_obj {Y : Scheme.{u}} (f : X ⟶ Y) (E : QuasicoherentSheaf Y) :
    ((pullback f).obj E).obj = (Scheme.Modules.pullback f).obj E.obj :=
  (rfl)

variable {X} in
/-- Pullback acts on a morphism of quasicoherent sheaves by the underlying pullback of
modules. -/
@[simp]
lemma pullback_map_hom {Y : Scheme.{u}} (f : X ⟶ Y) {E F : QuasicoherentSheaf Y} (φ : E ⟶ F) :
    ((pullback f).map φ).hom =
      eqToHom (pullback_obj_obj f E) ≫ (Scheme.Modules.pullback f).map φ.hom ≫
        eqToHom (pullback_obj_obj f F).symm := by
  cases pullback_obj_obj f E
  cases pullback_obj_obj f F
  -- `simp` cannot remove the identities here: after `cases` the composite mixes morphisms of
  -- `X.Modules` and of `SheafOfModules X.ringCatSheaf`, which `simp` does not identify. The
  -- remaining equation is the defining equation of the lifted functor `pullback f` on morphisms.
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {X} in
/-- Naturality of transports to the pullback of quasicoherent sheaves. Let `ψ : A ⟶ B` be a
morphism of `𝒪_X`-modules which, along identifications `A = f^* E` and `B = f^* F`, is the
pullback of modules of `φ : E ⟶ F`. Then `ψ` followed by the transport of `B` to the underlying
sheaf of `(pullback f).obj F` is the transport of `A` followed by `(pullback f).map φ`. This is
the naturality square of comparisons, built from `eqToIso`, between a pullback functor on a full
subcategory of modules and `pullback f`. -/
theorem comp_eqToHom_eq_eqToHom_comp_pullback_map_hom {Y : Scheme.{u}} (f : X ⟶ Y)
    {E F : QuasicoherentSheaf Y} (φ : E ⟶ F) {A B : X.Modules}
    (hA : A = (Scheme.Modules.pullback f).obj E.obj)
    (hB : B = (Scheme.Modules.pullback f).obj F.obj) (ψ : A ⟶ B)
    (hψ : ψ = eqToHom hA ≫ (Scheme.Modules.pullback f).map φ.hom ≫ eqToHom hB.symm) :
    ψ ≫ eqToHom (hB.trans (pullback_obj_obj f F).symm) =
      eqToHom (hA.trans (pullback_obj_obj f E).symm) ≫ ((pullback f).map φ).hom := by
  subst hψ hA hB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  -- `pullback f` is the lift of module pullback, so on underlying morphisms it is module
  -- pullback by definition.
  rfl

variable {X} in
/-- The underlying module of the pullback of a quasicoherent sheaf is the pullback of its
underlying module. This is `pullback_obj_obj` for the functors `toModules`. -/
@[simp]
lemma toModules_obj_pullback_obj {Y : Scheme.{u}} (f : X ⟶ Y) (E : QuasicoherentSheaf Y) :
    (toModules X).obj ((pullback f).obj E) =
      (Scheme.Modules.pullback f).obj ((toModules Y).obj E) :=
  pullback_obj_obj f E

variable {X} in
/-- The module morphism underlying the pullback of a morphism of quasicoherent sheaves is the
pullback of the underlying module morphism, up to the identifications
`toModules_obj_pullback_obj`. -/
@[simp]
lemma toModules_map_pullback_map {Y : Scheme.{u}} (f : X ⟶ Y) {E F : QuasicoherentSheaf Y}
    (φ : E ⟶ F) :
    (toModules X).map ((pullback f).map φ) =
      eqToHom (toModules_obj_pullback_obj f E) ≫
        (Scheme.Modules.pullback f).map ((toModules Y).map φ) ≫
          eqToHom (toModules_obj_pullback_obj f F).symm :=
  pullback_map_hom f φ

variable {X} in
/-- Pullback of quasicoherent sheaves commutes with the inclusions `toModules` into all modules.
This is Mathlib's `ObjectProperty.liftCompιIso` for the lift defining `pullback f`; its components
are identities (`pullbackCompιIso_hom_app`). -/
def pullbackCompιIso {Y : Scheme.{u}} (f : X ⟶ Y) :
    pullback f ⋙ toModules X ≅ toModules Y ⋙ Scheme.Modules.pullback f :=
  ObjectProperty.liftCompιIso _ _ _

variable {X} in
/-- The components of `pullbackCompιIso` are the identity, as `eqToHom`. -/
@[simp]
lemma pullbackCompιIso_hom_app {Y : Scheme.{u}} (f : X ⟶ Y) (E : QuasicoherentSheaf Y) :
    (pullbackCompιIso f).hom.app E = eqToHom (toModules_obj_pullback_obj f E) :=
  (rfl)

variable {X} in
/-- The components of the inverse of `pullbackCompιIso` are the identity, as `eqToHom`. -/
@[simp]
lemma pullbackCompιIso_inv_app {Y : Scheme.{u}} (f : X ⟶ Y) (E : QuasicoherentSheaf Y) :
    (pullbackCompιIso f).inv.app E = eqToHom (toModules_obj_pullback_obj f E).symm :=
  (rfl)

variable {X} in
/-- Pullback of quasicoherent sheaves along a morphism of schemes is an additive functor. -/
instance pullback_additive {Y : Scheme.{u}} (f : X ⟶ Y) : (pullback f).Additive :=
  have : (pullback f ⋙ toModules X).Additive :=
    Functor.additive_of_iso (pullbackCompιIso f).symm
  Functor.additive_of_comp_faithful _ (toModules X)

/-- Pullback of quasi-coherent modules along the identity is naturally the identity. -/
noncomputable def pullbackId (X : Scheme.{u}) :
    pullback (𝟙 X) ≅ 𝟭 (QuasicoherentSheaf X) :=
  NatIso.ofComponents (fun E => ObjectProperty.isoMk _
    ((eqToIso (pullback_obj_obj (𝟙 X) E)) ≪≫
      (Scheme.Modules.pullbackId X).app E.obj)) (by
    intro E F φ
    apply ObjectProperty.hom_ext
    -- The full-subcategory lift and its underlying module functor are definitionally equal
    -- on morphisms, so this reduces naturality to Mathlib's module comparison.
    change (Scheme.Modules.pullback (𝟙 X)).map φ.hom ≫
        (Scheme.Modules.pullbackId X).hom.app F.obj =
      (Scheme.Modules.pullbackId X).hom.app E.obj ≫ (𝟭 X.Modules).map φ.hom
    exact (Scheme.Modules.pullbackId X).hom.naturality φ.hom)

/-- The identity comparison is Mathlib's comparison on underlying modules. -/
@[simp]
theorem pullbackId_hom_app_hom (X : Scheme.{u}) (E : QuasicoherentSheaf X) :
    ((pullbackId X).hom.app E).hom =
      eqToHom (pullback_obj_obj (𝟙 X) E) ≫
        (Scheme.Modules.pullbackId X).hom.app E.obj := by
  rfl

/-- The inverse identity comparison is Mathlib's inverse on underlying modules. -/
@[simp]
theorem pullbackId_inv_app_hom (X : Scheme.{u}) (E : QuasicoherentSheaf X) :
    ((pullbackId X).inv.app E).hom =
      (Scheme.Modules.pullbackId X).inv.app E.obj ≫
        eqToHom (pullback_obj_obj (𝟙 X) E).symm := by
  rfl

/-- The underlying module of a composite restricted pullback is the composite module
pullback. -/
theorem pullbackComp_obj_obj {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (E : QuasicoherentSheaf Z) :
    ((pullback g ⋙ pullback f).obj E).obj =
      (Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback f).obj E.obj :=
  (pullback_obj_obj f ((pullback g).obj E)).trans
    (congrArg (Scheme.Modules.pullback f).obj (pullback_obj_obj g E))

/-- Pullback of quasi-coherent modules respects composition. -/
noncomputable def pullbackComp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullback g ⋙ pullback f ≅ pullback (f ≫ g) :=
  NatIso.ofComponents (fun E => ObjectProperty.isoMk _
    ((eqToIso (pullbackComp_obj_obj f g E)) ≪≫
      (Scheme.Modules.pullbackComp f g).app E.obj ≪≫
      eqToIso (pullback_obj_obj (f ≫ g) E).symm)) (by
    intro E F φ
    apply ObjectProperty.hom_ext
    -- Unfolding the full-subcategory lift on morphisms leaves the naturality square for
    -- Mathlib's comparison of the underlying module pullbacks.
    change (Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback f).map φ.hom ≫
        (Scheme.Modules.pullbackComp f g).hom.app F.obj =
      (Scheme.Modules.pullbackComp f g).hom.app E.obj ≫
        (Scheme.Modules.pullback (f ≫ g)).map φ.hom
    exact (Scheme.Modules.pullbackComp f g).hom.naturality φ.hom)

/-- The composition comparison is Mathlib's comparison on underlying modules. -/
@[simp]
theorem pullbackComp_hom_app_hom {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (E : QuasicoherentSheaf Z) :
    ((pullbackComp f g).hom.app E).hom =
      eqToHom (pullbackComp_obj_obj f g E) ≫
        (Scheme.Modules.pullbackComp f g).hom.app E.obj ≫
        eqToHom (pullback_obj_obj (f ≫ g) E).symm := by
  rfl

/-- The inverse composition comparison is Mathlib's inverse on underlying modules. -/
@[simp]
theorem pullbackComp_inv_app_hom {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (E : QuasicoherentSheaf Z) :
    ((pullbackComp f g).inv.app E).hom =
      eqToHom (pullback_obj_obj (f ≫ g) E) ≫
        (Scheme.Modules.pullbackComp f g).inv.app E.obj ≫
        eqToHom (pullbackComp_obj_obj f g E).symm := by
  rfl

/-- An isomorphism of schemes induces an equivalence of quasi-coherent modules. -/
noncomputable def equivOfIso {X Y : Scheme.{u}} (e : X ≅ Y) :
    QuasicoherentSheaf Y ≌ QuasicoherentSheaf X := by
  let F := pullback e.hom
  let G := pullback e.inv
  have hFG : F ⋙ G ≅ 𝟭 (QuasicoherentSheaf Y) := by
    let h := pullbackComp e.inv e.hom
    rw [e.inv_hom_id] at h
    exact h ≪≫ pullbackId Y
  have hGF : G ⋙ F ≅ 𝟭 (QuasicoherentSheaf X) := by
    let h := pullbackComp e.hom e.inv
    rw [e.hom_inv_id] at h
    exact h ≪≫ pullbackId X
  exact CategoryTheory.Equivalence.mk F G hFG.symm hGF

/-- The forward functor of the equivalence induced by a scheme isomorphism is pullback. -/
@[simp]
theorem equivOfIso_functor {X Y : Scheme.{u}} (e : X ≅ Y) :
    (equivOfIso e).functor = pullback e.hom := by
  simp only [equivOfIso, CategoryTheory.Equivalence.mk]

/-- The inverse functor of the equivalence induced by a scheme isomorphism is pullback. -/
@[simp]
theorem equivOfIso_inverse {X Y : Scheme.{u}} (e : X ≅ Y) :
    (equivOfIso e).inverse = pullback e.inv := by
  simp only [equivOfIso, CategoryTheory.Equivalence.mk]

end QuasicoherentSheaf

end


end AlgebraicGeometry

end TauCeti
