/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.CategoryTheory.Sites.Abelian
public import TauCeti.Algebra.Category.Grp.ForgetCorepresentable
public import TauCeti.Algebra.Category.Grp.Limits
public import TauCeti.CategoryTheory.Sites.EpiMono
public import TauCeti.CategoryTheory.Sites.Units

/-!
# Abelian sheaves as sheaves of groups

An abelian sheaf on a site `(C, J)` is in particular a sheaf of groups, with its sections written
multiplicatively. This file defines the resulting functor `abelianSheafToGrpSheaf J` and compares
sections, restriction maps, kernels and pushforwards on the two sides. It concerns coefficient
sheaves only; torsors under abelian sheaves are in
`TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Basic`.

## Main declarations

* `CategoryTheory.abelianSheafToGrpSheaf J`: an abelian sheaf as a sheaf of groups, with
  `CategoryTheory.abelianSheafToGrpSheafObjEquiv` identifying its sections, and
  `CategoryTheory.abelianSheafToGrpSheafPushforwardIso` and
  `CategoryTheory.abelianSheafToGrpSheafUliftIso` commuting it with pushforward and universe lifts.
* `CategoryTheory.abelianSheafToGrpSheafPushforwardMap`: presents a morphism out of a pushed-forward
  abelian sheaf multiplicatively, with a section formula `abelianSheafToGrpSheafPushforwardMap_app`.
* `CategoryTheory.Sheaf.constIntHomMulEquivSections F`: morphisms from the constant integer
  presheaf to `F` are its global sections.
* `CategoryTheory.Sheaf.unitsGrpSheaf R`: the units of a sheaf of commutative rings as a sheaf of
  groups, with `CategoryTheory.Sheaf.unitsGrpSheafObjEquiv` identifying its sections.
* `CategoryTheory.ShortComplex.Exact.abelianSheafToGrpSheaf_range_eq_ker`: a monic exact
  sequence of abelian sheaves is exact on sections, written multiplicatively.
-/

public noncomputable section

open CategoryTheory Opposite

universe w w' v v' u u'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- An abelian sheaf, viewed as a sheaf of groups: its sections are written multiplicatively. -/
-- Exposed so that torsors on slice sites retain the same coefficient type when
-- multiplicative presentation is performed before or after restriction.
@[expose] def abelianSheafToGrpSheaf : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf J GrpCat.{w} :=
  sheafCompose J (forget₂ AddCommGrpCat AddGrpCat) ⋙
    sheafCompose J groupAddGroupEquivalence.inverse

variable {J}

/-- The sections of the sheaf of groups underlying an abelian sheaf `F` are the sections of `F`,
written multiplicatively. -/
@[expose] def abelianSheafToGrpSheafObjEquiv (F : Sheaf J AddCommGrpCat.{w}) (U : Cᵒᵖ) :
    Multiplicative (F.obj.obj U) ≃* ((abelianSheafToGrpSheaf J).obj F).obj.obj U :=
  MulEquiv.refl _

/-- The sections of the group sheaf underlying an abelian sheaf form a commutative group. -/
instance abelianSheafToGrpSheafObjCommGroup (F : Sheaf J AddCommGrpCat.{w}) (U : Cᵒᵖ) :
    CommGroup (((abelianSheafToGrpSheaf J).obj F).obj.obj U) where
  mul_comm a b := by
    apply (abelianSheafToGrpSheafObjEquiv F U).symm.injective
    simp only [map_mul, mul_comm]

/-- The restriction maps of the sheaf of groups underlying an abelian sheaf are those of the
abelian sheaf. -/
@[simp]
lemma abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv (F : Sheaf J AddCommGrpCat.{w})
    {U V : Cᵒᵖ} (f : U ⟶ V) (a : Multiplicative (F.obj.obj U)) :
    ((abelianSheafToGrpSheaf J).obj F).obj.map f (abelianSheafToGrpSheafObjEquiv F U a) =
      abelianSheafToGrpSheafObjEquiv F V (.ofAdd (F.obj.map f a.toAdd)) :=
  (rfl)

/-- A morphism of abelian sheaves acts on the sections of the underlying sheaves of groups as on
the sections of the abelian sheaves. -/
@[simp]
lemma abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv
    {F G : Sheaf J AddCommGrpCat.{w}} (φ : F ⟶ G) (U : Cᵒᵖ) (a : Multiplicative (F.obj.obj U)) :
    ((abelianSheafToGrpSheaf J).map φ).hom.app U (abelianSheafToGrpSheafObjEquiv F U a) =
      abelianSheafToGrpSheafObjEquiv G U (.ofAdd (φ.hom.app U a.toAdd)) :=
  (rfl)

/-- A monomorphism of abelian sheaves is injective on the sections of the underlying sheaves of
groups. -/
lemma injective_abelianSheafToGrpSheaf_map_hom_app
    {F G : Sheaf J AddCommGrpCat.{w}} (φ : F ⟶ G) [Mono φ] (U : Cᵒᵖ) :
    Function.Injective (((abelianSheafToGrpSheaf J).map φ).hom.app U) :=
  Sheaf.injective_app_of_mono φ U

/-- A locally surjective morphism of abelian sheaves is locally surjective as a morphism of sheaves
of groups: local surjectivity only involves the underlying sets of sections. -/
instance isLocallySurjective_abelianSheafToGrpSheaf_map {F G : Sheaf J AddCommGrpCat.{w}}
    (φ : F ⟶ G) [Sheaf.IsLocallySurjective φ] :
    Sheaf.IsLocallySurjective ((abelianSheafToGrpSheaf J).map φ) :=
  ⟨fun s ↦ Presheaf.imageSieve_mem J φ.hom s⟩

/-- Forgetting the addition on an abelian sheaf agrees with forgetting its multiplicative
underlying group sheaf. The comparison sends `a` to its multiplicative presentation. -/
def abelianSheafToGrpSheafForgetIso (F : Sheaf J AddCommGrpCat.{w}) :
    (sheafCompose J (forget AddCommGrpCat.{w})).obj F ≅
      (sheafCompose J (forget GrpCat.{w})).obj ((abelianSheafToGrpSheaf J).obj F) :=
  (fullyFaithfulSheafToPresheaf J (Type w)).preimageIso
    (NatIso.ofComponents (fun U ↦
      ((Multiplicative.ofAdd : _ ≃ Multiplicative _).trans
        (abelianSheafToGrpSheafObjEquiv F U).toEquiv).toIso)
      (fun f ↦ by
        ext a
        exact (abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv F f (.ofAdd a)).symm))

/-- The forward comparison writes a section multiplicatively. -/
lemma abelianSheafToGrpSheafForgetIso_hom_app (F : Sheaf J AddCommGrpCat.{w})
    (U : Cᵒᵖ) (a : F.obj.obj U) :
    (abelianSheafToGrpSheafForgetIso F).hom.hom.app U a =
      abelianSheafToGrpSheafObjEquiv F U (.ofAdd a) := (rfl)

/-- The inverse comparison returns the additive section underlying a multiplicative section. -/
lemma abelianSheafToGrpSheafForgetIso_inv_app (F : Sheaf J AddCommGrpCat.{w})
    (U : Cᵒᵖ) (a : ((abelianSheafToGrpSheaf J).obj F).obj.obj U) :
    (abelianSheafToGrpSheafForgetIso F).inv.hom.app U a =
      ((abelianSheafToGrpSheafObjEquiv F U).symm a).toAdd := (rfl)

section Pushforward

variable {D : Type u'} [Category.{v'} D] (J) (K : GrothendieckTopology D) (F : C ⥤ D)
  [F.IsContinuous J K]

/-- Viewing abelian sheaves as sheaves of groups commutes with pushforward along a continuous
functor. Use `abelianSheafToGrpSheafPushforwardIso_hom_app_hom_app` to compute it. -/
def abelianSheafToGrpSheafPushforwardIso :
    F.sheafPushforwardContinuous AddCommGrpCat.{w} J K ⋙ abelianSheafToGrpSheaf J ≅
      abelianSheafToGrpSheaf K ⋙ F.sheafPushforwardContinuous GrpCat.{w} J K :=
  Iso.refl _

/-- The isomorphism `abelianSheafToGrpSheafPushforwardIso` is the identity on sections. -/
lemma abelianSheafToGrpSheafPushforwardIso_hom_app_hom_app (G : Sheaf K AddCommGrpCat.{w})
    (U : Cᵒᵖ) (a : Multiplicative (G.obj.obj (F.op.obj U))) :
    (((abelianSheafToGrpSheafPushforwardIso J K F).hom.app G).hom.app U).hom
        (abelianSheafToGrpSheafObjEquiv ((F.sheafPushforwardContinuous _ J K).obj G) U a) =
      abelianSheafToGrpSheafObjEquiv G (F.op.obj U) a :=
  (rfl)

/-- The inverse pushforward comparison is the identity on sections. -/
lemma abelianSheafToGrpSheafPushforwardIso_inv_app_hom_app (G : Sheaf K AddCommGrpCat.{w})
    (U : Cᵒᵖ) (a : Multiplicative (G.obj.obj (F.op.obj U))) :
    (((abelianSheafToGrpSheafPushforwardIso J K F).inv.app G).hom.app U).hom
        (abelianSheafToGrpSheafObjEquiv G (F.op.obj U) a) =
      abelianSheafToGrpSheafObjEquiv ((F.sheafPushforwardContinuous _ J K).obj G) U a :=
  (rfl)

/-- A morphism out of a pushed-forward abelian sheaf, expressed in multiplicative notation. -/
def abelianSheafToGrpSheafPushforwardMap
    {G : Sheaf K AddCommGrpCat.{w}} {H : Sheaf J AddCommGrpCat.{w}}
    (φ : (F.sheafPushforwardContinuous _ J K).obj G ⟶ H) :
    (F.sheafPushforwardContinuous _ J K).obj ((abelianSheafToGrpSheaf K).obj G) ⟶
      (abelianSheafToGrpSheaf J).obj H :=
  (abelianSheafToGrpSheafPushforwardIso J K F).inv.app G ≫ (abelianSheafToGrpSheaf J).map φ

/-- The multiplicative map is transport by the inverse pushforward comparison followed by the
original map in multiplicative notation. -/
theorem abelianSheafToGrpSheafPushforwardMap_def
    {G : Sheaf K AddCommGrpCat.{w}} {H : Sheaf J AddCommGrpCat.{w}}
    (φ : (F.sheafPushforwardContinuous _ J K).obj G ⟶ H) :
    abelianSheafToGrpSheafPushforwardMap J K F φ =
      (abelianSheafToGrpSheafPushforwardIso J K F).inv.app G ≫ (abelianSheafToGrpSheaf J).map φ :=
  (rfl)

/-- A map out of a pushed-forward abelian sheaf, written multiplicatively, applies the original
map to the underlying additive section. -/
@[simp]
theorem abelianSheafToGrpSheafPushforwardMap_app
    {G : Sheaf K AddCommGrpCat.{w}} {H : Sheaf J AddCommGrpCat.{w}}
    (φ : (F.sheafPushforwardContinuous _ J K).obj G ⟶ H)
    (U : Cᵒᵖ) (a : G.obj.obj (F.op.obj U)) :
    dsimp% only [sheafCompose_obj_obj, Functor.comp_obj]
      ((abelianSheafToGrpSheafPushforwardMap J K F φ).hom.app U).hom
        (abelianSheafToGrpSheafObjEquiv G (Opposite.op (F.obj U.unop)) (.ofAdd a)) =
      abelianSheafToGrpSheafObjEquiv H U (.ofAdd (φ.hom.app U a)) := by
  rw [abelianSheafToGrpSheafPushforwardMap, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app]
  let E := (abelianSheafToGrpSheafPushforwardIso J K F).app G
  let m := ((abelianSheafToGrpSheaf J).map φ).hom.app U
  let c := abelianSheafToGrpSheafObjEquiv G (F.op.obj U) (.ofAdd a)
  -- The pushforward section type unfolds at default transparency in the composite.
  calc
    (E.inv.hom.app U ≫ m) c = m (E.inv.hom.app U c) := GrpCat.comp_apply _ _ _
    _ = m (abelianSheafToGrpSheafObjEquiv ((F.sheafPushforwardContinuous _ J K).obj G)
        U (.ofAdd a)) :=
      congrArg m (abelianSheafToGrpSheafPushforwardIso_inv_app_hom_app J K F G U (.ofAdd a))
    _ = _ := abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv φ U (.ofAdd a)

end Pushforward

section Ulift

private def abelianSheafToGrpSheafUliftObjEquiv (F : Sheaf J AddCommGrpCat.{w}) (U : Cᵒᵖ) :
    ((sheafCompose J GrpCat.uliftFunctor.{w', w}).obj
      ((abelianSheafToGrpSheaf J).obj F)).obj.obj U ≃*
    ((abelianSheafToGrpSheaf J).obj
      ((sheafCompose J AddCommGrpCat.uliftFunctor.{w', w}).obj F)).obj.obj U :=
  MulEquiv.ulift.trans ((abelianSheafToGrpSheafObjEquiv F U).symm.trans
    (AddEquiv.ulift.symm.toMultiplicative.trans
      (abelianSheafToGrpSheafObjEquiv
        ((sheafCompose J AddCommGrpCat.uliftFunctor.{w', w}).obj F) U)))

private lemma abelianSheafToGrpSheafUliftObjEquiv_apply (F : Sheaf J AddCommGrpCat.{w})
    (U : Cᵒᵖ) (a : Multiplicative (F.obj.obj U)) :
    abelianSheafToGrpSheafUliftObjEquiv.{_, w', _, _} F U
      (ULift.up (abelianSheafToGrpSheafObjEquiv F U a)) =
        abelianSheafToGrpSheafObjEquiv
          ((sheafCompose J AddCommGrpCat.uliftFunctor.{w', w}).obj F) U
          (.ofAdd (ULift.up a.toAdd)) := by
  simp only [abelianSheafToGrpSheafUliftObjEquiv]
  -- The first equivalence forgets the outer universe lift.
  change abelianSheafToGrpSheafObjEquiv
    ((sheafCompose J AddCommGrpCat.uliftFunctor.{w', w}).obj F) U
    ((AddEquiv.ulift.symm.toMultiplicative)
      ((abelianSheafToGrpSheafObjEquiv F U).symm (abelianSheafToGrpSheafObjEquiv F U a))) = _
  rw [MulEquiv.symm_apply_apply]
  -- Lifting the additive section and then tagging it multiplicatively is the remaining map.
  rfl

private lemma abelianSheafToGrpSheafUliftObjEquiv_naturality
    (F : Sheaf J AddCommGrpCat.{w}) {U V : Cᵒᵖ} (f : U ⟶ V) :
    ((sheafCompose J GrpCat.uliftFunctor.{w', w}).obj
      ((abelianSheafToGrpSheaf J).obj F)).obj.map f ≫
        (abelianSheafToGrpSheafUliftObjEquiv F V).toGrpIso.hom =
      (abelianSheafToGrpSheafUliftObjEquiv F U).toGrpIso.hom ≫
        ((abelianSheafToGrpSheaf J).obj
          ((sheafCompose J AddCommGrpCat.uliftFunctor.{w', w}).obj F)).obj.map f := by
  ext ⟨a⟩
  obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv F _).surjective a
  -- The lifted restriction applies the original restriction inside `ULift.up`, and
  -- the group isomorphism acts by its defining equivalence.
  change abelianSheafToGrpSheafUliftObjEquiv.{_, w', _, _} F V
    (ULift.up (((abelianSheafToGrpSheaf J).obj F).obj.map f
      (abelianSheafToGrpSheafObjEquiv F U a))) =
        ((abelianSheafToGrpSheaf J).obj
          ((sheafCompose J AddCommGrpCat.uliftFunctor.{w', w}).obj F)).obj.map f
          (abelianSheafToGrpSheafUliftObjEquiv.{_, w', _, _} F U
            (ULift.up (abelianSheafToGrpSheafObjEquiv F U a)))
  rw [abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv,
    abelianSheafToGrpSheafUliftObjEquiv_apply, abelianSheafToGrpSheafUliftObjEquiv_apply,
    abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv]
  -- The lifted additive restriction sends `ULift.up x` to `ULift.up (F.obj.map f x)`.
  rfl

private def abelianSheafToGrpSheafUliftIsoApp (F : Sheaf J AddCommGrpCat.{w}) :
    (sheafCompose J GrpCat.uliftFunctor.{w', w}).obj ((abelianSheafToGrpSheaf J).obj F) ≅
      (abelianSheafToGrpSheaf J).obj ((sheafCompose J AddCommGrpCat.uliftFunctor.{w', w}).obj F) :=
  (fullyFaithfulSheafToPresheaf J _).preimageIso
    (NatIso.ofComponents (fun U ↦ (abelianSheafToGrpSheafUliftObjEquiv F U).toGrpIso)
      (abelianSheafToGrpSheafUliftObjEquiv_naturality F))

/-- Lifting the coefficients of an abelian sheaf commutes with writing its group law
multiplicatively. -/
def abelianSheafToGrpSheafUliftIso (J : GrothendieckTopology C) :
    abelianSheafToGrpSheaf J ⋙ sheafCompose J GrpCat.uliftFunctor.{w', w} ≅
      sheafCompose J AddCommGrpCat.uliftFunctor.{w', w} ⋙ abelianSheafToGrpSheaf J :=
  NatIso.ofComponents (fun F ↦ abelianSheafToGrpSheafUliftIsoApp F) (fun φ ↦ by
    ext U ⟨a⟩
    obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv _ U).surjective a
    -- The preimage isomorphism has the same section maps as the presheaf isomorphism.
    -- Both composites apply φ to the original additive section and then lift it.
    rfl)

/-- The comparison sends a lifted multiplicative section to the multiplicative presentation
of the same lifted section. -/
@[simp]
lemma abelianSheafToGrpSheafUliftIso_hom_app_hom_app (F : Sheaf J AddCommGrpCat.{w})
    (U : Cᵒᵖ) (a : Multiplicative (F.obj.obj U)) :
    -- Use the normal form of the section map's source and target for simp matching.
    (show GrpCat.uliftFunctor.{w', w}.obj (((abelianSheafToGrpSheaf J).obj F).obj.obj U) →*
      ((abelianSheafToGrpSheaf J).obj
        ((sheafCompose J AddCommGrpCat.uliftFunctor.{w', w}).obj F)).obj.obj U from
      (((abelianSheafToGrpSheafUliftIso.{_, w', _, _} J).hom.app F).hom.app U).hom)
        (ULift.up (abelianSheafToGrpSheafObjEquiv F U a)) =
      abelianSheafToGrpSheafObjEquiv
        ((sheafCompose J AddCommGrpCat.uliftFunctor.{w', w}).obj F) U (.ofAdd (ULift.up a.toAdd)) :=
  -- The preimage isomorphism has the section maps of the defining presheaf isomorphism.
  abelianSheafToGrpSheafUliftObjEquiv_apply F U a

/-- The inverse comparison recovers the lifted section of the original underlying group. -/
@[simp]
lemma abelianSheafToGrpSheafUliftIso_inv_app_hom_app (F : Sheaf J AddCommGrpCat.{w})
    (U : Cᵒᵖ) (a : Multiplicative (F.obj.obj U)) :
    -- Use the normal form of the section map's source and target for simp matching.
    (show ((abelianSheafToGrpSheaf J).obj
      ((sheafCompose J AddCommGrpCat.uliftFunctor.{w', w}).obj F)).obj.obj U →*
      GrpCat.uliftFunctor.{w', w}.obj (((abelianSheafToGrpSheaf J).obj F).obj.obj U) from
      (((abelianSheafToGrpSheafUliftIso.{_, w', _, _} J).inv.app F).hom.app U).hom)
        -- The equivalence's domain must likewise use the pointwise lifted object.
        ((show Multiplicative (AddCommGrpCat.uliftFunctor.{w', w}.obj (F.obj.obj U)) ≃*
          ((abelianSheafToGrpSheaf J).obj
            ((sheafCompose J AddCommGrpCat.uliftFunctor.{w', w}).obj F)).obj.obj U from
          abelianSheafToGrpSheafObjEquiv
            ((sheafCompose J AddCommGrpCat.uliftFunctor.{w', w}).obj F) U)
          (.ofAdd (ULift.up a.toAdd))) =
      ULift.up (abelianSheafToGrpSheafObjEquiv F U a) :=
  -- The inverse section map is the inverse of the defining equivalence.
  (abelianSheafToGrpSheafUliftObjEquiv.{_, w', _, _} F U).symm_apply_eq.mpr
    (abelianSheafToGrpSheafUliftObjEquiv_apply F U a)

end Ulift

namespace Sheaf

/-- Inverting the group equivalence and passing to the additive group commutes with restriction. -/
lemma map_abelianSheafToGrpSheafObjEquiv_symm_toAdd (F : Sheaf J AddCommGrpCat.{w})
    {U V : Cᵒᵖ} (f : U ⟶ V)
    (g : ((abelianSheafToGrpSheaf J).obj F).obj.obj U) :
    F.obj.map f ((abelianSheafToGrpSheafObjEquiv F U).symm g).toAdd =
      ((abelianSheafToGrpSheafObjEquiv F V).symm
        (((abelianSheafToGrpSheaf J).obj F).obj.map f g)).toAdd := by
  have h := abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv F f
    ((abelianSheafToGrpSheafObjEquiv F U).symm g)
  rw [MulEquiv.apply_symm_apply] at h
  rw [h, MulEquiv.symm_apply_apply, toAdd_ofAdd]

/-- A global section of the sheaf of groups underlying an abelian sheaf `F` is compatible with the
restriction maps of `F`. -/
private lemma map_toAdd_symm_sections (F : Sheaf J AddCommGrpCat.{w})
    (s : (((abelianSheafToGrpSheaf J).obj F).obj ⋙ forget GrpCat).sections) {U V : Cᵒᵖ}
    (f : U ⟶ V) :
    F.obj.map f ((abelianSheafToGrpSheafObjEquiv F U).symm (s.val U)).toAdd =
      ((abelianSheafToGrpSheafObjEquiv F V).symm (s.val V)).toAdd := by
  rw [map_abelianSheafToGrpSheafObjEquiv_symm_toAdd]
  exact congrArg (fun g ↦ ((abelianSheafToGrpSheafObjEquiv F V).symm g).toAdd) (s.property f)

/-- Morphisms from the constant presheaf `ℤ` to an abelian sheaf `F` are the global sections of
`F`, through the image of `1`. -/
def constIntHomMulEquivSections (F : Sheaf J AddCommGrpCat.{w}) :
    Multiplicative ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift ℤ)) ⟶ F.obj) ≃*
      (((abelianSheafToGrpSheaf J).obj F).obj ⋙ forget GrpCat).sections where
  toEquiv := Multiplicative.toAdd.trans
    { toFun ψ := ⟨fun U ↦ abelianSheafToGrpSheafObjEquiv F U (.ofAdd (ψ.app U ⟨1⟩)), fun f ↦
        (abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv F f _).trans
          (congrArg (fun a ↦ abelianSheafToGrpSheafObjEquiv F _ (.ofAdd a))
            (NatTrans.naturality_apply ψ f _).symm)⟩
      invFun s :=
        { app U := (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm
            ((abelianSheafToGrpSheafObjEquiv F U).symm (s.val U)).toAdd
          naturality U V f := by
            refine (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective ?_
            -- Both sides are evaluated at `1`; the section `s` is compatible with restriction.
            simp only [Functor.const_obj_map, Functor.const_obj_obj]
            rw [AddCommGrpCat.uliftZMultiplesAddEquiv_comp,
              AddCommGrpCat.uliftZMultiplesAddEquiv_comp,
              AddEquiv.apply_symm_apply, AddCommGrpCat.uliftZMultiplesAddEquiv_id,
              AddCommGrpCat.uliftZMultiplesAddEquiv_symm_apply_one, map_toAdd_symm_sections] }
      left_inv ψ := NatTrans.ext (funext fun U ↦
        (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm_apply_eq.2 (by
          rw [MulEquiv.symm_apply_apply, toAdd_ofAdd,
            AddCommGrpCat.uliftZMultiplesAddEquiv_apply_eq]))
      right_inv s := Subtype.ext (funext fun U ↦
        (congrArg (fun a ↦ abelianSheafToGrpSheafObjEquiv F U (.ofAdd a))
          ((AddCommGrpCat.uliftZMultiplesAddEquiv _).apply_symm_apply _)).trans (by simp)) }
  map_mul' ψ φ := Subtype.ext (funext fun U ↦ by
    simp only [Equiv.toFun_as_coe, Equiv.trans_apply, Equiv.coe_fn_mk, GrpCat.sections_mul_val,
      toAdd_mul]
    rw [← map_mul, ← ofAdd_add, NatTrans.app_add, AddCommGrpCat.hom_add_apply])

/-- The section corresponding to a morphism from the constant integer presheaf is its value
at `1`. -/
@[simp]
lemma constIntHomMulEquivSections_apply_coe (F : Sheaf J AddCommGrpCat.{w})
    (ψ : Multiplicative ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift ℤ)) ⟶ F.obj))
    (U : Cᵒᵖ) :
    (constIntHomMulEquivSections F ψ).val U =
      abelianSheafToGrpSheafObjEquiv F U (.ofAdd (ψ.toAdd.app U ⟨1⟩)) :=
  (rfl)

/-- The morphism from the constant integer presheaf corresponding to a global section `s` is, over
each `U`, the morphism from `ℤ` sending `1` to the value of `s` over `U`. -/
@[simp]
lemma constIntHomMulEquivSections_symm_apply_app (F : Sheaf J AddCommGrpCat.{w})
    (s : (((abelianSheafToGrpSheaf J).obj F).obj ⋙ forget GrpCat).sections) (U : Cᵒᵖ) :
    ((constIntHomMulEquivSections F).symm s).toAdd.app U =
      (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm
        ((abelianSheafToGrpSheafObjEquiv F U).symm (s.val U)).toAdd :=
  (rfl)

section Units

variable (R : Sheaf J CommRingCat.{w})

/-- The sheaf of groups `U ↦ R(U)ˣ` of units of a sheaf of commutative rings `R`: the sheaf of
groups underlying the additive sheaf of units `additiveUnitsFunctor`. -/
abbrev unitsGrpSheaf : Sheaf J GrpCat.{w} :=
  (abelianSheafToGrpSheaf J).obj ((additiveUnitsFunctor J).obj R)

/-- The sections of `unitsGrpSheaf R` over `U` are the units of `R(U)`. -/
def unitsGrpSheafObjEquiv (U : Cᵒᵖ) : (R.obj.obj U)ˣ ≃* (unitsGrpSheaf R).obj.obj U :=
  (MulEquiv.multiplicativeAdditive (R.obj.obj U)ˣ).symm.trans
    (abelianSheafToGrpSheafObjEquiv ((additiveUnitsFunctor J).obj R) U)

variable {R}

/-- The restriction maps of `unitsGrpSheaf R` apply those of `R` to units. -/
@[simp]
lemma unitsGrpSheaf_map_unitsGrpSheafObjEquiv {U V : Cᵒᵖ} (f : U ⟶ V) (u : (R.obj.obj U)ˣ) :
    (unitsGrpSheaf R).obj.map f (unitsGrpSheafObjEquiv R U u) =
      unitsGrpSheafObjEquiv R V (Units.map (R.obj.map f).hom u) :=
  (rfl)

/-- Reading a section of `unitsGrpSheaf R` as a unit commutes with restriction. -/
@[simp]
lemma unitsGrpSheafObjEquiv_symm_map {U V : Cᵒᵖ} (f : U ⟶ V) (g : (unitsGrpSheaf R).obj.obj U) :
    (unitsGrpSheafObjEquiv R V).symm ((unitsGrpSheaf R).obj.map f g) =
      Units.map (R.obj.map f).hom ((unitsGrpSheafObjEquiv R U).symm g) :=
  (rfl)

end Units

end Sheaf

namespace ShortComplex.Exact

/-- A monic exact sequence of abelian sheaves identifies its first term with the sectionwise
kernel after writing the group laws multiplicatively. -/
theorem abelianSheafToGrpSheaf_range_eq_ker [HasSheafify J AddCommGrpCat.{w}]
    {S : ShortComplex (Sheaf J AddCommGrpCat.{w})} [Mono S.f] (hS : S.Exact) (U : Cᵒᵖ) :
    (((abelianSheafToGrpSheaf J).map S.f).hom.app U).hom.range =
      (((abelianSheafToGrpSheaf J).map S.g).hom.app U).hom.ker := by
  -- Taking sections over `U` is left exact.
  have h := (hS.map_of_mono_of_preservesKernel (sheafToPresheaf J AddCommGrpCat.{w} ⋙
    (evaluation Cᵒᵖ AddCommGrpCat.{w}).obj U) inferInstance inferInstance).ab_range_eq_ker
  -- Transport the kernel and image of `S.g` and `S.f` on sections to multiplicative notation.
  ext x
  obtain ⟨b, rfl⟩ := (abelianSheafToGrpSheafObjEquiv S.X₂ U).surjective x
  obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective b
  have hb := SetLike.ext_iff.1 h b
  rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker] at hb
  rw [MonoidHom.mem_range, MonoidHom.mem_ker,
    (abelianSheafToGrpSheafObjEquiv S.X₁ U).surjective.exists,
    Multiplicative.ofAdd.surjective.exists]
  simpa using hb

end ShortComplex.Exact

end CategoryTheory
