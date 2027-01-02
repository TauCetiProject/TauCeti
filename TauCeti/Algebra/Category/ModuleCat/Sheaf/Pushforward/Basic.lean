/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Submodule

/-!
# Pushforward of sheaves of modules on underlying presheaves

Let `F : C ⥤ D` be a continuous functor between sites, `R` and `S` sheaves of commutative
rings on `D` and `C`, and `φ : S ⟶ F_* R` a morphism of the underlying sheaves of rings.
This file describes the effect of `SheafOfModules.pushforward φ` on the underlying presheaves
of modules and the associated map of presheaves of commutative rings.

For continuous functors `F ⊣ G`, if the coefficient maps `φ : S ⟶ F_* R` and `ψ : R ⟶ G_* S`
satisfy the counit identity, the transpose of `ψ` is a section of `φ`. This holds for arbitrary
sheaves of rings.

If `F` is moreover cocontinuous and a left adjoint and `φ` is an isomorphism, the pushforward
functors which `F` and `φ` induce between modules on slice sites preserve colimits. Hence local
generators and local presentations can be carried along `φ`.

## Main declarations

* `TauCeti.SheafOfModules.commRingCatHom` is the morphism of presheaves of commutative rings
  underlying `φ`, computed on sections by `TauCeti.SheafOfModules.commRingCatHom_app`.
* `TauCeti.SheafOfModules.presheafPushforward` is the underlying pushforward of module
  presheaves, described by `TauCeti.SheafOfModules.presheafPushforward_def`.
* `TauCeti.SheafOfModules.forget_map_pushforward_map` identifies the underlying morphism
  of a pushforward with the pushforward of the underlying morphism.
* `Adjunction.sheafPushforwardContinuous_homEquiv_symm_comp_eq_id_of_counit_compatibility`
  identifies the transpose of `ψ` as a section of the coefficient map `φ`.
* `Adjunction.sheafPushforwardContinuous_coefficient_hom_app_surjective_of_counit_compatibility`
  gives surjectivity of `φ.hom.app U` for each object `U`.
* `SheafOfModules.pushforward_map_val_app_apply` gives the direct image of a morphism on sections.
* `SheafOfModules.Submodule.exists_comp_pushforward_map_ι_eq`: a morphism to a direct image whose
  sections lie in a submodule factors through the direct image of the submodule.
* `SheafOfModules.preservesColimitsOfSize_pushforward_overPost_comp_overMap`: the induced
  pushforward functors between modules on slice sites preserve colimits.

An invertible site adjunction unit yields an invertible pushforward counit.
-/

public section

open CategoryTheory

universe u v₁ v₂ u₁ u₂

namespace TauCeti

noncomputable section

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]

variable {D : Type u₂} [Category.{v₂} D] {K : GrothendieckTopology D}
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  {F : C ⥤ D} [F.IsContinuous J K] {S : Sheaf J CommRingCat.{u}} {R : Sheaf K CommRingCat.{u}}
  (φ : ringCatSheaf S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj (ringCatSheaf R))

/-- The morphism of presheaves of commutative rings underlying `φ`. Its body is exposed so that
sectionwise constructions over presheaves of commutative rings, pushed forward along it, are
pushforwards along `φ.hom`. -/
@[expose]
def commRingCatHom : S.obj ⟶ F.op ⋙ R.obj where
  app U := CommRingCat.ofHom (φ.hom.app U).hom
  naturality _ _ f := by
    ext x
    exact congr($(φ.hom.naturality f).hom x)

/-- On sections over `U`, the morphism of presheaves of commutative rings underlying `φ` is the
ring map `φ.hom.app U`. -/
@[simp]
lemma commRingCatHom_app (U : Cᵒᵖ) :
    (commRingCatHom φ).app U =
      CommRingCat.ofHom (R := S.obj.obj U) (S := R.obj.obj (F.op.obj U)) (φ.hom.app U).hom :=
  rfl

/-- The pushforward of presheaves of modules underlying `SheafOfModules.pushforward φ`. It is
Mathlib's `PresheafOfModules.pushforward φ.hom`, with source and target written as presheaves of
modules over the presheaves of rings `(ringCatSheaf R).obj` and `(ringCatSheaf S).obj`, so that it
composes with `SheafOfModules.forget` and with sheafification. -/
@[expose]
def presheafPushforward :
    PresheafOfModules.{u} (ringCatSheaf R).obj ⥤ PresheafOfModules.{u} (ringCatSheaf S).obj :=
  PresheafOfModules.pushforward φ.hom

/-- The underlying presheaf pushforward uses the coefficient map of presheaves of rings
obtained by forgetting the sheaf condition. -/
lemma presheafPushforward_def :
    presheafPushforward φ = PresheafOfModules.pushforward φ.hom :=
  (rfl)

/-- On underlying presheaves of modules, the pushforward of a morphism of sheaves of modules is
the pushforward of the underlying morphism of presheaves. -/
lemma forget_map_pushforward_map {M N : _root_.SheafOfModules.{u} (ringCatSheaf R)} (f : M ⟶ N) :
    (_root_.SheafOfModules.forget (ringCatSheaf S)).map
        ((_root_.SheafOfModules.pushforward φ).map f) =
      (presheafPushforward φ).map ((_root_.SheafOfModules.forget (ringCatSheaf R)).map f) :=
  (rfl)

end SheafOfModules

end

end TauCeti

namespace SheafOfModules

open Opposite

universe v

variable {C : Type*} [Category* C] {D : Type*} [Category* D] {J : GrothendieckTopology C}
  {K : GrothendieckTopology D} {F : C ⥤ D} [F.IsContinuous J K] {S : Sheaf J RingCat.{u}}
  {R : Sheaf K RingCat.{u}} (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)

/-- On sections, the direct image of a morphism `ψ` of sheaves of modules is `ψ`. -/
lemma pushforward_map_val_app_apply {P Q : SheafOfModules.{v} R} (ψ : P ⟶ Q) (U : Cᵒᵖ)
    (s : P.val.obj (op (F.obj U.unop))) :
    ((pushforward φ).map ψ).val.app U s = ψ.val.app (op (F.obj U.unop)) s := by
  rw [pushforward_map_val]
  exact PresheafOfModules.pushforward_map_app_apply φ.hom ψ.val U s

/-- A morphism to the direct image of `P` whose sections lie in the submodule `N` of `P` factors
through the direct image of `N`. -/
lemma Submodule.exists_comp_pushforward_map_ι_eq {M : SheafOfModules.{v} S}
    {P : SheafOfModules.{v} R} (N : P.Submodule) (η : M ⟶ (pushforward φ).obj P)
    (h : ∀ (U : Cᵒᵖ) (m : M.val.obj U), η.val.app U m ∈ N.toSubmodule.obj (op (F.obj U.unop))) :
    ∃ g : M ⟶ (pushforward φ).obj N.toSheafOfModules, g ≫ (pushforward φ).map N.ι = η := by
  -- the direct image of `N`, as a submodule `N'` of the direct image of `P`
  let j := ((pushforward φ).map N.ι).val
  have hj (U : Cᵒᵖ) (s) : j.app U s = s.val := pushforward_map_val_app_apply φ N.ι U s
  let N' : ((pushforward φ).obj P).val.Submodule := PresheafOfModules.Submodule.range j
  have hj' (U : Cᵒᵖ) (s) : j.app U s ∈ N'.obj U :=
    PresheafOfModules.Submodule.mem_range_obj.mpr ⟨s, rfl⟩
  have : IsIso (N'.lift j hj') :=
    N'.isIso_lift j _ (fun U a b hab ↦ Subtype.ext (by rwa [hj, hj] at hab)) fun _ _ ↦
      PresheafOfModules.Submodule.mem_range_obj.mp
  have hη (U : Cᵒᵖ) (m) : η.val.app U m ∈ N'.obj U :=
    PresheafOfModules.Submodule.mem_range_obj.mpr ⟨⟨_, h U m⟩, hj U _⟩
  refine ⟨⟨N'.lift η.val hη ≫ inv (N'.lift j hj')⟩, hom_ext ?_⟩
  have h₁ : inv (N'.lift j hj') ≫ j = N'.ι := by rw [IsIso.inv_comp_eq, N'.lift_ι]
  rw [comp_val, Category.assoc, h₁]
  exact N'.lift_ι η.val _

end SheafOfModules

namespace CategoryTheory.Adjunction

open SheafOfModules (pushforwardIdHom pushforwardCompHom)

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {F : C ⥤ D} {G : D ⥤ C} [F.IsContinuous J K] [G.IsContinuous K J] (adj : F ⊣ G)
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
  (ψ : R ⟶ (G.sheafPushforwardContinuous RingCat.{u} K J).obj S)

variable (H₁ : haveI := Functor.isContinuous_comp G F K J K
    pushforwardIdHom R ≫
        (Functor.sheafPushforwardContinuousNatTrans adj.counit _ _ _).app R =
      pushforwardCompHom ψ φ)

include H₁

/-- The counit identity on coefficient maps makes the transpose of `ψ` a section of `φ`. -/
theorem sheafPushforwardContinuous_homEquiv_symm_comp_eq_id_of_counit_compatibility :
    ((adj.sheafPushforwardContinuous (E := RingCat.{u}) J K).homEquiv _ _).symm ψ ≫ φ = 𝟙 _ := by
  apply ((adj.sheafPushforwardContinuous (E := RingCat.{u}) J K).homEquiv _ _).injective
  rw [homEquiv_naturality_right, Equiv.apply_symm_apply, homEquiv_id]
  -- In the induced adjunction, the unit comes from the site counit, and
  -- `pushforwardCompHom ψ φ` is the composite of ψ with the image of φ under G_*.
  exact H₁.symm

/-- The counit identity on coefficient maps makes `φ` surjective on each object. -/
theorem sheafPushforwardContinuous_coefficient_hom_app_surjective_of_counit_compatibility
    (U : Cᵒᵖ) : Function.Surjective (φ.hom.app U) := by
  have h :=
    adj.sheafPushforwardContinuous_homEquiv_symm_comp_eq_id_of_counit_compatibility φ ψ H₁
  have hU := congrArg (fun f ↦ f.hom.app U) h
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app] at hU
  intro x
  have hx := ConcreteCategory.congr_hom hU x
  rw [RingCat.comp_apply, RingCat.id_apply] at hx
  exact ⟨_, hx⟩

end CategoryTheory.Adjunction

namespace SheafOfModules

section Adjunction

universe v w

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D} {G : D ⥤ C}
  {S : Sheaf J RingCat.{w}} {R : Sheaf K RingCat.{w}}
  [Functor.IsContinuous F J K] [Functor.IsContinuous G K J]
  (adj : F ⊣ G) (φ : S ⟶ (F.sheafPushforwardContinuous RingCat J K).obj R)
  (ψ : R ⟶ (G.sheafPushforwardContinuous RingCat K J).obj S)
  (H₁ : haveI := Functor.isContinuous_comp G F K J K
    pushforwardIdHom R ≫ (Functor.sheafPushforwardContinuousNatTrans adj.counit _ _ _).app R =
      pushforwardCompHom ψ φ)
  (H₂ : haveI := Functor.isContinuous_comp F G J K J
    pushforwardCompHom φ ψ ≫ (Functor.sheafPushforwardContinuousNatTrans adj.unit _ _ _).app S =
      pushforwardIdHom S)

/-- An invertible site adjunction unit gives an invertible counit for the induced
pushforward adjunction on module sheaves. -/
theorem isIso_pushforwardPushforwardAdj_counit [IsIso adj.unit] :
    IsIso (pushforwardPushforwardAdj.{v} adj φ ψ H₁ H₂).counit := by
  dsimp only [pushforwardPushforwardAdj]
  have := Functor.isContinuous_comp F G J K J
  refine IsIso.comp_isIso' (pushforwardComp _ _).isIso_hom (IsIso.comp_isIso' ?_ inferInstance)
  exact (pushforwardNatIso _ (asIso adj.unit)).isIso_hom

end Adjunction

open Limits

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  {D : Type u₂} [Category.{v₂} D] {K : GrothendieckTopology D} {S : Sheaf K RingCat.{u}}
  (G : D ⥤ C) [G.IsContinuous K J] [G.IsCocontinuous K J]
  (φ : S ⟶ (G.sheafPushforwardContinuous RingCat.{u} K J).obj R)

/-- Let `φ : S ⟶ G_* R` be an isomorphism, with `G` a left adjoint. For `f : G X ⟶ Y`, the
pushforward from modules on the slice over `Y` to modules on the slice over `X`, along the functor
`(Z ⟶ X) ↦ (G Z ⟶ G X ⟶ Y)`, preserves colimits. -/
lemma preservesColimitsOfSize_pushforward_overPost_comp_overMap
    [G.IsLeftAdjoint] [hφ : IsIso φ]
    [hG : ∀ X, Functor.IsContinuous (Over.post (X := X) G) (K.over _) (J.over _)]
    [HasPullbacks C] [HasPullbacks D] (X : D) (Y : C) (f : G.obj X ⟶ Y) :
    PreservesColimitsOfSize.{u, u} <|
      pushforward.{u} (R := R.over Y) (F := Over.post (X := X) G ⋙ Over.map f)
        (((Over.forget X).sheafPushforwardContinuous RingCat.{u} (K.over X) K).map φ) := by
  let G' := Over.post (X := X) G ⋙ Over.map f
  have : G'.IsContinuous (K.over X) (J.over Y) := Functor.isContinuous_comp _ _ _ (J.over _) _
  have : G'.IsCocontinuous (K.over X) (J.over Y) := isCocontinuous_comp _ _ _ (J.over _)
  let a : S.over X ⟶
      (G'.sheafPushforwardContinuous RingCat.{u} (K.over X) (J.over Y)).obj (R.over Y) :=
    ((Over.forget X).sheafPushforwardContinuous RingCat.{u} (K.over X) K).map φ
  have : IsIso a := Functor.map_isIso _ φ
  have : (pushforward.{u} a).IsLeftAdjoint := isLeftAdjoint_pushforward_of_isIso a
  infer_instance

end SheafOfModules
