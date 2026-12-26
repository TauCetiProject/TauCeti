/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Pullback.Monoidal
public import TauCeti.CategoryTheory.Sites.SheafCohomology.ModuleExt
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback

/-!
# Inverse images of sheaves of modules and of their underlying abelian sheaves

Let `u : C ⥤ D` be a continuous functor between sites `(C, J)` and `(D, K)`, with inverse image
functors `u^*` on sheaves of `Λ`-modules and on abelian sheaves. For a sheaf of `Λ`-modules `F` on
`(C, J)`, this file constructs the canonical morphism from the inverse image of the underlying
abelian sheaf of `F` to the underlying abelian sheaf of `u^* F`, natural in `F`. It is the morphism
adjoint to `F ⟶ u_* u^* F`.

The unit `Λ` of the tensor product of sheaves of `Λ`-modules receives a morphism `ℤ ⟶ Λ` of abelian
sheaves, given by `1 ∈ Λ`. If `u` is final, for example if it defines a morphism of sites, these
morphisms on the two sites correspond to each other under inverse image. This is what is needed to
compare the maps which `u` induces on `Extⁿ(Λ, F)` and on the cohomology of the underlying abelian
sheaves.

## Main declarations

* `CategoryTheory.Sheaf.intToForgetUnit J Λ`: the morphism `ℤ ⟶ Λ` to the unit.
* `CategoryTheory.Sheaf.intToForgetUnit_comp_bijective`: morphisms `Λ ⟶ F` correspond to morphisms
  from `ℤ` to the underlying abelian sheaf of `F`.
* `CategoryTheory.Functor.sheafPullbackForget`: the natural transformation between the two inverse
  images.
* `CategoryTheory.Functor.sheafPullback_map_intToForgetUnit`: compatibility of the morphisms
  `ℤ ⟶ Λ` with inverse image.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite

universe w

attribute [local instance] Sheaf.monoidalCategory

namespace CategoryTheory

section Unit

variable {C : Type*} [Category* C] (J : GrothendieckTopology C) (Λ : Type w) [CommRing Λ]
  [HasSheafify J AddCommGrpCat.{w}] [HasSheafify J (ModuleCat.{w} Λ)]
  [(J.W (A := ModuleCat.{w} Λ)).IsMonoidal]

/-- The morphism of abelian sheaves `ℤ ⟶ Λ` given by `1 ∈ Λ`. The target is the underlying abelian
sheaf of the unit of the tensor product of sheaves of `Λ`-modules, which is the constant sheaf
`Λ`. -/
def Sheaf.intToForgetUnit : (constantSheaf J AddCommGrpCat.{w}).obj (.of (ULift.{w} ℤ)) ⟶
    (sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj
      (𝟙_ (Sheaf J (ModuleCat.{w} Λ))) :=
  Sheaf.constantIntToForget J Λ ≫
    (sheafCompose J _).map (Sheaf.tensorUnitIsoConstantSheaf J (ModuleCat.{w} Λ)).inv

/-- The formula for the morphism `ℤ ⟶ Λ` to the unit. -/
lemma Sheaf.intToForgetUnit_eq : Sheaf.intToForgetUnit J Λ = Sheaf.constantIntToForget J Λ ≫
    (sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).map
      (Sheaf.tensorUnitIsoConstantSheaf J (ModuleCat.{w} Λ)).inv :=
  (rfl)

/-- The morphism `ℤ ⟶ Λ` sends the section `m` of the constant sheaf `ℤ` to the section `m` of the
unit. -/
lemma Sheaf.intToForgetUnit_app_toSheafify (V : Cᵒᵖ) (m : ULift.{w} ℤ) :
    (Sheaf.intToForgetUnit J Λ).hom.app V
        ((toSheafify J ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{w} ℤ)))).app V m) =
      (Sheaf.toTensorUnit J (ModuleCat.{w} Λ)).app V (m.down : Λ) := by
  let e := Sheaf.tensorUnitIsoConstantSheaf J (ModuleCat.{w} Λ)
  have h : Sheaf.toTensorUnit J (ModuleCat.{w} Λ) =
      toSheafify J ((Functor.const Cᵒᵖ).obj (ModuleCat.of Λ Λ)) ≫ e.inv.hom := by
    have he : e.hom.hom ≫ e.inv.hom = 𝟙 _ := congrArg (·.hom) e.hom_inv_id
    refine Eq.trans ?_ (congrArg (· ≫ e.inv.hom)
      (Sheaf.toTensorUnit_comp_tensorUnitIsoConstantSheaf_hom_hom J (ModuleCat.{w} Λ)))
    rw [Category.assoc, he, Category.comp_id]
  rw [h, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ← Sheaf.constantIntToForget_app_toSheafify]
  rfl

/-- Morphisms from the unit `Λ` to a sheaf of `Λ`-modules `F` correspond to morphisms from the
constant sheaf `ℤ` to the underlying abelian sheaf of `F`. -/
theorem Sheaf.intToForgetUnit_comp_bijective (F : Sheaf J (ModuleCat.{w} Λ)) :
    Function.Bijective fun f : 𝟙_ (Sheaf J (ModuleCat.{w} Λ)) ⟶ F ↦ Sheaf.intToForgetUnit J Λ ≫
      (sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).map f := by
  let e := Sheaf.tensorUnitIsoConstantSheaf J (ModuleCat.{w} Λ)
  have h := (Sheaf.constantIntToForget_comp_bijective F).comp (e.homCongr (Iso.refl F)).bijective
  convert h using 2 with f
  simp [Sheaf.intToForgetUnit_eq, e]

end Unit

section Pullback

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {D : Type*} [Category* D] {K : GrothendieckTopology D} (u : C ⥤ D) [u.IsContinuous J K]
  (Λ : Type w) [Ring Λ]

/-- Direct images commute with forgetting the module structures. On sections this is the
identity. -/
def Functor.sheafPushforwardForget :
    u.sheafPushforwardContinuous (ModuleCat.{w} Λ) J K ⋙
        sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w}) ≅
      sheafCompose K (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w}) ⋙
        u.sheafPushforwardContinuous AddCommGrpCat.{w} J K :=
  NatIso.ofComponents (fun F ↦ (fullyFaithfulSheafToPresheaf J _).preimageIso
    (Functor.associator u.op F.obj (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})))
    fun _ ↦ Sheaf.hom_ext (by ext; rfl)

/-- On sections, the comparison `CategoryTheory.Functor.sheafPushforwardForget` is the identity. -/
lemma Functor.sheafPushforwardForget_hom_app_hom_app (F : Sheaf K (ModuleCat.{w} Λ)) (X : Cᵒᵖ) :
    ((u.sheafPushforwardForget (J := J) (K := K) Λ).hom.app F).hom.app X =
      𝟙 ((forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w}).obj (F.obj.obj (u.op.obj X))) :=
  (rfl)

variable [(u.sheafPushforwardContinuous AddCommGrpCat.{w} J K).IsRightAdjoint]
  [(u.sheafPushforwardContinuous (ModuleCat.{w} Λ) J K).IsRightAdjoint]

variable (J K) in
/-- The canonical morphism from the inverse image of the underlying abelian sheaf of a sheaf of
`Λ`-modules `F` to the underlying abelian sheaf of the inverse image of `F`, as a natural
transformation. It is adjoint to the morphism `F ⟶ u_* u^* F`. -/
def Functor.sheafPullbackForget :
    sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w}) ⋙
        u.sheafPullback AddCommGrpCat.{w} J K ⟶
      u.sheafPullback (ModuleCat.{w} Λ) J K ⋙
        sheafCompose K (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w}) :=
  (mateEquiv (u.sheafAdjunctionContinuous (ModuleCat.{w} Λ) J K)
    (u.sheafAdjunctionContinuous AddCommGrpCat.{w} J K)).symm
      (u.sheafPushforwardForget Λ).hom

/-- The characterization of `CategoryTheory.Functor.sheafPullbackForget` by the units of the
adjunctions between inverse and direct images. -/
lemma Functor.unit_app_comp_sheafPullbackForget_app (F : Sheaf J (ModuleCat.{w} Λ)) :
    (u.sheafAdjunctionContinuous AddCommGrpCat.{w} J K).unit.app
        ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj F) ≫
        (u.sheafPushforwardContinuous AddCommGrpCat.{w} J K).map
          ((u.sheafPullbackForget J K Λ).app F) =
      (sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).map
        ((u.sheafAdjunctionContinuous (ModuleCat.{w} Λ) J K).unit.app F) ≫
        (u.sheafPushforwardForget Λ).hom.app _ :=
  (unit_mateEquiv_symm (u.sheafAdjunctionContinuous (ModuleCat.{w} Λ) J K)
    (u.sheafAdjunctionContinuous AddCommGrpCat.{w} J K)
      (u.sheafPushforwardForget Λ).hom F).symm

end Pullback

section PullbackUnit

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {D : Type*} [Category* D] {K : GrothendieckTopology D} (u : C ⥤ D) [u.Final]

/-- For `u : C ⥤ D` final, morphisms from a constant presheaf on `D` are determined by their
values on the objects `u(X)`. -/
private lemma const_hom_ext {A : Type*} [Category* A] {M : A} {P : Dᵒᵖ ⥤ A}
    {a b : (Functor.const Dᵒᵖ).obj M ⟶ P}
    (h : ∀ X : C, a.app (op (u.obj X)) = b.app (op (u.obj X))) : a = b := by
  ext V
  obtain ⟨V⟩ := V
  let s : StructuredArrow V u := Classical.arbitrary _
  have ha := a.naturality s.hom.op
  have hb := b.naturality s.hom.op
  simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp] at ha hb
  exact ha.trans ((congrArg (· ≫ _) (h s.right)).trans hb.symm)

variable [u.IsContinuous J K] (Λ : Type w) [CommRing Λ]
  [(u.sheafPushforwardContinuous AddCommGrpCat.{w} J K).IsRightAdjoint]
  [(u.sheafPushforwardContinuous (ModuleCat.{w} Λ) J K).IsRightAdjoint]
  [HasSheafify J AddCommGrpCat.{w}] [HasSheafify J (ModuleCat.{w} Λ)]
  [HasSheafify K AddCommGrpCat.{w}] [HasSheafify K (ModuleCat.{w} Λ)]
  [(J.W (A := ModuleCat.{w} Λ)).IsMonoidal] [(K.W (A := ModuleCat.{w} Λ)).IsMonoidal]

/-- **The morphisms `ℤ ⟶ Λ` are compatible with inverse image.** The inverse image of `ℤ ⟶ Λ` on
`(C, J)`, composed with the comparisons `ℤ ≅ u^* ℤ` and `u^* Λ ⟶ Λ`, is `ℤ ⟶ Λ` on `(D, K)`. -/
theorem Functor.sheafPullback_map_intToForgetUnit :
    ((u.sheafPullbackConstantSheafIso AddCommGrpCat.{w} J K (.of (ULift.{w} ℤ))).inv ≫
        (u.sheafPullback AddCommGrpCat.{w} J K).map (Sheaf.intToForgetUnit J Λ)) ≫
        (u.sheafPullbackForget J K Λ).app (𝟙_ _) ≫
        (sheafCompose K (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).map
          (Functor.OplaxMonoidal.η (u.sheafPullback (ModuleCat.{w} Λ) J K)) =
      Sheaf.intToForgetUnit K Λ := by
  refine Sheaf.hom_ext (sheafify_hom_ext K _ _ (ObjectProperty.FullSubcategory.property _)
    (const_hom_ext u fun X ↦ ?_))
  have h₁ := NatTrans.congr_app
    (Sheaf.H.whiskerLeft_toSheafify_comp_sheafPullback_map (K := K) u _
      (Sheaf.intToForgetUnit J Λ)) (op X)
  have h₂ := NatTrans.congr_app (congrArg (·.hom)
    (Functor.unit_app_comp_sheafPullbackForget_app (J := J) (K := K) u Λ (𝟙_ _))) (op X)
  have h₃ := u.toTensorUnit_app_comp_unit_app_comp_sheafPullback_η_app (ModuleCat.{w} Λ) J K X
  ext m
  have h₁' := ConcreteCategory.congr_hom h₁ m
  have h₂' := ConcreteCategory.congr_hom h₂
    ((Sheaf.toTensorUnit J (ModuleCat.{w} Λ)).app (op X) (m.down : Λ))
  have h₃' := ConcreteCategory.congr_hom h₃ (m.down : Λ)
  have h₄ := Sheaf.intToForgetUnit_app_toSheafify J Λ (op X) m
  have h₅ := Sheaf.intToForgetUnit_app_toSheafify K Λ (op (u.obj X)) m
  -- Evaluate both sides on the section `m`, one factor at a time.
  let η' := (sheafCompose K (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).map
    (Functor.OplaxMonoidal.η (u.sheafPullback (ModuleCat.{w} Λ) J K))
  let κ := (u.sheafPullbackForget J K Λ).app (𝟙_ _)
  let ν := (u.sheafAdjunctionContinuous AddCommGrpCat.{w} J K).unit.app
    ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj (𝟙_ _))
  refine (congrArg (fun s ↦ η'.hom.app (op (u.obj X)) (κ.hom.app (op (u.obj X)) s))
    (h₁'.trans (congrArg (fun s ↦ ν.hom.app (op X) s) h₄))).trans ?_
  exact (congrArg (fun s ↦ η'.hom.app (op (u.obj X)) s) h₂').trans (h₃'.trans h₅.symm)

end PullbackUnit

end CategoryTheory
