/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Pullback.Monoidal
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Module.Ext
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
import TauCeti.CategoryTheory.Limits.Final

/-!
# Inverse images of sheaves of modules and of their underlying abelian sheaves

Let `u : C ⥤ D` be a continuous functor between sites `(C, J)` and `(D, K)`, with inverse image
functors `u^*` on sheaves of `Λ`-modules and on abelian sheaves. For a sheaf of `Λ`-modules `F` on
`(C, J)`, this file constructs the canonical morphism from the inverse image of the underlying
abelian sheaf of `F` to the underlying abelian sheaf of `u^* F`, natural in `F`. It is the morphism
adjoint to `F ⟶ u_* u^* F`.

The unit `Λ` of the tensor product of sheaves of `Λ`-modules receives a morphism `ℤ ⟶ Λ` of abelian
sheaves, given by `1 ∈ Λ` (`CategoryTheory.Sheaf.intToForgetUnit`). If `u` is final,
for example if it defines a morphism of sites, these morphisms on the two sites correspond to each
other under inverse image. This is what is needed to compare the maps which `u` induces on
`Extⁿ(Λ, F)` and on the cohomology of the underlying abelian sheaves.

## Main declarations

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
  -- As `u` is final, a morphism from a constant presheaf is determined by its values on the `u(X)`.
  refine Sheaf.hom_ext (sheafify_hom_ext K _ _ (ObjectProperty.FullSubcategory.property _)
    ((Functor.Initial.constHomEquiv u.op _ _).injective (NatTrans.ext (funext fun ⟨X⟩ ↦ ?_))))
  rw [Functor.Initial.constHomEquiv_apply, Functor.Initial.constHomEquiv_apply,
    Functor.whiskerLeft_app, Functor.whiskerLeft_app]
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
