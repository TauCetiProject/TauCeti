/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.CategoryTheory.Sites.ComposeAndSheafify
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback

/-!
# Pullback on the cohomology of sheaves of modules

Let `u : C ⥤ D` be a continuous functor between sites `(C, J)` and `(D, K)`, with inverse image
functors `u^*` on sheaves of `Λ`-modules and on abelian sheaves. For a sheaf of `Λ`-modules `F` on
`(C, J)`, there is a canonical morphism from the inverse image of the underlying abelian sheaf of
`F` to the underlying abelian sheaf of `u^* F`, natural in `F` and adjoint to `F ⟶ u_* u^* F`. It is
`CategoryTheory.Functor.sheafComposeCompSheafPullback` for the functor which forgets the module
structures.

If `u` is final and `u^*` is exact on abelian sheaves, for example if `u` defines a morphism of
sites, composing the pullback of cohomology of abelian sheaves with this morphism gives the pullback
`Hⁿ(F) → Hⁿ(u^* F)`, where `Hⁿ(F)` is the cohomology of the underlying abelian sheaf of `F`.

## Main declarations

* `CategoryTheory.Sheaf.H.pullbackModule`: the pullback `Hⁿ(F) → Hⁿ(u^* F)`.
* `CategoryTheory.Sheaf.H.pullbackModule_map`: its naturality in `F`.
-/

public section

noncomputable section

open CategoryTheory Limits Abelian

universe t₁ t₂ w

namespace CategoryTheory.Sheaf

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {D : Type*} [Category* D] {K : GrothendieckTopology D} (u : C ⥤ D) [u.IsContinuous J K] [u.Final]
  {Λ : Type w} [Ring Λ] [(u.sheafPushforwardContinuous AddCommGrpCat.{w} J K).IsRightAdjoint]
  [(u.sheafPushforwardContinuous (ModuleCat.{w} Λ) J K).IsRightAdjoint]
  [HasSheafify J AddCommGrpCat.{w}] [HasSheafify K AddCommGrpCat.{w}]
  [HasExt.{t₁} (Sheaf J AddCommGrpCat.{w})] [HasExt.{t₂} (Sheaf K AddCommGrpCat.{w})]
  [PreservesFiniteLimits (u.sheafPullback AddCommGrpCat.{w} J K)]

variable (K) in
/-- The pullback `Hⁿ(F) → Hⁿ(u^* F)` on the cohomology of sheaves of `Λ`-modules along a morphism of
sites given by `u : C ⥤ D`, where `u^* F` is the inverse image as a sheaf of `Λ`-modules. It is the
pullback `CategoryTheory.Sheaf.H.pullback` of cohomology of abelian sheaves, followed by the
canonical morphism from the inverse image of the underlying abelian sheaf of `F` to the underlying
abelian sheaf of `u^* F`. -/
def H.pullbackModule (F : Sheaf J (ModuleCat.{w} Λ)) (n : ℕ) :
    H.{t₁} ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj F) n →+
      H.{t₂} ((sheafCompose K (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj
        ((u.sheafPullback (ModuleCat.{w} Λ) J K).obj F)) n :=
  (H.map
    ((u.sheafComposeCompSheafPullback J K (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).app F)
      n).comp
    (H.pullback (u.sheafPullback AddCommGrpCat.{w} J K)
      (u.sheafPullbackConstantSheafIso AddCommGrpCat.{w} J K (.of (ULift.{w} ℤ))).inv _ n)

/-- The formula for the pullback on the cohomology of sheaves of modules. -/
lemma H.pullbackModule_apply {F : Sheaf J (ModuleCat.{w} Λ)} {n : ℕ}
    (x : H.{t₁} ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj F) n) :
    H.pullbackModule.{t₁, t₂} K u F n x = H.map
      ((u.sheafComposeCompSheafPullback J K (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).app F)
      n (H.pullback (u.sheafPullback AddCommGrpCat.{w} J K)
        (u.sheafPullbackConstantSheafIso AddCommGrpCat.{w} J K (.of (ULift.{w} ℤ))).inv _ n x) :=
  (rfl)

/-- The pullback on the cohomology of sheaves of modules is natural in the sheaf. -/
lemma H.pullbackModule_map {F G : Sheaf J (ModuleCat.{w} Λ)} (φ : F ⟶ G) {n : ℕ}
    (x : H.{t₁} ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj F) n) :
    H.pullbackModule.{t₁, t₂} K u G n
        (H.map ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).map φ) n x) =
      H.map ((sheafCompose K (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).map
        ((u.sheafPullback (ModuleCat.{w} Λ) J K).map φ)) n
          (H.pullbackModule.{t₁, t₂} K u F n x) := by
  have h :=
    (u.sheafComposeCompSheafPullback J K (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).naturality φ
  rw [Functor.comp_map, Functor.comp_map] at h
  rw [H.pullbackModule_apply, H.pullbackModule_apply, H.pullback_naturality]
  simp only [H.map_apply, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, h]

end CategoryTheory.Sheaf
