/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.CategoryTheory.Sites.ComposeAndSheafify
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Module.Ext
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
import TauCeti.CategoryTheory.Limits.Final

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
`Hⁿ(F) → Hⁿ(u^* F)`, where `Hⁿ(F)` is the cohomology of the underlying abelian sheaf of `F`. If
`u^*` is also exact on sheaves of `Λ`-modules, this corresponds to the map which `u^*` induces on
the groups `Extⁿ(Λ, F)` for the constant sheaf `Λ`. The proof compares the morphisms `ℤ ⟶ Λ` of
abelian sheaves given by `1 ∈ Λ` (`CategoryTheory.Sheaf.constantIntToForget`) on the two sites.

## Main declarations

* `CategoryTheory.Sheaf.H.pullbackModule`: the pullback `Hⁿ(F) → Hⁿ(u^* F)`.
* `CategoryTheory.Sheaf.H.pullbackModule_map`: its naturality in `F`.
* `CategoryTheory.Sheaf.H.pullbackModule_δ`: its compatibility with connecting homomorphisms.
* `CategoryTheory.Functor.sheafPullback_map_constantIntToForget`: compatibility of the morphisms
  `ℤ ⟶ Λ` with inverse image.
* `CategoryTheory.Sheaf.extConstantEquivH_mapExtPrecomp`: the description of the pullback on
  `Extⁿ(Λ, F)`, for any ring `Λ`.
-/

public section

noncomputable section

open CategoryTheory Limits Abelian Opposite

universe t₁ t₂ s₁ s₂ w

namespace CategoryTheory

namespace Sheaf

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

/-- The pullback on the cohomology of sheaves of modules commutes with the connecting homomorphisms
of a short exact sequence of sheaves of `Λ`-modules and of its inverse image. -/
lemma H.pullbackModule_δ [HasSheafify J (ModuleCat.{w} Λ)] [HasSheafify K (ModuleCat.{w} Λ)]
    [PreservesFiniteLimits (u.sheafPullback (ModuleCat.{w} Λ) J K)]
    {S : ShortComplex (Sheaf J (ModuleCat.{w} Λ))} (hS : S.ShortExact) (n₀ n₁ : ℕ)
    (h : n₀ + 1 = n₁)
    (x : H.{t₁} ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj S.X₃) n₀) :
    H.pullbackModule.{t₁, t₂} K u S.X₁ n₁
        (H.δ (hS.map_of_exact (sheafCompose J (forget₂ _ AddCommGrpCat.{w}))) n₀ n₁ h x) =
      H.δ ((hS.map_of_exact (u.sheafPullback (ModuleCat.{w} Λ) J K)).map_of_exact
          (sheafCompose K (forget₂ _ AddCommGrpCat.{w}))) n₀ n₁ h
        (H.pullbackModule.{t₁, t₂} K u S.X₃ n₀ x) := by
  rw [H.pullbackModule_apply, H.pullbackModule_apply]
  -- `(S.map F).map G` is `S.map (F ⋙ G)` by definition, and the comparison is natural.
  let φ : (S.map (sheafCompose J (forget₂ _ AddCommGrpCat.{w}))).map
      (u.sheafPullback AddCommGrpCat.{w} J K) ⟶
      (S.map (u.sheafPullback (ModuleCat.{w} Λ) J K)).map
        (sheafCompose K (forget₂ _ AddCommGrpCat.{w})) :=
    S.mapNatTrans
      (u.sheafComposeCompSheafPullback J K (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w}))
  exact H.map_pullback_δ (u.sheafPullback AddCommGrpCat.{w} J K)
    (u.sheafPullbackConstantSheafIso AddCommGrpCat.{w} J K (.of (ULift.{w} ℤ))).inv
    (hS.map_of_exact _) ((hS.map_of_exact _).map_of_exact _) φ n₀ n₁ h x

end Sheaf

section Constant

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {D : Type*} [Category* D] {K : GrothendieckTopology D} (u : C ⥤ D) [u.IsContinuous J K] [u.Final]
  (Λ : Type w) [Ring Λ] [(u.sheafPushforwardContinuous AddCommGrpCat.{w} J K).IsRightAdjoint]
  [(u.sheafPushforwardContinuous (ModuleCat.{w} Λ) J K).IsRightAdjoint]
  [HasSheafify J AddCommGrpCat.{w}] [HasSheafify J (ModuleCat.{w} Λ)]
  [HasSheafify K AddCommGrpCat.{w}] [HasSheafify K (ModuleCat.{w} Λ)]

/-- **The morphisms `ℤ ⟶ Λ` of constant sheaves are compatible with inverse image.** The composite
`ℤ ≅ u^* ℤ ⟶ u^* Λ` given by `ℤ ⟶ Λ` on `(C, J)` is `ℤ ⟶ Λ ≅ u^* Λ` given by `ℤ ⟶ Λ` on
`(D, K)`. -/
theorem Functor.sheafPullback_map_constantIntToForget :
    ((u.sheafPullbackConstantSheafIso AddCommGrpCat.{w} J K (.of (ULift.{w} ℤ))).inv ≫
        (u.sheafPullback AddCommGrpCat.{w} J K).map (Sheaf.constantIntToForget J Λ)) ≫
        (u.sheafComposeCompSheafPullback J K (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).app _ =
      Sheaf.constantIntToForget K Λ ≫
        (sheafCompose K (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).map
          (u.sheafPullbackConstantSheafIso (ModuleCat.{w} Λ) J K (.of Λ Λ)).inv := by
  -- As `u` is final, a morphism from a constant presheaf is determined by its values on the `u(X)`.
  refine constantSheaf_hom_ext K
    ((Functor.Initial.constHomEquiv u.op _ _).injective (NatTrans.ext (funext fun ⟨X⟩ ↦ ?_)))
  rw [Functor.Initial.constHomEquiv_apply, Functor.Initial.constHomEquiv_apply,
    Functor.whiskerLeft_app, Functor.whiskerLeft_app]
  have h₁ := NatTrans.congr_app (Sheaf.H.whiskerLeft_toSheafify_comp_sheafPullback_map (K := K) u _
    (Sheaf.constantIntToForget J Λ)) (op X)
  -- On sections, the comparison of direct images with forgetting module structures is the identity.
  have h₂ := (NatTrans.congr_app (congrArg (·.hom)
    (u.unit_app_comp_sheafComposeCompSheafPullback_app (J := J) (K := K)
      (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})
        ((constantSheaf J (ModuleCat.{w} Λ)).obj (.of Λ Λ)))) (op X)).trans
    ((congrArg (_ ≫ ·) (u.sheafPushforwardCompSheafComposeIso_hom_app_hom_app _ _ _)).trans
      (Category.comp_id _))
  have h₃ := NatTrans.congr_app (u.whiskerLeft_toSheafify_comp_sheafPullbackConstantSheafIso_inv
    (ModuleCat.{w} Λ) J K (.of Λ Λ)) (op X)
  ext m
  have h₁' := ConcreteCategory.congr_hom h₁ m
  have h₂' := ConcreteCategory.congr_hom h₂
    ((toSheafify J ((Functor.const Cᵒᵖ).obj (ModuleCat.of Λ Λ))).app (op X) (m.down : Λ))
  have h₃' := ConcreteCategory.congr_hom h₃ (m.down : Λ)
  have h₄ := Sheaf.constantIntToForget_app_toSheafify J Λ (op X) m
  have h₅ := Sheaf.constantIntToForget_app_toSheafify K Λ (op (u.obj X)) m
  -- Evaluate both sides on the section `m`, one factor at a time.
  let ι := (u.sheafPullbackConstantSheafIso (ModuleCat.{w} Λ) J K (.of Λ Λ)).inv
  let κ := (u.sheafComposeCompSheafPullback J K (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).app
    ((constantSheaf J (ModuleCat.{w} Λ)).obj (.of Λ Λ))
  let ν := (u.sheafAdjunctionContinuous AddCommGrpCat.{w} J K).unit.app
    ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj
      ((constantSheaf J (ModuleCat.{w} Λ)).obj (.of Λ Λ)))
  refine (congrArg (fun s ↦ κ.hom.app (op (u.obj X)) s)
    (h₁'.trans (congrArg (fun s ↦ ν.hom.app (op X) s) h₄))).trans ?_
  exact h₂'.trans (h₃'.symm.trans (congrArg (fun s ↦ ι.hom.app (op (u.obj X)) s) h₅.symm))

variable {Λ} [HasExt.{t₁} (Sheaf J AddCommGrpCat.{w})] [HasExt.{t₂} (Sheaf K AddCommGrpCat.{w})]
  [EnoughInjectives (Sheaf J (ModuleCat.{w} Λ))] [EnoughInjectives (Sheaf K (ModuleCat.{w} Λ))]
  [PreservesFiniteLimits (u.sheafPullback AddCommGrpCat.{w} J K)]
  [PreservesFiniteLimits (u.sheafPullback (ModuleCat.{w} Λ) J K)]

/-- **The pullback as a map on `Ext`.** Let `Λ` be a ring, not necessarily commutative. Under the
isomorphisms `Extⁿ(Λ, F) ≃+ Hⁿ(F)` for the constant sheaves `Λ`, the pullback on cohomology is the
map induced by the exact functor `u^*` on sheaves of `Λ`-modules, precomposed with the isomorphism
`Λ ≅ u^* Λ`. -/
theorem Sheaf.extConstantEquivH_mapExtPrecomp [HasExt.{s₁} (Sheaf J (ModuleCat.{w} Λ))]
    [HasExt.{s₂} (Sheaf K (ModuleCat.{w} Λ))] {F : Sheaf J (ModuleCat.{w} Λ)} {n : ℕ}
    (x : Ext.{s₁} ((constantSheaf J (ModuleCat.{w} Λ)).obj (.of Λ Λ)) F n) :
    extConstantEquivH.{s₂, t₂} _ n ((u.sheafPullback (ModuleCat.{w} Λ) J K).mapExtPrecomp
        (u.sheafPullbackConstantSheafIso (ModuleCat.{w} Λ) J K (.of Λ Λ)).inv F n x) =
      H.pullbackModule.{t₁, t₂} K u F n (extConstantEquivH.{s₁, t₁} F n x) := by
  -- Both sides are given by composite functors, which `sheafComposeCompSheafPullback` compares.
  rw [H.pullbackModule_apply, extConstantEquivH_eq_mapExtPrecomp,
    extConstantEquivH_eq_mapExtPrecomp, H.pullback_eq_mapExtPrecomp, H.map_apply,
    Functor.mapExtPrecomp_mapExtPrecomp, Functor.mapExtPrecomp_mapExtPrecomp,
    ← u.sheafPullback_map_constantIntToForget Λ]
  exact (Functor.mapExtPrecomp_comp_mk₀_natTransApp _ _
    (u.sheafComposeCompSheafPullback J K (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})) x).symm

end Constant

end CategoryTheory
