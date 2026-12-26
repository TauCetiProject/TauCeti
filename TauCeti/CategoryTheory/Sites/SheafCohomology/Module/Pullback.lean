/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Pullback.Monoidal
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Module.CupProduct
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
import TauCeti.CategoryTheory.Limits.Final

/-!
# Inverse images and the cohomology of sheaves of modules

Let `u : C ⥤ D` be a continuous functor between sites `(C, J)` and `(D, K)`, with inverse image
functors `u^*` on sheaves of `Λ`-modules and on abelian sheaves. For a sheaf of `Λ`-modules `F` on
`(C, J)`, this file constructs the canonical morphism from the inverse image of the underlying
abelian sheaf of `F` to the underlying abelian sheaf of `u^* F`, natural in `F`. It is the morphism
adjoint to `F ⟶ u_* u^* F`.

If `u` is final and `u^*` is exact on abelian sheaves, for example if `u` defines a morphism of
sites, composing the pullback of cohomology of abelian sheaves with this morphism gives the pullback
`Hⁿ(F) → Hⁿ(u^* F)`, where `Hⁿ(F)` is the cohomology of the underlying abelian sheaf of `F`.

Suppose moreover that `Λ` is commutative and that `u^*` is exact on sheaves of `Λ`-modules. If the
comparison `u^* Λ ⟶ Λ` is an isomorphism, then the pullback corresponds to the map which `u^*`
induces on the groups `Extⁿ(Λ, F)`. If the comparisons `u^* (F ⊗ G) ⟶ u^* F ⊗ u^* G` are also
isomorphisms, then the pullback is compatible with cup products. The proof compares the morphisms
`ℤ ⟶ Λ` of abelian sheaves given by `1 ∈ Λ` (`CategoryTheory.Sheaf.intToForgetUnit`) on the two
sites.

## Main declarations

* `CategoryTheory.Functor.sheafPullbackForget`: the natural transformation between the two inverse
  images.
* `CategoryTheory.Functor.sheafPullback_map_intToForgetUnit`: compatibility of the morphisms
  `ℤ ⟶ Λ` with inverse image.
* `CategoryTheory.Sheaf.H.pullbackModule`: the pullback `Hⁿ(F) → Hⁿ(u^* F)`.
* `CategoryTheory.Sheaf.H.pullbackModule_map`: its naturality in `F`.
* `CategoryTheory.Sheaf.extUnitEquivH_mapExtPrecomp`: its description on `Extⁿ(Λ, F)`.
* `CategoryTheory.Sheaf.H.cup_pullbackModule`: its compatibility with cup products.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite Abelian

universe t₁ t₂ s₁ s₂ w v₁ v₂ u₁ u₂

attribute [local instance] Sheaf.monoidalCategory Sheaf.braidedCategory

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

namespace Sheaf

section Cohomology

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
  (H.map ((u.sheafPullbackForget J K Λ).app F) n).comp
    (H.pullback (u.sheafPullback AddCommGrpCat.{w} J K)
      (u.sheafPullbackConstantSheafIso AddCommGrpCat.{w} J K (.of (ULift.{w} ℤ))).inv _ n)

/-- The formula for the pullback on the cohomology of sheaves of modules. -/
lemma H.pullbackModule_apply {F : Sheaf J (ModuleCat.{w} Λ)} {n : ℕ}
    (x : H.{t₁} ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj F) n) :
    H.pullbackModule.{t₁, t₂} K u F n x = H.map ((u.sheafPullbackForget J K Λ).app F) n
      (H.pullback (u.sheafPullback AddCommGrpCat.{w} J K)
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
  have h := (u.sheafPullbackForget J K Λ).naturality φ
  rw [Functor.comp_map, Functor.comp_map] at h
  rw [H.pullbackModule_apply, H.pullbackModule_apply, H.pullback_naturality]
  simp only [H.map_apply, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, h]

end Cohomology

section Cup

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {D : Type u₂} [Category.{v₂} D] {K : GrothendieckTopology D}
  (u : C ⥤ D) [u.IsContinuous J K] [u.Final] {Λ : Type w} [CommRing Λ]
  [(u.sheafPushforwardContinuous AddCommGrpCat.{w} J K).IsRightAdjoint]
  [(u.sheafPushforwardContinuous (ModuleCat.{w} Λ) J K).IsRightAdjoint]
  [HasSheafify J AddCommGrpCat.{w}] [HasSheafify J (ModuleCat.{w} Λ)]
  [HasSheafify K AddCommGrpCat.{w}] [HasSheafify K (ModuleCat.{w} Λ)]
  [(J.W (A := ModuleCat.{w} Λ)).IsMonoidal] [(K.W (A := ModuleCat.{w} Λ)).IsMonoidal]
  [HasExt.{t₁} (Sheaf J AddCommGrpCat.{w})] [HasExt.{t₂} (Sheaf K AddCommGrpCat.{w})]
  [HasExt.{s₁} (Sheaf J (ModuleCat.{w} Λ))] [HasExt.{s₂} (Sheaf K (ModuleCat.{w} Λ))]
  [EnoughInjectives (Sheaf J (ModuleCat.{w} Λ))] [EnoughInjectives (Sheaf K (ModuleCat.{w} Λ))]
  [PreservesFiniteLimits (u.sheafPullback AddCommGrpCat.{w} J K)]
  [PreservesFiniteLimits (u.sheafPullback (ModuleCat.{w} Λ) J K)]
  [IsIso (Functor.OplaxMonoidal.η (u.sheafPullback (ModuleCat.{w} Λ) J K))]

/-- **The two pullbacks agree.** Under the isomorphisms `Extⁿ(Λ, F) ≃+ Hⁿ(F)`, the pullback on
cohomology is the map induced by the exact functor `u^*` on sheaves of `Λ`-modules, precomposed with
the isomorphism `Λ ≅ u^* Λ`. -/
theorem extUnitEquivH_mapExtPrecomp {F : Sheaf J (ModuleCat.{w} Λ)} {n : ℕ}
    (x : Ext.{s₁} (𝟙_ _) F n) :
    extUnitEquivH.{s₂, t₂} _ n ((u.sheafPullback (ModuleCat.{w} Λ) J K).mapExtPrecomp
        (inv (Functor.OplaxMonoidal.η (u.sheafPullback (ModuleCat.{w} Λ) J K))) F n x) =
      H.pullbackModule.{t₁, t₂} K u F n (extUnitEquivH.{s₁, t₁} F n x) := by
  let U := sheafCompose K (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})
  let κ := u.sheafPullbackForget J K Λ
  let η := Functor.OplaxMonoidal.η (u.sheafPullback (ModuleCat.{w} Λ) J K)
  -- The two morphisms `ℤ ⟶ u^* Λ` obtained from `1 ∈ Λ` on the two sites agree.
  have hη : U.map η ≫ U.map (inv η) = 𝟙 _ := by
    rw [← Functor.map_comp, IsIso.hom_inv_id, U.map_id]
  have h : intToForgetUnit K Λ ≫ U.map (inv η) =
      ((u.sheafPullbackConstantSheafIso AddCommGrpCat.{w} J K (.of (ULift.{w} ℤ))).inv ≫
        (u.sheafPullback AddCommGrpCat.{w} J K).map (intToForgetUnit J Λ)) ≫ κ.app _ := by
    refine (congrArg (· ≫ U.map _)
      (u.sheafPullback_map_intToForgetUnit (J := J) (K := K) Λ)).symm.trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ?_))
    exact (congrArg (κ.app _ ≫ ·) hη).trans (Category.comp_id _)
  -- Exchange the class of `x` with the natural transformation `κ`.
  have hκ := x.mapExactFunctor_comp_mk₀_natTransApp κ
  rw [Ext.comp_mapExactFunctor, Ext.comp_mapExactFunctor] at hκ
  -- Write both sides as composites of degree `0` classes with the images of `x`.
  rw [H.pullbackModule_apply, extUnitEquivH_apply, extUnitEquivH_apply,
    Functor.mapExtPrecomp_apply, H.pullback_apply, H.map_apply]
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  -- Collapse the degree `0` classes, and compare them by `h`.
  rw [Ext.mk₀_comp_mk₀_assoc, h, ← Ext.mk₀_comp_mk₀_assoc, ← hκ, Ext.mk₀_comp_mk₀_assoc,
    Ext.comp_assoc_of_third_deg_zero]

/-- **Cup products are compatible with inverse image.** For a morphism of sites given by
`u : C ⥤ D` whose inverse image commutes with tensor products of sheaves of `Λ`-modules, and for
classes `x ∈ Hⁱ(F)` and `y ∈ Hʲ(G)`, the comparison `u^* (F ⊗ G) ⟶ u^* F ⊗ u^* G` sends
`u^* (x ∪ y)` to `u^* x ∪ u^* y`. -/
theorem H.cup_pullbackModule
    [∀ F G, IsIso (Functor.OplaxMonoidal.δ (u.sheafPullback (ModuleCat.{w} Λ) J K) F G)]
    {F G : Sheaf J (ModuleCat.{w} Λ)} {i j n : ℕ} (h : i + j = n)
    (x : H.{t₁} ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj F) i)
    (y : H.{t₁} ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj G) j) :
    H.cup.{s₂, t₂} _ _ h (H.pullbackModule.{t₁, t₂} K u F i x)
        (H.pullbackModule.{t₁, t₂} K u G j y) =
      H.map ((sheafCompose K (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).map
        (Functor.OplaxMonoidal.δ (u.sheafPullback (ModuleCat.{w} Λ) J K) F G)) n
          (H.pullbackModule.{t₁, t₂} K u (F ⊗ G) n (H.cup.{s₁, t₁} F G h x y)) := by
  let P := u.sheafPullback (ModuleCat.{w} Λ) J K
  let : P.Monoidal := Functor.Monoidal.ofOplaxMonoidal P
  obtain ⟨x, rfl⟩ := (extUnitEquivH.{s₁, t₁} F i).surjective x
  obtain ⟨y, rfl⟩ := (extUnitEquivH.{s₁, t₁} G j).surjective y
  rw [← extUnitEquivH_cup, ← extUnitEquivH_mapExtPrecomp.{t₁, t₂, s₁, s₂},
    ← extUnitEquivH_mapExtPrecomp.{t₁, t₂, s₁, s₂}, ← extUnitEquivH_mapExtPrecomp.{t₁, t₂, s₁, s₂},
    ← extUnitEquivH_cup, ← extUnitEquivH_comp_mk₀]
  -- The unit comparison of the monoidal structure on `P` is by definition the inverse of `η P`.
  have hP := P.mapExtUnit_cup.{s₁, s₂} x y h
  refine congrArg _ (Eq.trans ?_ (congrArg (fun z ↦ z.comp (Ext.mk₀ (Functor.OplaxMonoidal.δ P F G))
    (add_zero n)) hP))
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Functor.Monoidal.μ_δ, Ext.comp_mk₀_id]
  rfl

end Cup

end Sheaf

end CategoryTheory
