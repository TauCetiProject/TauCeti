/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Pullback.Monoidal
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Module.CupProduct
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Module.Pullback.Basic

/-!
# Inverse images and cup products on the cohomology of sheaves of modules

Let `u : C ⥤ D` be a continuous functor between sites `(C, J)` and `(D, K)`, with inverse image
functors `u^*` on sheaves of `Λ`-modules and on abelian sheaves, where `Λ` is a commutative ring.
If `u` is final and `u^*` is exact on abelian sheaves, for example if `u` defines a morphism of
sites, there is a pullback `Hⁿ(F) → Hⁿ(u^* F)` on the cohomology of the underlying abelian sheaves,
`CategoryTheory.Sheaf.H.pullbackModule`.

Suppose moreover that `u^*` is exact on sheaves of `Λ`-modules. The comparison `u^* Λ ⟶ Λ` is an
isomorphism, since `u` is final, and the pullback corresponds to the map which `u^*` induces on the
groups `Extⁿ(Λ, F)`. If the comparisons `u^* (F ⊗ G) ⟶ u^* F ⊗ u^* G` are isomorphisms, then the
pullback is compatible with cup products. The first statement is deduced from the one for the
constant sheaf `Λ` (`CategoryTheory.Sheaf.extConstantEquivH_mapExtPrecomp`).

## Main declarations

* `CategoryTheory.Sheaf.extUnitEquivH_mapExtPrecomp`: the description of the pullback on
  `Extⁿ(Λ, F)`.
* `CategoryTheory.Sheaf.H.cup_pullbackModule`: its compatibility with cup products.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite Abelian

universe t₁ t₂ s₁ s₂ w v₁ v₂ u₁ u₂

attribute [local instance] Sheaf.monoidalCategory Sheaf.braidedCategory

namespace CategoryTheory.Sheaf

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {D : Type u₂} [Category.{v₂} D] {K : GrothendieckTopology D}
  (u : C ⥤ D) [u.IsContinuous J K] [u.Final] {Λ : Type w} [CommRing Λ]
  [(u.sheafPushforwardContinuous AddCommGrpCat.{w} J K).IsRightAdjoint]
  [(u.sheafPushforwardContinuous (ModuleCat.{w} Λ) J K).IsRightAdjoint]
  [HasSheafify J AddCommGrpCat.{w}] [HasSheafify J (ModuleCat.{w} Λ)]
  [HasSheafify K AddCommGrpCat.{w}] [HasSheafify K (ModuleCat.{w} Λ)]
  [(J.W (A := ModuleCat.{w} Λ)).IsMonoidal] [(K.W (A := ModuleCat.{w} Λ)).IsMonoidal]
  [HasExt.{t₁} (Sheaf J AddCommGrpCat.{w})] [HasExt.{t₂} (Sheaf K AddCommGrpCat.{w})]
  [EnoughInjectives (Sheaf J (ModuleCat.{w} Λ))] [EnoughInjectives (Sheaf K (ModuleCat.{w} Λ))]
  [PreservesFiniteLimits (u.sheafPullback AddCommGrpCat.{w} J K)]
  [PreservesFiniteLimits (u.sheafPullback (ModuleCat.{w} Λ) J K)]

/-- **The two pullbacks agree.** Under the isomorphisms `Extⁿ(Λ, F) ≃+ Hⁿ(F)`, the pullback on
cohomology is the map induced by the exact functor `u^*` on sheaves of `Λ`-modules, precomposed with
the isomorphism `Λ ≅ u^* Λ`. -/
theorem extUnitEquivH_mapExtPrecomp [HasExt.{s₁} (Sheaf J (ModuleCat.{w} Λ))]
    [HasExt.{s₂} (Sheaf K (ModuleCat.{w} Λ))] {F : Sheaf J (ModuleCat.{w} Λ)} {n : ℕ}
    (x : Ext.{s₁} (𝟙_ _) F n) :
    extUnitEquivH.{s₂, t₂} _ n ((u.sheafPullback (ModuleCat.{w} Λ) J K).mapExtPrecomp
        (inv (Functor.OplaxMonoidal.η (u.sheafPullback (ModuleCat.{w} Λ) J K))) F n x) =
      H.pullbackModule.{t₁, t₂} K u F n (extUnitEquivH.{s₁, t₁} F n x) := by
  rw [extUnitEquivH_eq_extConstantEquivH, extUnitEquivH_eq_extConstantEquivH,
    ← extConstantEquivH_mapExtPrecomp, Functor.mapExtPrecomp_mk₀_comp, Functor.mapExtPrecomp_apply,
    Functor.mapExtPrecomp_apply, Ext.mk₀_comp_mk₀_assoc]
  exact congrArg (fun c ↦ extConstantEquivH _ n ((Ext.mk₀ c).comp _ (zero_add n)))
    (u.tensorUnitIsoConstantSheaf_inv_comp_inv_sheafPullback_η (ModuleCat.{w} Λ) J K)

/-- **Cup products are compatible with inverse image.** For a morphism of sites given by
`u : C ⥤ D` whose inverse image commutes with tensor products of sheaves of `Λ`-modules, and for
classes `x ∈ Hⁱ(F)` and `y ∈ Hʲ(G)`, the comparison `u^* (F ⊗ G) ⟶ u^* F ⊗ u^* G` sends
`u^* (x ∪ y)` to `u^* x ∪ u^* y`. -/
theorem H.cup_pullbackModule
    [∀ F G, IsIso (Functor.OplaxMonoidal.δ (u.sheafPullback (ModuleCat.{w} Λ) J K) F G)]
    {F G : Sheaf J (ModuleCat.{w} Λ)} {i j n : ℕ} (h : i + j = n)
    (x : H.{t₁} ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj F) i)
    (y : H.{t₁} ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj G) j) :
    H.cup.{t₂} _ _ h (H.pullbackModule.{t₁, t₂} K u F i x)
        (H.pullbackModule.{t₁, t₂} K u G j y) =
      H.map ((sheafCompose K (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).map
        (Functor.OplaxMonoidal.δ (u.sheafPullback (ModuleCat.{w} Λ) J K) F G)) n
          (H.pullbackModule.{t₁, t₂} K u (F ⊗ G) n (H.cup.{t₁} F G h x y)) := by
  have := HasExt.standard (Sheaf J (ModuleCat.{w} Λ))
  have := HasExt.standard (Sheaf K (ModuleCat.{w} Λ))
  let P := u.sheafPullback (ModuleCat.{w} Λ) J K
  let : P.Monoidal := Functor.Monoidal.ofOplaxMonoidal P
  obtain ⟨x, rfl⟩ := (extUnitEquivH.{max u₁ v₁ (w + 1), t₁} F i).surjective x
  obtain ⟨y, rfl⟩ := (extUnitEquivH.{max u₁ v₁ (w + 1), t₁} G j).surjective y
  rw [← extUnitEquivH_cup,
    ← extUnitEquivH_mapExtPrecomp.{t₁, t₂, max u₁ v₁ (w + 1), max u₂ v₂ (w + 1)},
    ← extUnitEquivH_mapExtPrecomp.{t₁, t₂, max u₁ v₁ (w + 1), max u₂ v₂ (w + 1)},
    ← extUnitEquivH_mapExtPrecomp.{t₁, t₂, max u₁ v₁ (w + 1), max u₂ v₂ (w + 1)},
    ← extUnitEquivH_cup, ← extUnitEquivH_comp_mk₀]
  -- The unit comparison of the monoidal structure on `P` is by definition the inverse of `η P`.
  have hP := P.mapExtUnit_cup x y h
  refine congrArg _ (Eq.trans ?_ (congrArg (fun z ↦ z.comp (Ext.mk₀ (Functor.OplaxMonoidal.δ P F G))
    (add_zero n)) hP))
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Functor.Monoidal.μ_δ, Ext.comp_mk₀_id]
  rfl

end CategoryTheory.Sheaf
