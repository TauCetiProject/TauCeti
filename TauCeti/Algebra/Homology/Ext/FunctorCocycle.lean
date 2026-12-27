/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import TauCeti.Algebra.Homology.Ext.Total
public import TauCeti.CategoryTheory.Preadditive.FunctorCocycle

/-!
# `Ext¹` extension classes of 1-cocycles of functors

Given a 1-cocycle `D : TauCeti.FunctorCocycle F G` between functors `F, G : C ⥤ 𝒜` into an
abelian category `𝒜` with `[HasExt (C ⥤ 𝒜)]`, its twisted short exact sequence `D.extension`
defines classes `D.extClass ∈ Ext¹(F, G)` and `D.totalExtClass ∈ TotalExt F G`. This file
establishes comparison with arbitrary short exact sequences via objectwise sections, naturality
under intertwining natural transformations, coboundary vanishing, and compatibility with
restriction along `φ : C' ⥤ C` and with pushing along an exact functor `L : 𝒜 ⥤ ℬ`.

## Main definitions and results

* `TauCeti.FunctorCocycle.extClass`, `TauCeti.FunctorCocycle.totalExtClass`: the
  extension class of a 1-cocycle in `Ext¹(F, G)` and in `TotalExt F G`.
* `TauCeti.FunctorCocycle.extClass_comp_mk₀`: comparison with an arbitrary short exact
  sequence `S` via an objectwise section whose failure of naturality is measured by `D`.
* `TauCeti.FunctorCocycle.extClass_naturality`, `TauCeti.FunctorCocycle.totalExtClass_naturality`:
  naturality of `D.extClass` and `D.totalExtClass` under natural transformations intertwining two
  1-cocycles.
* `TauCeti.FunctorCocycle.precomp_extClass`: the class of `D.precomp α` is the pullback of
  `D.extClass` along `α`.
* `TauCeti.FunctorCocycle.mapExactFunctor_extClass_whiskeringLeft`,
  `TauCeti.FunctorCocycle.map_totalExtClass_whiskeringLeft`: compatibility of `D.extClass` and
  `D.totalExtClass` with restriction along a functor `φ : C' ⥤ C`.
* `TauCeti.FunctorCocycle.mapExactFunctor_extClass_whiskeringRight`,
  `TauCeti.FunctorCocycle.map_totalExtClass_whiskeringRight`: for `L` exact, the classes of
  `D.whiskerRight L` are the images of `D.extClass` and `D.totalExtClass`.
* `TauCeti.FunctorCocycle.mk₀_comp_extClass_eq_zero_of_coboundary`: pullback of `D.extClass`
  along a coboundary trivialization vanishes.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
`src/Lib/PadicComparison/HodgeTate/ExtCocycles.lean` (`New.Variety.Cocycle.cohomClass`,
`cohomClass_comp_eq_extClass`, `cohomClass_naturality`, `map_cohomClass_restrict`) and
`src/Lib/Cohomology/ProjectiveLine/ChernClass.lean`
(`New.Variety.map_etaClass_eq_zero_of_coboundary`). `mk₀_comp_extClass_eq_zero_of_coboundary` is
adapted from https://github.com/TauCetiProject/TauCeti/pull/52087 (weiwensangsang).
-/

public section

open CategoryTheory Limits Abelian

universe w w' v₁ u₁ v₂ u₂ v₃ u₃

namespace TauCeti.FunctorCocycle

variable {C : Type u₁} [Category.{v₁} C] {𝒜 : Type u₂} [Category.{v₂} 𝒜] [Abelian 𝒜]
  {F G : C ⥤ 𝒜} (D : FunctorCocycle F G) [HasExt.{w} (C ⥤ 𝒜)]

/-- The class in `Ext¹(F, G)` of the extension attached to a 1-cocycle `D`. -/
noncomputable def extClass : Ext.{w} F G 1 := D.shortExact_extension.extClass

/-- Defining equation of `FunctorCocycle.extClass`. -/
theorem extClass_def : D.extClass = D.shortExact_extension.extClass := by
  simp [extClass]

/-- The class in `TotalExt F G` (in degree `1`) of the extension attached to a 1-cocycle `D`. -/
noncomputable def totalExtClass : TotalExt.{w} F G := DirectSum.of _ 1 D.extClass

/-- Defining equation of `FunctorCocycle.totalExtClass`. -/
@[simp]
theorem totalExtClass_def : D.totalExtClass = DirectSum.of _ 1 D.extClass := by
  simp [totalExtClass]

/-- Comparison of `D.extClass` with the extension class of a short exact sequence `S` via an
objectwise section `σ c : F.obj c ⟶ S.X₂.obj c` whose failure of naturality is measured by `D`. -/
theorem extClass_comp_mk₀ {S : ShortComplex (C ⥤ 𝒜)} (hS : S.ShortExact)
    (α : F ⟶ S.X₃) (β : G ⟶ S.X₁) (σ : ∀ c : C, F.obj c ⟶ S.X₂.obj c)
    (h_lift : ∀ c : C, σ c ≫ S.g.app c = α.app c)
    (h_cocycle : ∀ {c d : C} (f : c ⟶ d),
      σ c ≫ S.X₂.map f = D.component f ≫ β.app d ≫ S.f.app d + F.map f ≫ σ d) :
    D.extClass.comp (Ext.mk₀ β) (add_zero 1) = (Ext.mk₀ α).comp hS.extClass (zero_add 1) := by
  let τ : D.extensionFunctor ⟶ S.X₂ := D.extensionDesc (β ≫ S.f) σ h_cocycle
  have h_left : β ≫ S.f = D.extension.f ≫ τ := (D.extensionInl_comp_extensionDesc _ _ _).symm
  have h_right : τ ≫ S.g = D.extension.g ≫ α :=
    D.extensionFunctor_hom_ext
      (by simp [τ, S.zero])
      (fun c ↦ by simp [τ, h_lift])
  rw [extClass_def]
  exact D.shortExact_extension.extClass_naturality hS ⟨β, τ, α, h_left, h_right⟩

/-- Naturality of `D.extClass` under natural transformations intertwining two 1-cocycles. -/
theorem extClass_naturality {F' G' : C ⥤ 𝒜} (D' : FunctorCocycle F' G')
    (α : F ⟶ F') (β : G ⟶ G')
    (h_comm : ∀ {c d : C} (f : c ⟶ d), α.app c ≫ D'.component f = D.component f ≫ β.app d) :
    D.extClass.comp (Ext.mk₀ β) (add_zero 1) = (Ext.mk₀ α).comp D'.extClass (zero_add 1) := by
  rw [D'.extClass_def]
  refine D.extClass_comp_mk₀ D'.shortExact_extension α β (fun c ↦ α.app c ≫ D'.extensionInr c)
    (fun c ↦ by simp) fun {c d} f ↦ ?_
  simp only [Category.assoc, D'.extensionInr_comp_map, Preadditive.comp_add,
    reassoc_of% (h_comm f), ← α.naturality_assoc]

/-- The class of `D.precomp α` is the pullback of the class of `D` along `α`. -/
theorem precomp_extClass {F' : C ⥤ 𝒜} (α : F' ⟶ F) :
    (D.precomp α).extClass = (Ext.mk₀ α).comp D.extClass (zero_add 1) := by
  have h := (D.precomp α).extClass_naturality D α (𝟙 G) fun f ↦ by
    rw [precomp_component, NatTrans.id_app, Category.comp_id]
  rwa [Ext.comp_mk₀_id] at h

/-- Restricting `D.extClass` along a functor `φ : C' ⥤ C` gives `(D.whiskerLeft φ).extClass`. -/
theorem mapExactFunctor_extClass_whiskeringLeft {C' : Type u₃} [Category.{v₃} C']
    [HasExt.{w'} (C' ⥤ 𝒜)] (φ : C' ⥤ C) :
    D.extClass.mapExactFunctor ((Functor.whiskeringLeft C' C 𝒜).obj φ) =
      (D.whiskerLeft φ).extClass := by
  have h := (D.whiskerLeft φ).extClass_comp_mk₀
    (D.shortExact_extension.map_of_exact ((Functor.whiskeringLeft C' C 𝒜).obj φ))
    (𝟙 _) (𝟙 _) (fun c ↦ D.extensionInr (φ.obj c))
    (fun c ↦ by simp)
    (fun {c d} f ↦ by simpa using D.extensionInr_comp_map (φ.map f))
  simpa [extClass_def, Ext.mapExactFunctor_extClass] using h.symm

/-- Pushing `D.extClass` along an exact functor `L` gives `(D.whiskerRight L).extClass`. -/
theorem mapExactFunctor_extClass_whiskeringRight {ℬ : Type u₃} [Category.{v₃} ℬ] [Abelian ℬ]
    [HasExt.{w'} (C ⥤ ℬ)] (L : 𝒜 ⥤ ℬ) [L.Additive]
    [PreservesFiniteLimits ((Functor.whiskeringRight C 𝒜 ℬ).obj L)]
    [PreservesFiniteColimits ((Functor.whiskeringRight C 𝒜 ℬ).obj L)] :
    D.extClass.mapExactFunctor ((Functor.whiskeringRight C 𝒜 ℬ).obj L) =
      (D.whiskerRight L).extClass := by
  have h := (D.whiskerRight L).extClass_comp_mk₀
    (D.shortExact_extension.map_of_exact ((Functor.whiskeringRight C 𝒜 ℬ).obj L))
    (𝟙 _) (𝟙 _) (fun c ↦ L.map (D.extensionInr c))
    (fun c ↦ by simp [← L.map_comp])
    (fun {c d} f ↦ by simpa using congrArg L.map (D.extensionInr_comp_map f))
  simpa [extClass_def, Ext.mapExactFunctor_extClass] using h.symm

/-- Naturality of `D.totalExtClass` under natural transformations intertwining two 1-cocycles. -/
theorem totalExtClass_naturality {F' G' : C ⥤ 𝒜} (D' : FunctorCocycle F' G')
    (α : F ⟶ F') (β : G ⟶ G')
    (h_comm : ∀ {c d : C} (f : c ⟶ d), α.app c ≫ D'.component f = D.component f ≫ β.app d) :
    TotalExt.comp D.totalExtClass (TotalExt.mk₀ β) =
      TotalExt.comp (TotalExt.mk₀ α) D'.totalExtClass := by
  rw [totalExtClass_def, D'.totalExtClass_def, TotalExt.mk₀, TotalExt.mk₀,
    TotalExt.comp_of_of (h := add_zero 1), TotalExt.comp_of_of (h := zero_add 1)]
  exact congrArg (DirectSum.of _ 1) (D.extClass_naturality D' α β h_comm)

/-- Restricting `D.totalExtClass` along a functor `φ : C' ⥤ C` gives
`(D.whiskerLeft φ).totalExtClass`. -/
theorem map_totalExtClass_whiskeringLeft {C' : Type u₃} [Category.{v₃} C']
    [HasExt.{w'} (C' ⥤ 𝒜)] (φ : C' ⥤ C) :
    TotalExt.map ((Functor.whiskeringLeft C' C 𝒜).obj φ) D.totalExtClass =
      (D.whiskerLeft φ).totalExtClass := by
  rw [totalExtClass_def, (D.whiskerLeft φ).totalExtClass_def, TotalExt.map_of,
    D.mapExactFunctor_extClass_whiskeringLeft φ]
  dsimp only [Functor.whiskeringLeft_obj_obj]

/-- Pushing `D.totalExtClass` along an exact functor `L` gives
`(D.whiskerRight L).totalExtClass`. -/
theorem map_totalExtClass_whiskeringRight {ℬ : Type u₃} [Category.{v₃} ℬ] [Abelian ℬ]
    [HasExt.{w'} (C ⥤ ℬ)] (L : 𝒜 ⥤ ℬ) [L.Additive]
    [PreservesFiniteLimits ((Functor.whiskeringRight C 𝒜 ℬ).obj L)]
    [PreservesFiniteColimits ((Functor.whiskeringRight C 𝒜 ℬ).obj L)] :
    TotalExt.map ((Functor.whiskeringRight C 𝒜 ℬ).obj L) D.totalExtClass =
      (D.whiskerRight L).totalExtClass := by
  rw [totalExtClass_def, (D.whiskerRight L).totalExtClass_def, TotalExt.map_of,
    D.mapExactFunctor_extClass_whiskeringRight L]
  dsimp only [Functor.whiskeringRight_obj_obj]

/-- If `α : F' ⟶ F` trivializes a 1-cocycle `D` as a coboundary via maps
`u c : F'.obj c ⟶ G.obj c` (`u c ≫ G.map f = α.app c ≫ D.component f + F'.map f ≫ u d`), then
pulling back `D.extClass` along `α` vanishes in `Ext¹(F', G)`. -/
theorem mk₀_comp_extClass_eq_zero_of_coboundary {F' : C ⥤ 𝒜} (α : F' ⟶ F)
    (u : ∀ c : C, F'.obj c ⟶ G.obj c)
    (hu : ∀ {c d : C} (f : c ⟶ d),
      u c ≫ G.map f = α.app c ≫ D.component f + F'.map f ≫ u d) :
    (Ext.mk₀ α).comp D.extClass (zero_add 1) = 0 := by
  let s : F' ⟶ D.extensionFunctor :=
    { app c := -u c ≫ D.extensionInl.app c + α.app c ≫ D.extensionInr c
      naturality c d f := by
        simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.neg_comp,
          Preadditive.comp_neg, Category.assoc, D.extensionInr_comp_map,
          ← D.extensionInl.naturality, ← α.naturality_assoc]
        rw [reassoc_of% hu f]
        simp only [Preadditive.add_comp, Category.assoc]
        abel }
  have hs : s ≫ D.extension.g = α := by
    refine NatTrans.ext <| funext fun c ↦ ?_
    have hinl : D.extensionInl.app c ≫ D.extensionSnd.app c = 0 :=
      NatTrans.congr_app D.extensionInl_comp_extensionSnd c
    simp only [NatTrans.comp_app, s, Preadditive.add_comp, Preadditive.neg_comp, Category.assoc,
      hinl, D.extensionInr_comp_extensionSnd, comp_zero, neg_zero, zero_add, Category.comp_id]
  rw [← hs, ← Ext.mk₀_comp_mk₀, FunctorCocycle.extClass_def,
    Ext.comp_assoc (Ext.mk₀ s) (Ext.mk₀ D.extension.g) D.shortExact_extension.extClass
      (zero_add 0) (zero_add 1) (zero_add 1),
    D.shortExact_extension.comp_extClass, Ext.comp_zero]

end TauCeti.FunctorCocycle
