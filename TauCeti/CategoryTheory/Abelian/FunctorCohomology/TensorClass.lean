/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import TauCeti.Algebra.Category.Grp.FunctorTensor
public import TauCeti.Algebra.Homology.Ext.Total
import TauCeti.Algebra.Homology.Ext.Presentation
import TauCeti.Algebra.Homology.Ext.SignComm
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.FlatPresentation

/-!
# Tensoring degree-two Ext classes between flat-valued functors

Given flat-valued functors `N, K : C ⥤ AddCommGrpCat` and `ξ ∈ Ext²(N, K)`, this file extends the
operation `(φ, S) ↦ S ⊗ φ^* ξ` from flat-valued `S` to arbitrary `S : D ⥤ AddCommGrpCat` by
resolving `N` twice with `CategoryTheory.Abelian.exists_flat_projective_shortExact` and commuting
arbitrary `TotalExt` classes past the two extension classes via
`CategoryTheory.Abelian.TotalExt.comp_degreeTwo_comm`.

## Main definitions and results

* `CategoryTheory.Abelian.TensorClassFamily`: families of classes in `Ext²(S ⊗ φ^* N, S ⊗ φ^* K)`.
* `CategoryTheory.Abelian.IsTensorClass`, `IsTensorClass.totalExt_eq_of_flat`,
  `IsTensorClass.totalExt_restrict`: compatibility with `TotalExt` classes, exact-functor tensoring
  on flat-valued `S`, and restriction along `ψ : E ⥤ D`.
* `CategoryTheory.Abelian.Ext.mapExactFunctor_extClass_comp_comp_mk₀`: exact-functor functoriality
  for a degree-two composite of two extension classes and a degree-zero morphism.
* `CategoryTheory.Abelian.exists_isTensorClass`: existence of a tensor-class family for every
  `ξ ∈ Ext²(N, K)` between flat-valued functors.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/TorsionTheories.lean` (`New.Variety.TensorClassFamily`,
`New.Variety.IsTensorClass`, `New.Variety.exists_isTensorClass`), generalized to arbitrary
universes `u, v, w, t` over `exists_flat_projective_shortExact` and `TotalExt.comp_degreeTwo_comm`.
-/

public section

open CategoryTheory Limits

universe t w v u

namespace CategoryTheory.Abelian

/-- A family of degree-two `Ext` classes in `Ext²(S ⊗ φ^* N, S ⊗ φ^* K)`, indexed by functors
`φ : D ⥤ C` and `S : D ⥤ AddCommGrpCat`. -/
abbrev TensorClassFamily {C : Type u} [Category.{v} C] (N K : C ⥤ AddCommGrpCat.{w}) :
    Type (max t (u + 1) (v + 1) (w + 1)) :=
  ∀ (D : Type u) [Category.{v} D] [HasExt.{t} (D ⥤ AddCommGrpCat.{w})]
    (φ : D ⥤ C) (S : D ⥤ AddCommGrpCat.{w}),
    Ext.{t} (((objectwiseTensor D).flip.obj (φ ⋙ N)).obj S)
      (((objectwiseTensor D).flip.obj (φ ⋙ K)).obj S) 2

/-- A family `h : TensorClassFamily N K` extends `(φ, S) ↦ S ⊗ φ^* ξ` from flat-valued `S` to all
functors `S`, compatibly with `TotalExt` classes between the functors `S` and with restriction. -/
structure IsTensorClass {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    {N K : C ⥤ AddCommGrpCat.{w}} [N.HasFlatValues] [K.HasFlatValues]
    (ξ : Ext.{t} N K 2) (h : TensorClassFamily.{t} N K) : Prop where
  /-- Naturality in `TotalExt` classes `y` from `S` to `S'`. -/
  comm (D : Type u) [Category.{v} D] [HasExt.{t} (D ⥤ AddCommGrpCat.{w})]
      [EnoughInjectives (D ⥤ AddCommGrpCat.{w})]
      (φ : D ⥤ C) (S S' : D ⥤ AddCommGrpCat.{w}) (y : TotalExt.{t} S S') :
    TotalExt.comp (TotalExt.map ((objectwiseTensor D).flip.obj (φ ⋙ N)) y)
        (DirectSum.of _ 2 (h D φ S')) =
      TotalExt.comp (DirectSum.of _ 2 (h D φ S))
        (TotalExt.map ((objectwiseTensor D).flip.obj (φ ⋙ K)) y)
  /-- Agreement with exact-functor restriction and tensoring when `S` has flat values. -/
  eq_of_flat (D : Type u) [Category.{v} D] [HasExt.{t} (D ⥤ AddCommGrpCat.{w})]
      (φ : D ⥤ C) (S : D ⥤ AddCommGrpCat.{w}) [S.HasFlatValues] :
    h D φ S =
      (ξ.mapExactFunctor ((Functor.whiskeringLeft D C AddCommGrpCat.{w}).obj φ)).mapExactFunctor
        ((objectwiseTensor D).obj S)
  /-- Compatibility with restriction along a further functor `ψ : E ⥤ D`. -/
  restrict (D : Type u) [Category.{v} D] [HasExt.{t} (D ⥤ AddCommGrpCat.{w})]
      (φ : D ⥤ C) (S : D ⥤ AddCommGrpCat.{w})
      (E : Type u) [Category.{v} E] [HasExt.{t} (E ⥤ AddCommGrpCat.{w})] (ψ : E ⥤ D) :
    (h D φ S).mapExactFunctor ((Functor.whiskeringLeft E D AddCommGrpCat.{w}).obj ψ) =
      h E (ψ ⋙ φ) (ψ ⋙ S)

section TotalExt

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
  {N K : C ⥤ AddCommGrpCat.{w}} [N.HasFlatValues] [K.HasFlatValues]
  {ξ : Ext.{t} N K 2} {h : TensorClassFamily.{t} N K}

/-- Total-`Ext` form of `IsTensorClass.eq_of_flat`. -/
theorem IsTensorClass.totalExt_eq_of_flat (hh : IsTensorClass ξ h)
    (D : Type u) [Category.{v} D] [HasExt.{t} (D ⥤ AddCommGrpCat.{w})]
    (φ : D ⥤ C) (S : D ⥤ AddCommGrpCat.{w}) [S.HasFlatValues] :
    DirectSum.of _ 2 (h D φ S) =
      TotalExt.map ((objectwiseTensor D).obj S)
        (TotalExt.map ((Functor.whiskeringLeft D C AddCommGrpCat.{w}).obj φ)
          (DirectSum.of _ 2 ξ)) := by
  rw [TotalExt.map_of, TotalExt.map_of, hh.eq_of_flat]; rfl

/-- Total-`Ext` form of `IsTensorClass.restrict`. -/
theorem IsTensorClass.totalExt_restrict (hh : IsTensorClass ξ h)
    (D : Type u) [Category.{v} D] [HasExt.{t} (D ⥤ AddCommGrpCat.{w})]
    (φ : D ⥤ C) (S : D ⥤ AddCommGrpCat.{w})
    (E : Type u) [Category.{v} E] [HasExt.{t} (E ⥤ AddCommGrpCat.{w})] (ψ : E ⥤ D) :
    TotalExt.map ((Functor.whiskeringLeft E D AddCommGrpCat.{w}).obj ψ)
        (DirectSum.of _ 2 (h D φ S)) =
      DirectSum.of _ 2 (h E (ψ ⋙ φ) (ψ ⋙ S)) := by
  rw [TotalExt.map_of, hh.restrict]; rfl

end TotalExt

/-- Mapping a degree-two `Ext` class factored as two extension classes and a degree-zero morphism
along an exact functor. -/
theorem Ext.mapExactFunctor_extClass_comp_comp_mk₀
    {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasExt.{t} 𝒜]
    {ℬ : Type*} [Category* ℬ] [Abelian ℬ] [HasExt.{w} ℬ]
    (Φ : 𝒜 ⥤ ℬ) [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
    {A₀ A₁ A₂ A₃ A₄ B₀ : 𝒜} {f₁ : A₂ ⟶ A₃} {g₁ : A₃ ⟶ A₄} {z₁ : f₁ ≫ g₁ = 0}
    {f₂ : A₀ ⟶ A₁} {g₂ : A₁ ⟶ A₂} {z₂ : f₂ ≫ g₂ = 0}
    (h₁ : (ShortComplex.mk f₁ g₁ z₁).ShortExact)
    (h₂ : (ShortComplex.mk f₂ g₂ z₂).ShortExact) (u : A₀ ⟶ B₀) :
    (h₁.extClass.comp (h₂.extClass.comp (Ext.mk₀ u) (add_zero 1)) rfl).mapExactFunctor Φ =
      (h₁.map_of_exact Φ).extClass.comp
        ((h₂.map_of_exact Φ).extClass.comp (Ext.mk₀ (Φ.map u)) (add_zero 1)) rfl := by
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_mk₀]

/-- Every degree-two class `ξ ∈ Ext²(N, K)` between flat-valued functors
`N, K : C ⥤ AddCommGrpCat` admits a `TensorClassFamily` satisfying `IsTensorClass`. -/
theorem exists_isTensorClass {C : Type u} [Category.{v} C]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})]
    {N K : C ⥤ AddCommGrpCat.{max u v w}} [N.HasFlatValues] [K.HasFlatValues]
    (ξ : Ext.{t} N K 2) :
    ∃ h : TensorClassFamily.{t} N K, IsTensorClass ξ h := by
  obtain ⟨N₁, P, f₁, p₁, hfp₁, hS₁, _, _, _⟩ := exists_flat_projective_shortExact N
  obtain ⟨N₂, P₁, f₂, p₂, hfp₂, hS₂, _, _, _⟩ := exists_flat_projective_shortExact N₁
  obtain ⟨η, hη⟩ := (TauCeti.precomp_extClass_bijective hS₁ K 0).surjective ξ
  obtain ⟨u, hu⟩ := TauCeti.homBoundary_surjective ℤ hS₂ K η
  have hξ : hS₁.extClass.comp (hS₂.extClass.comp (Ext.mk₀ u) (add_zero 1)) rfl = ξ := by
    rw [← TauCeti.homBoundary_apply ℤ hS₂ K u, hu]; exact hη
  have hS_tensor {D : Type u} [Category.{v} D] (φ : D ⥤ C)
      {T : ShortComplex (C ⥤ AddCommGrpCat.{max u v w})} (hT : T.ShortExact) [T.X₃.HasFlatValues]
      (S : D ⥤ AddCommGrpCat.{max u v w}) :
      ((ShortComplex.mk
          ((objectwiseTensor D).flip.map
            (((Functor.whiskeringLeft D C AddCommGrpCat.{max u v w}).obj φ).map T.f))
          ((objectwiseTensor D).flip.map
            (((Functor.whiskeringLeft D C AddCommGrpCat.{max u v w}).obj φ).map T.g))
          (by rw [← Functor.map_comp, ← Functor.map_comp, T.zero, Functor.map_zero,
            Functor.map_zero])).map
        ((evaluation _ _).obj S)).ShortExact := by
    have : (T.map ((Functor.whiskeringLeft D C _).obj φ)).X₃.HasFlatValues :=
      inferInstanceAs (φ ⋙ T.X₃).HasFlatValues
    exact objectwiseTensor.shortExact_map_obj
      (hT.map_of_exact ((Functor.whiskeringLeft D C AddCommGrpCat.{max u v w}).obj φ)) S
  refine ⟨fun D _ _ φ S ↦
      (hS_tensor φ hS₁ S).extClass.comp
        ((hS_tensor φ hS₂ S).extClass.comp
          (Ext.mk₀ (((objectwiseTensor D).flip.map (φ.whiskerLeft u)).app S)) (add_zero 1)) rfl,
    { comm := ?_, eq_of_flat := ?_, restrict := ?_ }⟩
  · intro D _ _ _ φ S S' y
    exact TotalExt.comp_degreeTwo_comm (hS_tensor φ hS₁) (hS_tensor φ hS₂)
      ((objectwiseTensor D).flip.map (φ.whiskerLeft u)) y
  · intro D _ _ φ S _
    rw [← hξ,
      Ext.mapExactFunctor_extClass_comp_comp_mk₀
        ((Functor.whiskeringLeft D C AddCommGrpCat.{max u v w}).obj φ) hS₁ hS₂ u,
      Ext.mapExactFunctor_extClass_comp_comp_mk₀ ((objectwiseTensor D).obj S)]
    rfl
  · intro D _ _ φ S E _ _ ψ
    exact Ext.mapExactFunctor_extClass_comp_comp_mk₀
      ((Functor.whiskeringLeft E D AddCommGrpCat.{max u v w}).obj ψ)
      (hS_tensor φ hS₁ S) (hS_tensor φ hS₂ S) _

end CategoryTheory.Abelian
