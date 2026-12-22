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

Given flat-valued functors `N, K : C ⥤ AddCommGrpCat.{max u v w}` on a category `C : Type u` with
`[Category.{v} C]`, this file proves that every degree-two class `ξ ∈ Ext²(N, K)` extends to a
family of classes in `Ext²(S ⊗ φ^* N, S ⊗ φ^* K)` indexed by categories `D : Type u` with
`[Category.{v} D]` and `[HasExt (D ⥤ AddCommGrpCat.{max u v w})]`, functors `φ : D ⥤ C`, and
arbitrary `S : D ⥤ AddCommGrpCat.{max u v w}`, compatible with `TotalExt` classes, exact-functor
tensoring on flat-valued `S`, and restriction (`CategoryTheory.Abelian.exists_isTensorClass`). This
allows tensoring degree-two classes, such as a first Chern class, with arbitrary (not necessarily
flat-valued) coefficient functors.

## Main definitions and results

* `CategoryTheory.Abelian.TensorClassFamily`: families of classes in `Ext²(S ⊗ φ^* N, S ⊗ φ^* K)`.
* `CategoryTheory.Abelian.IsTensorClass`, `IsTensorClass.totalExt_eq_of_flat`,
  `IsTensorClass.totalExt_restrict`: compatibility with `TotalExt` classes, exact-functor tensoring
  on flat-valued `S`, and restriction along `ψ : E ⥤ D`.
* `CategoryTheory.Abelian.exists_isTensorClass`: existence of a tensor-class family for every
  `ξ ∈ Ext²(N, K)` between flat-valued functors.

## Implementation notes

`exists_isTensorClass` resolves `N` twice by flat projective functors using
`CategoryTheory.Abelian.exists_flat_projective_shortExact`, factors `ξ` through the two extension
classes and a degree-zero morphism, and commutes arbitrary `TotalExt` classes past the resulting
short exact sequences via `CategoryTheory.Abelian.TotalExt.comp_degreeTwo_comm`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/TorsionTheories.lean` (`New.Variety.TensorClassFamily`,
`New.Variety.IsTensorClass`, `New.Variety.exists_isTensorClass`), generalized from `Type 1`
categories and `AddCommGrpCat.{1}` to categories `C, D : Type u` with `[Category.{v} _]`, functors
to `AddCommGrpCat.{w}` (specialized to `AddCommGrpCat.{max u v w}` in `exists_isTensorClass` to
match `exists_flat_projective_shortExact`), and `Ext` universe `t`.
-/

public section

open CategoryTheory Limits

universe t w v u

namespace CategoryTheory.Abelian

/-- A family of degree-two `Ext` classes in `Ext²(S ⊗ φ^* N, S ⊗ φ^* K)`, indexed by categories
`D : Type u` with `[Category.{v} D]` and `[HasExt.{t} (D ⥤ AddCommGrpCat.{w})]`, functors
`φ : D ⥤ C`, and functors `S : D ⥤ AddCommGrpCat.{w}`. -/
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
  rw [TotalExt.map_of, TotalExt.map_of, hh.eq_of_flat]
  -- `((objectwiseTensor D).flip.obj (φ ⋙ _)).obj S` and
  -- `((objectwiseTensor D).obj S).obj (((whiskeringLeft D C _).obj φ).obj _)` are definitionally
  -- equal (by `Functor.flip_obj_obj`), so the `DirectSum.of` indices match by `rfl`.
  rfl

/-- Total-`Ext` form of `IsTensorClass.restrict`. -/
theorem IsTensorClass.totalExt_restrict (hh : IsTensorClass ξ h)
    (D : Type u) [Category.{v} D] [HasExt.{t} (D ⥤ AddCommGrpCat.{w})]
    (φ : D ⥤ C) (S : D ⥤ AddCommGrpCat.{w})
    (E : Type u) [Category.{v} E] [HasExt.{t} (E ⥤ AddCommGrpCat.{w})] (ψ : E ⥤ D) :
    TotalExt.map ((Functor.whiskeringLeft E D AddCommGrpCat.{w}).obj ψ)
        (DirectSum.of _ 2 (h D φ S)) =
      DirectSum.of _ 2 (h E (ψ ⋙ φ) (ψ ⋙ S)) := by
  rw [TotalExt.map_of, hh.restrict]
  -- `((whiskeringLeft E D _).obj ψ).obj (((objectwiseTensor D).flip.obj (φ ⋙ _)).obj S)` is
  -- definitionally `((objectwiseTensor E).flip.obj ((ψ ⋙ φ) ⋙ _)).obj (ψ ⋙ S)`
  -- (by `Functor.whiskeringLeft_obj_obj`, `Functor.flip_obj_obj`, and
  -- `objectwiseTensor.comp_obj_obj`), so the `DirectSum.of` indices match.
  rfl

end TotalExt

/-- Every degree-two class `ξ ∈ Ext²(N, K)` between flat-valued functors
`N, K : C ⥤ AddCommGrpCat.{max u v w}` (where `C : Type u` and `[Category.{v} C]`) admits a
`TensorClassFamily` satisfying `IsTensorClass`. -/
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
  refine ⟨fun D _ _ φ S ↦
      (objectwiseTensor.shortExact_map_flip_evaluation φ hS₁ S).extClass.comp
        ((objectwiseTensor.shortExact_map_flip_evaluation φ hS₂ S).extClass.comp
          (Ext.mk₀ (((objectwiseTensor D).flip.map (φ.whiskerLeft u)).app S)) (add_zero 1)) rfl,
    { comm := ?_, eq_of_flat := ?_, restrict := ?_ }⟩
  · intro D _ _ _ φ S S' y
    exact TotalExt.comp_degreeTwo_comm
      (objectwiseTensor.shortExact_map_flip_evaluation φ hS₁)
      (objectwiseTensor.shortExact_map_flip_evaluation φ hS₂)
      ((objectwiseTensor D).flip.map (φ.whiskerLeft u)) y
  · intro D _ _ φ S _
    rw [← hξ]
    simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_mk₀]
    -- The flip-form evaluated complexes agree with the doubly mapped complexes by
    -- `objectwiseTensor.map_flip_evaluation_eq`.
    rfl
  · intro D _ _ φ S E _ _ ψ
    simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_mk₀]
    -- Restricting along `ψ` is definitionally associative with `φ` (`ψ ⋙ φ ⋙ _ = (ψ ⋙ φ) ⋙ _`)
    -- and commutes with `objectwiseTensor` (by `objectwiseTensor.comp_obj_obj` and
    -- `Functor.flip_obj_obj`).
    rfl

end CategoryTheory.Abelian
