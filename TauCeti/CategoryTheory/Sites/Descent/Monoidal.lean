/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import TauCeti.CategoryTheory.Bicategory.Functor.Cat.Monoidal

/-!
# Descent and tensor products

Let `F` be a monoidal pseudofunctor to `Cat` (`CategoryTheory.Pseudofunctor.IsMonoidal`), such as
the pullback of modules on schemes. Pullback of morphisms between pullbacks
(`CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom`) commutes with tensor products and
units. So the identifications of the pullbacks of the unit satisfy the cocycle condition, and the
tensor product of two families of transition morphisms satisfies the cocycle and unit conditions if
both families do.

## Main results

* `CategoryTheory.Pseudofunctor.pullHom_η_comp_ε`: `pullHom` preserves the identification of the
  pullbacks of the unit.
* `CategoryTheory.Pseudofunctor.pullHom_δ_comp_tensorHom_comp_μ`: `pullHom` commutes with tensor
  products.
* `CategoryTheory.Pseudofunctor.pullHom_η_comp_ε_comp_pullHom`: the cocycle condition for the
  identifications of the pullbacks of the unit.
* `CategoryTheory.Pseudofunctor.pullHom_δ_comp_tensorHom_comp_μ_comp_pullHom` and
  `CategoryTheory.Pseudofunctor.pullHom_δ_comp_tensorHom_comp_μ_eq_id`: tensor products preserve
  the cocycle and unit conditions.
-/

public section

namespace CategoryTheory

open Bicategory Opposite MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
  Functor.Monoidal

universe v v' u u'

namespace Pseudofunctor

open LocallyDiscreteOpToCat

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  [∀ X, MonoidalCategory (F.obj X)]
  [∀ {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y), (F.map f).toFunctor.Monoidal] [F.IsMonoidal]
  {X₁ X₂ Y Y' : C} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}

/-- The pullback of the identification of the pullbacks of the unit is again this identification. -/
@[simp]
lemma pullHom_η_comp_ε (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂)
    (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂) :
    pullHom (F := F) (η (F.map f₁.op.toLoc).toFunctor ≫ ε (F.map f₂.op.toLoc).toFunctor)
        g gf₁ gf₂ hgf₁ hgf₂ =
      η (F.map gf₁.op.toLoc).toFunctor ≫ ε (F.map gf₂.op.toLoc).toFunctor := by
  simp [pullHom]

/-- Pullback of morphisms between pullbacks commutes with tensor products. -/
@[simp]
lemma pullHom_δ_comp_tensorHom_comp_μ {M₁ N₁ : F.obj (.mk (op X₁))} {M₂ N₂ : F.obj (.mk (op X₂))}
    (φ : (F.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj M₂)
    (ψ : (F.map f₁.op.toLoc).toFunctor.obj N₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj N₂)
    (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂)
    (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂) :
    pullHom (δ (F.map f₁.op.toLoc).toFunctor M₁ N₁ ≫ (φ ⊗ₘ ψ) ≫
        μ (F.map f₂.op.toLoc).toFunctor M₂ N₂) g gf₁ gf₂ hgf₁ hgf₂ =
      δ (F.map gf₁.op.toLoc).toFunctor M₁ N₁ ≫
        (pullHom φ g gf₁ gf₂ hgf₁ hgf₂ ⊗ₘ pullHom ψ g gf₁ gf₂ hgf₁ hgf₂) ≫
        μ (F.map gf₂.op.toLoc).toFunctor M₂ N₂ := by
  simp only [pullHom, Functor.map_comp, Category.assoc]
  rw [mapComp'_hom_app_tensor_comp_map_δ_assoc, map_μ_comp_mapComp'_inv_app, ← μ_natural_assoc,
    μ_δ_assoc]
  simp only [tensorHom_comp_tensorHom_assoc]

/-- Tensor products preserve the unit condition: if the pullbacks of `φ` and `ψ` along `g` are
identities, then so is the pullback of their tensor product. -/
lemma pullHom_δ_comp_tensorHom_comp_μ_eq_id {X : C} {f₁ f₂ : Y ⟶ X} {M N : F.obj (.mk (op X))}
    {φ : (F.map f₁.op.toLoc).toFunctor.obj M ⟶ (F.map f₂.op.toLoc).toFunctor.obj M}
    {ψ : (F.map f₁.op.toLoc).toFunctor.obj N ⟶ (F.map f₂.op.toLoc).toFunctor.obj N}
    (g : Y' ⟶ Y) (gf : Y' ⟶ X) (h₁ : g ≫ f₁ = gf) (h₂ : g ≫ f₂ = gf)
    (hφ : pullHom φ g gf gf h₁ h₂ = 𝟙 _) (hψ : pullHom ψ g gf gf h₁ h₂ = 𝟙 _) :
    pullHom (δ (F.map f₁.op.toLoc).toFunctor M N ≫ (φ ⊗ₘ ψ) ≫
      μ (F.map f₂.op.toLoc).toFunctor M N) g gf gf h₁ h₂ = 𝟙 _ := by
  simp [hφ, hψ]

section Cocycle

variable {X₃ Y₁₂ Y₂₃ Y₁₃ T : C} {a₁ : Y₁₂ ⟶ X₁} {a₂ : Y₁₂ ⟶ X₂} {b₂ : Y₂₃ ⟶ X₂} {b₃ : Y₂₃ ⟶ X₃}
  {c₁ : Y₁₃ ⟶ X₁} {c₃ : Y₁₃ ⟶ X₃} (p₁₂ : T ⟶ Y₁₂) (p₂₃ : T ⟶ Y₂₃) (p₁₃ : T ⟶ Y₁₃)
  (q₁ : T ⟶ X₁) (q₂ : T ⟶ X₂) (q₃ : T ⟶ X₃) (ha₁ : p₁₂ ≫ a₁ = q₁) (ha₂ : p₁₂ ≫ a₂ = q₂)
  (hb₂ : p₂₃ ≫ b₂ = q₂) (hb₃ : p₂₃ ≫ b₃ = q₃) (hc₁ : p₁₃ ≫ c₁ = q₁) (hc₃ : p₁₃ ≫ c₃ = q₃)

/-- The identifications of the pullbacks of the unit satisfy the cocycle condition. -/
lemma pullHom_η_comp_ε_comp_pullHom :
    pullHom (F := F) (η (F.map a₁.op.toLoc).toFunctor ≫ ε (F.map a₂.op.toLoc).toFunctor)
        p₁₂ q₁ q₂ ha₁ ha₂ ≫
      pullHom (F := F) (η (F.map b₂.op.toLoc).toFunctor ≫ ε (F.map b₃.op.toLoc).toFunctor)
        p₂₃ q₂ q₃ hb₂ hb₃ =
    pullHom (F := F) (η (F.map c₁.op.toLoc).toFunctor ≫ ε (F.map c₃.op.toLoc).toFunctor)
      p₁₃ q₁ q₃ hc₁ hc₃ := by
  simp

/-- Tensor products preserve the cocycle condition: if `φ₁₂`, `φ₂₃`, `φ₁₃` satisfy it on `T`, and
`ψ₁₂`, `ψ₂₃`, `ψ₁₃` do, then so do their tensor products. -/
lemma pullHom_δ_comp_tensorHom_comp_μ_comp_pullHom {M₁ N₁ : F.obj (.mk (op X₁))}
    {M₂ N₂ : F.obj (.mk (op X₂))} {M₃ N₃ : F.obj (.mk (op X₃))}
    {φ₁₂ : (F.map a₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map a₂.op.toLoc).toFunctor.obj M₂}
    {φ₂₃ : (F.map b₂.op.toLoc).toFunctor.obj M₂ ⟶ (F.map b₃.op.toLoc).toFunctor.obj M₃}
    {φ₁₃ : (F.map c₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map c₃.op.toLoc).toFunctor.obj M₃}
    {ψ₁₂ : (F.map a₁.op.toLoc).toFunctor.obj N₁ ⟶ (F.map a₂.op.toLoc).toFunctor.obj N₂}
    {ψ₂₃ : (F.map b₂.op.toLoc).toFunctor.obj N₂ ⟶ (F.map b₃.op.toLoc).toFunctor.obj N₃}
    {ψ₁₃ : (F.map c₁.op.toLoc).toFunctor.obj N₁ ⟶ (F.map c₃.op.toLoc).toFunctor.obj N₃}
    (hφ : pullHom φ₁₂ p₁₂ q₁ q₂ ha₁ ha₂ ≫ pullHom φ₂₃ p₂₃ q₂ q₃ hb₂ hb₃ =
      pullHom φ₁₃ p₁₃ q₁ q₃ hc₁ hc₃)
    (hψ : pullHom ψ₁₂ p₁₂ q₁ q₂ ha₁ ha₂ ≫ pullHom ψ₂₃ p₂₃ q₂ q₃ hb₂ hb₃ =
      pullHom ψ₁₃ p₁₃ q₁ q₃ hc₁ hc₃) :
    pullHom (δ (F.map a₁.op.toLoc).toFunctor M₁ N₁ ≫ (φ₁₂ ⊗ₘ ψ₁₂) ≫
          μ (F.map a₂.op.toLoc).toFunctor M₂ N₂) p₁₂ q₁ q₂ ha₁ ha₂ ≫
        pullHom (δ (F.map b₂.op.toLoc).toFunctor M₂ N₂ ≫ (φ₂₃ ⊗ₘ ψ₂₃) ≫
          μ (F.map b₃.op.toLoc).toFunctor M₃ N₃) p₂₃ q₂ q₃ hb₂ hb₃ =
      pullHom (δ (F.map c₁.op.toLoc).toFunctor M₁ N₁ ≫ (φ₁₃ ⊗ₘ ψ₁₃) ≫
        μ (F.map c₃.op.toLoc).toFunctor M₃ N₃) p₁₃ q₁ q₃ hc₁ hc₃ := by
  simp [← hφ, ← hψ]

end Cocycle

end Pseudofunctor

end CategoryTheory
