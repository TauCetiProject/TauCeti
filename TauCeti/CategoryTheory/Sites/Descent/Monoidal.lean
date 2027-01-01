/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import TauCeti.CategoryTheory.Bicategory.Functor.Cat.Monoidal

/-!
# Descent and tensor products

Let `F` be a monoidal pseudofunctor to `Cat` (`CategoryTheory.Pseudofunctor.IsMonoidal`), such as
the pullback of modules on schemes. Pullback of morphisms between pullbacks
(`CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom`) commutes with tensor products and
units. So the identifications of the pullbacks of the unit satisfy the cocycle condition, and the
tensor product of two families of transition morphisms satisfies the cocycle and unit conditions if
both families do.

Hence the descent data for `F` along a family of morphisms form a monoidal category, with the tensor
product computed over each member of the family, and sending an object to its canonical descent
datum is a strong monoidal functor. If the fibres and pullback functors of `F` are braided, so are
the category of descent data and this functor.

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
* The instances `CategoryTheory.Pseudofunctor.DescentData.monoidalCategory` and
  `CategoryTheory.Pseudofunctor.DescentData.braidedCategory` on descent data, and the monoidal and
  braided structures `CategoryTheory.Pseudofunctor.toDescentDataMonoidal` and
  `CategoryTheory.Pseudofunctor.toDescentDataBraided` of `F.toDescentData f`.
-/

public section

namespace CategoryTheory

open Bicategory Opposite MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
  Functor.Monoidal

universe t v v' u u'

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

/-! ### Morphisms between the values of two monoidal functors -/

section Transition

variable {A₁ A₂ D : Type*} [Category* A₁] [Category* A₂] [Category* D] [MonoidalCategory A₁]
  [MonoidalCategory A₂] [MonoidalCategory D] (G₁ : A₁ ⥤ D) (G₂ : A₂ ⥤ D) [G₁.Monoidal]
  [G₂.Monoidal]

private lemma map_tensorHom_comp_transition {M N M' N' : A₁} {P Q P' Q' : A₂} (a : M ⟶ M')
    (b : N ⟶ N') (c : P ⟶ P') (d : Q ⟶ Q') {φ : G₁.obj M ⟶ G₂.obj P} {φ' : G₁.obj M' ⟶ G₂.obj P'}
    {ψ : G₁.obj N ⟶ G₂.obj Q} {ψ' : G₁.obj N' ⟶ G₂.obj Q'}
    (h : G₁.map a ≫ φ' = φ ≫ G₂.map c) (h' : G₁.map b ≫ ψ' = ψ ≫ G₂.map d) :
    G₁.map (a ⊗ₘ b) ≫ δ G₁ M' N' ≫ (φ' ⊗ₘ ψ') ≫ μ G₂ P' Q' =
      (δ G₁ M N ≫ (φ ⊗ₘ ψ) ≫ μ G₂ P Q) ≫ G₂.map (c ⊗ₘ d) := by
  simp only [Category.assoc, ← μ_natural, ← δ_natural_assoc, tensorHom_comp_tensorHom_assoc, h, h']

private lemma map_whiskerLeft_comp_transition (M : A₁) (P : A₂) {N N' : A₁} {Q Q' : A₂}
    {b : N ⟶ N'} {d : Q ⟶ Q'} (φ : G₁.obj M ⟶ G₂.obj P) {ψ : G₁.obj N ⟶ G₂.obj Q}
    {ψ' : G₁.obj N' ⟶ G₂.obj Q'} (h : G₁.map b ≫ ψ' = ψ ≫ G₂.map d) :
    G₁.map (M ◁ b) ≫ δ G₁ M N' ≫ (φ ⊗ₘ ψ') ≫ μ G₂ P Q' =
      (δ G₁ M N ≫ (φ ⊗ₘ ψ) ≫ μ G₂ P Q) ≫ G₂.map (P ◁ d) := by
  simpa only [id_tensorHom] using
    map_tensorHom_comp_transition G₁ G₂ (𝟙 M) b (𝟙 P) d (φ := φ) (φ' := φ) (by simp) h

private lemma map_whiskerRight_comp_transition (N : A₁) (Q : A₂) {M M' : A₁} {P P' : A₂}
    {a : M ⟶ M'} {c : P ⟶ P'} {φ : G₁.obj M ⟶ G₂.obj P} {φ' : G₁.obj M' ⟶ G₂.obj P'}
    (ψ : G₁.obj N ⟶ G₂.obj Q) (h : G₁.map a ≫ φ' = φ ≫ G₂.map c) :
    G₁.map (a ▷ N) ≫ δ G₁ M' N ≫ (φ' ⊗ₘ ψ) ≫ μ G₂ P' Q =
      (δ G₁ M N ≫ (φ ⊗ₘ ψ) ≫ μ G₂ P Q) ≫ G₂.map (c ▷ Q) := by
  simpa only [tensorHom_id] using
    map_tensorHom_comp_transition G₁ G₂ a (𝟙 N) c (𝟙 Q) (ψ := ψ) (ψ' := ψ) h (by simp)

private lemma map_associator_comp_transition {M N P : A₁} {M' N' P' : A₂}
    (φ : G₁.obj M ⟶ G₂.obj M') (ψ : G₁.obj N ⟶ G₂.obj N') (χ : G₁.obj P ⟶ G₂.obj P') :
    G₁.map (α_ M N P).hom ≫
        δ G₁ M (N ⊗ P) ≫ (φ ⊗ₘ (δ G₁ N P ≫ (ψ ⊗ₘ χ) ≫ μ G₂ N' P')) ≫ μ G₂ M' (N' ⊗ P') =
      (δ G₁ (M ⊗ N) P ≫ ((δ G₁ M N ≫ (φ ⊗ₘ ψ) ≫ μ G₂ M' N') ⊗ₘ χ) ≫ μ G₂ (M' ⊗ N') P') ≫
        G₂.map (α_ M' N' P').hom := by
  rw [← whiskerLeft_comp_tensorHom, ← tensorHom_comp_whiskerLeft, ← whiskerRight_comp_tensorHom,
    ← tensorHom_comp_whiskerRight]
  simp only [Category.assoc, Functor.LaxMonoidal.associativity,
    ← Functor.OplaxMonoidal.associativity_assoc, MonoidalCategory.associator_naturality_assoc]

private lemma map_leftUnitor_comp_transition {M : A₁} {M' : A₂} (φ : G₁.obj M ⟶ G₂.obj M') :
    G₁.map (λ_ M).hom ≫ φ =
      (δ G₁ (𝟙_ A₁) M ≫ ((η G₁ ≫ ε G₂) ⊗ₘ φ) ≫ μ G₂ (𝟙_ A₂) M') ≫ G₂.map (λ_ M').hom := by
  rw [← left_unitality_hom, tensorHom_def', MonoidalCategory.comp_whiskerRight]
  simp only [Category.assoc, ← Functor.LaxMonoidal.left_unitality]
  rw [MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.leftUnitor_naturality]

private lemma map_rightUnitor_comp_transition {M : A₁} {M' : A₂} (φ : G₁.obj M ⟶ G₂.obj M') :
    G₁.map (ρ_ M).hom ≫ φ =
      (δ G₁ M (𝟙_ A₁) ≫ (φ ⊗ₘ (η G₁ ≫ ε G₂)) ≫ μ G₂ M' (𝟙_ A₂)) ≫ G₂.map (ρ_ M').hom := by
  rw [← right_unitality_hom, tensorHom_def, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc, ← Functor.LaxMonoidal.right_unitality]
  rw [← MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.rightUnitor_naturality]

end Transition

private lemma map_braiding_comp_transition {A₁ A₂ D : Type*} [Category* A₁] [Category* A₂]
    [Category* D] [MonoidalCategory A₁] [MonoidalCategory A₂] [MonoidalCategory D]
    [BraidedCategory A₁] [BraidedCategory A₂] [BraidedCategory D] (G₁ : A₁ ⥤ D) (G₂ : A₂ ⥤ D)
    [G₁.Braided] [G₂.Braided] {M N : A₁} {M' N' : A₂} (φ : G₁.obj M ⟶ G₂.obj M')
    (ψ : G₁.obj N ⟶ G₂.obj N') :
    G₁.map (β_ M N).hom ≫ δ G₁ N M ≫ (ψ ⊗ₘ φ) ≫ μ G₂ N' M' =
      (δ G₁ M N ≫ (φ ⊗ₘ ψ) ≫ μ G₂ M' N') ≫ G₂.map (β_ M' N').hom := by
  simp [Functor.map_braiding]

/-! ### The tensor product of descent data -/

namespace DescentData

section Monoidal

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S} [∀ X, MonoidalCategory (F.obj X)]
  [∀ {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y), (F.map f).toFunctor.Monoidal] [F.IsMonoidal]

/-- The tensor product of descent data is computed over each member of the family. The transition
morphisms are the tensor products of the transition morphisms, read through the tensor comparisons
of the pullback functors, and those of the unit are the identifications of the pullbacks of the
unit. -/
@[simps]
instance monoidalCategoryStruct : MonoidalCategoryStruct (F.DescentData f) where
  tensorObj D E :=
    { obj i := D.obj i ⊗ E.obj i
      hom _ q _ _ f₁ f₂ h₁ h₂ := δ (F.map f₁.op.toLoc).toFunctor _ _ ≫
        (D.hom q f₁ f₂ h₁ h₂ ⊗ₘ E.hom q f₁ f₂ h₁ h₂) ≫ μ (F.map f₂.op.toLoc).toFunctor _ _
      pullHom_hom _ _ g q q' hq _ _ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ := by
        rw [pullHom_δ_comp_tensorHom_comp_μ,
          D.pullHom_hom g q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂,
          E.pullHom_hom g q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂]
      hom_self _ q _ g hg := by simp [D.hom_self q g hg, E.hom_self q g hg]
      hom_comp _ q _ _ _ f₁ f₂ f₃ hf₁ hf₂ hf₃ := by simp }
  tensorUnit :=
    { obj i := 𝟙_ (F.obj (.mk (op (X i))))
      hom _ _ _ _ f₁ f₂ _ _ := η (F.map f₁.op.toLoc).toFunctor ≫ ε (F.map f₂.op.toLoc).toFunctor
      pullHom_hom _ _ g _ _ _ _ _ _ _ _ _ _ _ hgf₁ hgf₂ := pullHom_η_comp_ε g _ _ hgf₁ hgf₂ }
  tensorHom φ ψ :=
    { hom i := φ.hom i ⊗ₘ ψ.hom i
      comm _ q _ _ f₁ f₂ h₁ h₂ := by
        exact map_tensorHom_comp_transition _ _ _ _ _ _ (φ.comm q f₁ f₂ h₁ h₂)
          (ψ.comm q f₁ f₂ h₁ h₂) }
  whiskerLeft D _ _ ψ :=
    { hom i := D.obj i ◁ ψ.hom i
      comm _ q _ _ f₁ f₂ h₁ h₂ := by
        exact map_whiskerLeft_comp_transition _ _ _ _ _ (ψ.comm q f₁ f₂ h₁ h₂) }
  whiskerRight φ E :=
    { hom i := φ.hom i ▷ E.obj i
      comm _ q _ _ f₁ f₂ h₁ h₂ := by
        exact map_whiskerRight_comp_transition _ _ _ _ _ (φ.comm q f₁ f₂ h₁ h₂) }
  associator D E G := isoMk (fun i ↦ α_ (D.obj i) (E.obj i) (G.obj i))
    fun _ _ _ _ _ _ _ _ ↦ by exact map_associator_comp_transition _ _ _ _ _
  leftUnitor D := isoMk (fun i ↦ λ_ (D.obj i))
    fun _ _ _ _ _ _ _ _ ↦ by exact map_leftUnitor_comp_transition _ _ _
  rightUnitor D := isoMk (fun i ↦ ρ_ (D.obj i))
    fun _ _ _ _ _ _ _ _ ↦ by exact map_rightUnitor_comp_transition _ _ _

/-- **Descent data for a monoidal pseudofunctor form a monoidal category**, with the tensor product
computed over each member of the family. -/
instance monoidalCategory : MonoidalCategory (F.DescentData f) where
  tensorHom_def _ _ := hom_ext fun _ ↦ tensorHom_def _ _
  id_tensorHom_id _ _ := hom_ext fun _ ↦ id_tensorHom_id _ _
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext fun _ ↦ tensorHom_comp_tensorHom _ _ _ _
  whiskerLeft_id _ _ := hom_ext fun _ ↦ whiskerLeft_id _ _
  id_whiskerRight _ _ := hom_ext fun _ ↦ id_whiskerRight _ _
  associator_naturality _ _ _ := hom_ext fun _ ↦ associator_naturality _ _ _
  leftUnitor_naturality _ := hom_ext fun _ ↦ leftUnitor_naturality _
  rightUnitor_naturality _ := hom_ext fun _ ↦ rightUnitor_naturality _
  pentagon _ _ _ _ := hom_ext fun _ ↦ pentagon _ _ _ _
  triangle _ _ := hom_ext fun _ ↦ triangle _ _

end Monoidal

section Braided

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S} [∀ X, MonoidalCategory (F.obj X)]
  [∀ X, BraidedCategory (F.obj X)]
  [∀ {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y), (F.map f).toFunctor.Braided] [F.IsMonoidal]

/-- If the fibres of `F` and its pullback functors are braided, then descent data form a braided
category, with the braiding computed over each member of the family. -/
@[simps! braiding_hom_hom braiding_inv_hom]
instance braidedCategory : BraidedCategory (F.DescentData f) where
  braiding D E := isoMk (fun i ↦ β_ (D.obj i) (E.obj i))
    fun _ _ _ _ _ _ _ _ ↦ by exact map_braiding_comp_transition _ _ _ _
  braiding_naturality_right _ _ _ _ := hom_ext fun _ ↦ BraidedCategory.braiding_naturality_right _ _
  braiding_naturality_left _ _ := hom_ext fun _ ↦ BraidedCategory.braiding_naturality_left _ _
  hexagon_forward _ _ _ := hom_ext fun _ ↦ BraidedCategory.hexagon_forward _ _ _
  hexagon_reverse _ _ _ := hom_ext fun _ ↦ BraidedCategory.hexagon_reverse _ _ _

end Braided

end DescentData

section ToDescentData

variable {C : Type u} [Category.{v} C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
  {ι : Type t} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S) [∀ X, MonoidalCategory (F.obj X)]

section Monoidal

variable [∀ {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y), (F.map f).toFunctor.Monoidal] [F.IsMonoidal]

section

variable {F} {A B₁ B₂ D : LocallyDiscrete Cᵒᵖ} (a₁ : A ⟶ B₁) (b₁ : B₁ ⟶ D) (q : A ⟶ D) (a₂ : A ⟶ B₂)
  (b₂ : B₂ ⟶ D) (h₁ : a₁ ≫ b₁ = q) (h₂ : a₂ ≫ b₂ = q)

private lemma map_ε_comp_mapComp'_inv_app_comp_hom_app :
    (F.map b₁).toFunctor.map (ε (F.map a₁).toFunctor) ≫
        (F.mapComp' a₁ b₁ q h₁).inv.toNatTrans.app (𝟙_ (F.obj A)) ≫
          (F.mapComp' a₂ b₂ q h₂).hom.toNatTrans.app (𝟙_ (F.obj A)) =
      (η (F.map b₁).toFunctor ≫ ε (F.map b₂).toFunctor) ≫
        (F.map b₂).toFunctor.map (ε (F.map a₂).toFunctor) := by
  simp

private lemma map_μ_comp_mapComp'_inv_app_comp_hom_app (M N : F.obj A) :
    (F.map b₁).toFunctor.map (μ (F.map a₁).toFunctor M N) ≫
        (F.mapComp' a₁ b₁ q h₁).inv.toNatTrans.app (M ⊗ N) ≫
          (F.mapComp' a₂ b₂ q h₂).hom.toNatTrans.app (M ⊗ N) =
      (δ (F.map b₁).toFunctor _ _ ≫
        (((F.mapComp' a₁ b₁ q h₁).inv.toNatTrans.app M ≫
            (F.mapComp' a₂ b₂ q h₂).hom.toNatTrans.app M) ⊗ₘ
          ((F.mapComp' a₁ b₁ q h₁).inv.toNatTrans.app N ≫
            (F.mapComp' a₂ b₂ q h₂).hom.toNatTrans.app N)) ≫ μ (F.map b₂).toFunctor _ _) ≫
        (F.map b₂).toFunctor.map (μ (F.map a₂).toFunctor M N) := by
  simp only [map_μ_comp_mapComp'_inv_app_assoc, μ_comp_mapComp'_hom_app, Category.assoc,
    tensorHom_comp_tensorHom_assoc]

end

/-- Sending an object to its canonical descent datum is a strong monoidal functor: its comparisons
are those of the pullback functors along the members of the family. -/
instance toDescentDataMonoidal : (F.toDescentData f).Monoidal := Functor.CoreMonoidal.toMonoidal
  { εIso := DescentData.isoMk (fun i ↦ εIso (F.map (f i).op.toLoc).toFunctor)
      fun _ q _ _ f₁ f₂ _ _ ↦ by
        exact map_ε_comp_mapComp'_inv_app_comp_hom_app _ _ q.op.toLoc _ _ _ _
    μIso M N := DescentData.isoMk (fun i ↦ μIso (F.map (f i).op.toLoc).toFunctor M N)
      fun _ q _ _ f₁ f₂ _ _ ↦ by
        exact map_μ_comp_mapComp'_inv_app_comp_hom_app _ _ q.op.toLoc _ _ _ _ M N
    μIso_hom_natural_left _ _ := DescentData.hom_ext fun _ ↦ μ_natural_left _ _ _
    μIso_hom_natural_right _ _ := DescentData.hom_ext fun _ ↦ μ_natural_right _ _ _
    associativity _ _ _ := DescentData.hom_ext fun _ ↦ associativity _ _ _ _
    left_unitality _ := DescentData.hom_ext fun _ ↦ left_unitality _ _
    right_unitality _ := DescentData.hom_ext fun _ ↦ right_unitality _ _ }

/-- The unit comparison of `F.toDescentData f` is that of the pullback functor on each member of
the family. -/
@[simp]
lemma toDescentData_ε_hom (i : ι) :
    (ε (F.toDescentData f)).hom i = ε (F.map (f i).op.toLoc).toFunctor := (rfl)

/-- The tensor comparison of `F.toDescentData f` is that of the pullback functor on each member of
the family. -/
@[simp]
lemma toDescentData_μ_hom (M N : F.obj (.mk (op S))) (i : ι) :
    (μ (F.toDescentData f) M N).hom i = μ (F.map (f i).op.toLoc).toFunctor M N := (rfl)

/-- The inverse unit comparison of `F.toDescentData f` is that of the pullback functor on each
member of the family. -/
@[simp]
lemma toDescentData_η_hom (i : ι) :
    (η (F.toDescentData f)).hom i = η (F.map (f i).op.toLoc).toFunctor := (rfl)

/-- The inverse tensor comparison of `F.toDescentData f` is that of the pullback functor on each
member of the family. -/
@[simp]
lemma toDescentData_δ_hom (M N : F.obj (.mk (op S))) (i : ι) :
    (δ (F.toDescentData f) M N).hom i = δ (F.map (f i).op.toLoc).toFunctor M N := (rfl)

end Monoidal

/-- If the fibres of `F` and its pullback functors are braided, then so is the functor to descent
data. -/
instance toDescentDataBraided [∀ X, BraidedCategory (F.obj X)]
    [∀ {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y), (F.map f).toFunctor.Braided] [F.IsMonoidal] :
    (F.toDescentData f).Braided where
  braided M N := DescentData.hom_ext fun _ ↦ Functor.LaxBraided.braided M N

end ToDescentData

end Pseudofunctor

end CategoryTheory
