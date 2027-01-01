/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import TauCeti.CategoryTheory.Bicategory.Functor.Cat.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Functor.TensorObjHom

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

/-! ### The tensor product of descent data -/

namespace DescentData

section Monoidal

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S} [∀ X, MonoidalCategory (F.obj X)]
  [∀ {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y), (F.map f).toFunctor.Monoidal] [F.IsMonoidal]

/-- The tensor product of descent data is computed over each member of the family. The transition
morphisms are the tensor products of the transition morphisms, read through the tensor comparisons
of the pullback functors (`CategoryTheory.Functor.tensorObjHom`), and those of the unit are the
identifications of the pullbacks of the unit. -/
@[simps]
instance monoidalCategoryStruct : MonoidalCategoryStruct (F.DescentData f) where
  tensorObj D E :=
    { obj i := D.obj i ⊗ E.obj i
      hom _ q _ _ f₁ f₂ h₁ h₂ := (F.map f₁.op.toLoc).toFunctor.tensorObjHom
        (F.map f₂.op.toLoc).toFunctor (D.hom q f₁ f₂ h₁ h₂) (E.hom q f₁ f₂ h₁ h₂)
      pullHom_hom _ _ g q q' hq _ _ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ := by
        rw [Functor.tensorObjHom_def, Functor.tensorObjHom_def, pullHom_δ_comp_tensorHom_comp_μ,
          D.pullHom_hom g q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂,
          E.pullHom_hom g q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂]
      hom_self _ q _ g hg := by
        simp [Functor.tensorObjHom_def, D.hom_self q g hg, E.hom_self q g hg]
      hom_comp _ q _ _ _ f₁ f₂ f₃ hf₁ hf₂ hf₃ := by simp }
  tensorUnit :=
    { obj i := 𝟙_ (F.obj (.mk (op (X i))))
      hom _ _ _ _ f₁ f₂ _ _ := η (F.map f₁.op.toLoc).toFunctor ≫ ε (F.map f₂.op.toLoc).toFunctor
      pullHom_hom _ _ g _ _ _ _ _ _ _ _ _ _ _ hgf₁ hgf₂ := pullHom_η_comp_ε g _ _ hgf₁ hgf₂ }
  tensorHom φ ψ :=
    { hom i := φ.hom i ⊗ₘ ψ.hom i
      comm _ q _ _ f₁ f₂ h₁ h₂ := by
        rw [Functor.map_tensorHom_comp_tensorObjHom, φ.comm q f₁ f₂ h₁ h₂, ψ.comm q f₁ f₂ h₁ h₂,
          Functor.tensorObjHom_comp_map_tensorHom] }
  whiskerLeft D _ _ ψ :=
    { hom i := D.obj i ◁ ψ.hom i
      comm _ q _ _ f₁ f₂ h₁ h₂ := by
        exact (Functor.tensorObjHom_comp_map_whiskerLeft _ (ψ.comm q f₁ f₂ h₁ h₂).symm).symm }
  whiskerRight φ E :=
    { hom i := φ.hom i ▷ E.obj i
      comm _ q _ _ f₁ f₂ h₁ h₂ := by
        rw [← tensorHom_id, ← tensorHom_id, Functor.map_tensorHom_comp_tensorObjHom,
          φ.comm q f₁ f₂ h₁ h₂, Functor.tensorObjHom_comp_map_tensorHom]
        simp }
  associator D E G := isoMk (fun i ↦ α_ (D.obj i) (E.obj i) (G.obj i))
    fun _ _ _ _ _ _ _ _ ↦ by
      exact (Functor.tensorObjHom_tensorObjHom_comp_map_associator _ _ _).symm
  leftUnitor D := isoMk (fun i ↦ λ_ (D.obj i))
    fun _ _ _ _ _ _ _ _ ↦ by
      exact (Functor.tensorObjHom_η_comp_ε_comp_map_leftUnitor _).symm
  rightUnitor D := isoMk (fun i ↦ ρ_ (D.obj i))
    fun _ _ _ _ _ _ _ _ ↦ by
      exact (Functor.tensorObjHom_η_comp_ε_right_comp_map_rightUnitor _).symm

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
    fun _ _ _ _ _ _ _ _ ↦ by
      exact (Functor.tensorObjHom_comp_map_braiding _ _).symm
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
      (F.map b₁).toFunctor.tensorObjHom (F.map b₂).toFunctor
          ((F.mapComp' a₁ b₁ q h₁).inv.toNatTrans.app M ≫
            (F.mapComp' a₂ b₂ q h₂).hom.toNatTrans.app M)
          ((F.mapComp' a₁ b₁ q h₁).inv.toNatTrans.app N ≫
            (F.mapComp' a₂ b₂ q h₂).hom.toNatTrans.app N) ≫
        (F.map b₂).toFunctor.map (μ (F.map a₂).toFunctor M N) := by
  simp only [Functor.tensorObjHom_def, map_μ_comp_mapComp'_inv_app_assoc,
    μ_comp_mapComp'_hom_app, Category.assoc, tensorHom_comp_tensorHom_assoc]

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
