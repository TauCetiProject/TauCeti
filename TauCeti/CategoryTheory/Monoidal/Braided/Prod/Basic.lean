/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The componentwise braiding on a product of braided categories

Mathlib's `CategoryTheory.MonoidalCategory.prodMonoidal` makes the product `C₁ × C₂` of monoidal
categories monoidal componentwise. This file adds the componentwise braiding
`β_ X Y = (β_ X.1 Y.1).prod (β_ X.2 Y.2)` when `C₁` and `C₂` are braided, and observes that it is
a symmetry when `C₁` and `C₂` are symmetric. Both product sections are monoidal functors:
`CategoryTheory.Prod.sectL C₁ (𝟙_ C₂) : C₁ ⥤ C₁ × C₂`, `X ↦ (X, 𝟙_ C₂)`, and
`CategoryTheory.Prod.sectR (𝟙_ C₁) C₂ : C₂ ⥤ C₁ × C₂`, `X ↦ (𝟙_ C₁, X)`. The first section is also
braided when `C₁` and `C₂` are braided.

## Main definitions

* `TauCeti.prodBraided`: the braided monoidal category `C₁ × C₂`.
* `TauCeti.prodSymmetric`: the symmetric monoidal category `C₁ × C₂`.
* `CategoryTheory.Prod.sectLMonoidal` and `CategoryTheory.Prod.sectLBraided`: the monoidal and
  braided structures of the section `X ↦ (X, 𝟙_ C₂)`, whose tensorator is the left unitor of
  `𝟙_ C₂` in the second factor.
* `CategoryTheory.Prod.sectRMonoidal`: the monoidal structure of the section
  `X ↦ (𝟙_ C₁, X)`, whose tensorator is the left unitor of `𝟙_ C₁` in the first factor.
* `CategoryTheory.Prod.sectR_ε`, `CategoryTheory.Prod.sectR_μ`,
  `CategoryTheory.Prod.sectR_η`, and `CategoryTheory.Prod.sectR_δ`: the unit, tensorator,
  inverse unit and inverse tensorator projections of the second section.
-/

/- Author: jcguu95@gmail.com; aided by Muse Spark, Codex, Claude. -/
public section

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory BraidedCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TauCeti

variable (C₁ : Type u₁) [Category.{v₁} C₁] [MonoidalCategory C₁]
variable (C₂ : Type u₂) [Category.{v₂} C₂] [MonoidalCategory C₂]

/-- The componentwise braiding makes the product of braided categories braided. -/
@[simps! braiding]
instance prodBraided [BraidedCategory C₁] [BraidedCategory C₂] : BraidedCategory (C₁ × C₂) where
  braiding X Y := (β_ X.1 Y.1).prod (β_ X.2 Y.2)
  braiding_naturality_right X _ _ f := Prod.hom_ext (braiding_naturality_right X.1 f.1)
    (braiding_naturality_right X.2 f.2)
  braiding_naturality_left f Z := Prod.hom_ext (braiding_naturality_left f.1 Z.1)
    (braiding_naturality_left f.2 Z.2)
  hexagon_forward X Y Z := Prod.hom_ext (BraidedCategory.hexagon_forward X.1 Y.1 Z.1)
    (BraidedCategory.hexagon_forward X.2 Y.2 Z.2)
  hexagon_reverse X Y Z := Prod.hom_ext (BraidedCategory.hexagon_reverse X.1 Y.1 Z.1)
    (BraidedCategory.hexagon_reverse X.2 Y.2 Z.2)

/-- The componentwise symmetry makes the product of symmetric categories symmetric. -/
instance prodSymmetric [SymmetricCategory C₁] [SymmetricCategory C₂] :
    SymmetricCategory (C₁ × C₂) where
  symmetry X Y := Prod.hom_ext (SymmetricCategory.symmetry X.1 Y.1)
    (SymmetricCategory.symmetry X.2 Y.2)

end TauCeti

/-! ### Product projections and sections -/

namespace CategoryTheory.Prod

variable (C₁ : Type u₁) [Category.{v₁} C₁] [MonoidalCategory C₁]
variable (C₂ : Type u₂) [Category.{v₂} C₂] [MonoidalCategory C₂]

/-- The first projection preserves the unit and tensor product by definition. -/
instance fstMonoidal : (Prod.fst C₁ C₂).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso _ _ := Iso.refl _ }

/-- The second projection preserves the unit and tensor product by definition. -/
instance sndMonoidal : (Prod.snd C₁ C₂).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso _ _ := Iso.refl _ }

/-- The section `C₁ ⥤ C₁ × C₂`, `X ↦ (X, 𝟙_ C₂)`, is a monoidal functor. Its unit morphism is the
identity, and its tensorator `(X, 𝟙_ C₂) ⊗ (Y, 𝟙_ C₂) ⟶ (X ⊗ Y, 𝟙_ C₂)` is the identity in the
first factor and the left unitor of `𝟙_ C₂` in the second. -/
instance sectLMonoidal : (Prod.sectL C₁ (𝟙_ C₂)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso X Y := Iso.prod (Iso.refl (X ⊗ Y)) (λ_ (𝟙_ C₂))
      μIso_hom_natural_left f X' := by dsimp [Prod.sectL]; simp
      μIso_hom_natural_right X' f := by dsimp [Prod.sectL]; simp
      associativity X Y Z := by
        ext
        · dsimp [Prod.sectL]; simp
        · dsimp [Prod.sectL]
          simp only [Iso.prod_hom, Iso.refl_hom, whiskerRight_id, Category.comp_id,
            Category.assoc, id_whiskerLeft, Iso.hom_inv_id]
          monoidal
      left_unitality X := by dsimp [Prod.sectL]; simp
      right_unitality X := by
        ext
        · dsimp [Prod.sectL]; simp
        · dsimp [Prod.sectL]
          simp only [Iso.prod_hom, whiskerLeft_id, Iso.refl_hom, Category.comp_id,
            Category.id_comp]
          monoidal }

/-- The unit morphism of the section `X ↦ (X, 𝟙_ C₂)` is the identity. -/
@[simp]
lemma sectL_ε : ε (Prod.sectL C₁ (𝟙_ C₂)) = 𝟙 _ :=
  (rfl)

/-- The tensorator of the section `X ↦ (X, 𝟙_ C₂)` is the identity in the first factor and the
left unitor of `𝟙_ C₂` in the second. -/
@[simp]
lemma sectL_μ (X Y : C₁) :
    μ (Prod.sectL C₁ (𝟙_ C₂)) X Y = Prod.mkHom (𝟙 (X ⊗ Y)) (λ_ (𝟙_ C₂)).hom :=
  (rfl)

/-- The inverse unit morphism of the section `X ↦ (X, 𝟙_ C₂)` is the identity. -/
@[simp]
lemma sectL_η : η (Prod.sectL C₁ (𝟙_ C₂)) = 𝟙 _ :=
  (rfl)

/-- The inverse tensorator of the section `X ↦ (X, 𝟙_ C₂)` is the identity in the first factor
and the inverse left unitor of `𝟙_ C₂` in the second. -/
@[simp]
lemma sectL_δ (X Y : C₁) :
    δ (Prod.sectL C₁ (𝟙_ C₂)) X Y = Prod.mkHom (𝟙 (X ⊗ Y)) (λ_ (𝟙_ C₂)).inv :=
  (rfl)

/-- The section `C₁ ⥤ C₁ × C₂`, `X ↦ (X, 𝟙_ C₂)`, is a braided functor for the componentwise
braiding (`TauCeti.prodBraided`): in the second factor this is the identity
`β_ (𝟙_ C₂) (𝟙_ C₂) ≫ λ_ (𝟙_ C₂) = λ_ (𝟙_ C₂)`. -/
instance sectLBraided [BraidedCategory C₁] [BraidedCategory C₂] :
    (Prod.sectL C₁ (𝟙_ C₂)).Braided where
  braided X Y := by
    rw [sectL_μ, sectL_μ]
    ext
    · dsimp [Prod.sectL]; simp
    · dsimp [Prod.sectL]
      simp only [Category.comp_id, Iso.prod_hom, braiding_tensorUnit_right, Category.assoc,
        Iso.inv_hom_id]
      monoidal

/-! ### The section `X ↦ (𝟙_ C₁, X)` -/

/-- The section `C₂ ⥤ C₁ × C₂`, `X ↦ (𝟙_ C₁, X)`, is monoidal. Its unit morphism
is the identity and its tensorator is the left unitor in the first factor. -/
instance sectRMonoidal : (Prod.sectR (𝟙_ C₁) C₂).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso X Y := Iso.prod (λ_ (𝟙_ C₁)) (Iso.refl (X ⊗ Y))
      μIso_hom_natural_left f X' := by dsimp [Prod.sectR]; simp
      μIso_hom_natural_right X' f := by dsimp [Prod.sectR]; simp
      associativity X Y Z := by
        ext
        · dsimp [Prod.sectR]
          simp only [Iso.prod_hom, Iso.refl_hom, whiskerRight_id, Category.comp_id,
            Category.assoc, id_whiskerLeft, Iso.hom_inv_id]
          monoidal
        · dsimp [Prod.sectR]; simp
      left_unitality X := by dsimp [Prod.sectR]; simp
      right_unitality X := by
        ext
        · dsimp [Prod.sectR]
          simp only [Iso.prod_hom, whiskerLeft_id, Iso.refl_hom, Category.comp_id,
            Category.id_comp]
          monoidal
        · dsimp [Prod.sectR]; simp }

/-- The unit morphism of the second product section is the identity. -/
@[simp]
lemma sectR_ε : ε (Prod.sectR (𝟙_ C₁) C₂) = 𝟙 _ := rfl

/-- The tensorator of the second product section uses the first-factor unit unitor. -/
@[simp]
lemma sectR_μ (X Y : C₂) :
    μ (Prod.sectR (𝟙_ C₁) C₂) X Y = Prod.mkHom (λ_ (𝟙_ C₁)).hom (𝟙 (X ⊗ Y)) := rfl

/-- The inverse unit morphism of the second product section is the identity. -/
@[simp]
lemma sectR_η : η (Prod.sectR (𝟙_ C₁) C₂) = 𝟙 _ := rfl

/-- The inverse tensorator of the second product section retains the first-factor unitor. -/
@[simp]
lemma sectR_δ (X Y : C₂) :
    δ (Prod.sectR (𝟙_ C₁) C₂) X Y = Prod.mkHom (λ_ (𝟙_ C₁)).inv (𝟙 (X ⊗ Y)) := rfl

end CategoryTheory.Prod
