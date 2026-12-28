/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.TwoSided.Basic
public import TauCeti.CategoryTheory.Linear.DeligneProduct.Monoidal
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Coherence for two-sided tensoring

The tensor comparison on pairs respects the reversed tensor order in the second factor.
Its components are composites of associators, and the comparison with the tensor unit
is a composite of unitors. These are the structural comparisons needed to extend
canonical two-sided tensoring to a monoidal Deligne-product action.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  Definition 2.1.5, Example 7.4.2, and Example 7.9.14.
-/

public section

open CategoryTheory MonoidalCategory MonoidalOpposite Limits

namespace TauCeti.DeligneProduct

universe w v u

section Pure

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- Tensoring a pair of two-sided functors composes them in the left-action order. -/
def twoSidedTensorPairAssocIso (X₁ X₂ Y₁ Y₂ : C) :
    tensorRight (Y₂ ⊗ Y₁) ⋙ tensorLeft (X₁ ⊗ X₂) ≅
      (tensorRight Y₂ ⋙ tensorLeft X₂) ⋙ (tensorRight Y₁ ⋙ tensorLeft X₁) :=
  NatIso.ofComponents
    (fun Z ↦ α_ X₁ X₂ (Z ⊗ (Y₂ ⊗ Y₁)) ≪≫
      (Iso.refl X₁ ⊗ᵢ
        ((Iso.refl X₂ ⊗ᵢ (α_ Z Y₂ Y₁).symm) ≪≫ (α_ X₂ (Z ⊗ Y₂) Y₁).symm)))
    (by intro Z Z' f; dsimp; simp [Category.assoc])

/-- The pure tensor comparison is natural in both pairs and in the acted-on object. -/
@[reassoc]
theorem twoSidedTensorPairAssocIso_hom_naturality
    {X₁ X₁' X₂ X₂' Y₁ Y₁' Y₂ Y₂' Z Z' : C}
    (f₁ : X₁ ⟶ X₁') (f₂ : X₂ ⟶ X₂') (g₁ : Y₁ ⟶ Y₁')
    (g₂ : Y₂ ⟶ Y₂') (h : Z ⟶ Z') :
    ((f₁ ⊗ₘ f₂) ⊗ₘ (h ⊗ₘ (g₂ ⊗ₘ g₁))) ≫
        (twoSidedTensorPairAssocIso C X₁' X₂' Y₁' Y₂').hom.app Z' =
      (twoSidedTensorPairAssocIso C X₁ X₂ Y₁ Y₂).hom.app Z ≫
        (f₁ ⊗ₘ ((f₂ ⊗ₘ (h ⊗ₘ g₂)) ⊗ₘ g₁)) := by
  dsimp [twoSidedTensorPairAssocIso]
  monoidal

/-- The component formula for the pure tensor associator. -/
@[simp]
theorem twoSidedTensorPairAssocIso_hom_app (X₁ X₂ Y₁ Y₂ Z : C) :
    (twoSidedTensorPairAssocIso C X₁ X₂ Y₁ Y₂).hom.app Z =
      (α_ X₁ X₂ (Z ⊗ (Y₂ ⊗ Y₁))).hom ≫
        X₁ ◁ (X₂ ◁ (α_ Z Y₂ Y₁).inv ≫ (α_ X₂ (Z ⊗ Y₂) Y₁).inv) := by
  simp [twoSidedTensorPairAssocIso]

/-- The inverse component formula for the pure tensor associator. -/
@[simp]
theorem twoSidedTensorPairAssocIso_inv_app (X₁ X₂ Y₁ Y₂ Z : C) :
    (twoSidedTensorPairAssocIso C X₁ X₂ Y₁ Y₂).inv.app Z =
      X₁ ◁ ((α_ X₂ (Z ⊗ Y₂) Y₁).hom ≫ X₂ ◁ (α_ Z Y₂ Y₁).hom) ≫
        (α_ X₁ X₂ (Z ⊗ (Y₂ ⊗ Y₁))).inv := by
  simp [twoSidedTensorPairAssocIso]

/-- Tensoring on the two sides by the tensor unit is naturally the identity. -/
def twoSidedTensorPairUnitIso : tensorRight (𝟙_ C) ⋙ tensorLeft (𝟙_ C) ≅ 𝟭 C :=
  Functor.isoWhiskerLeft (tensorRight (𝟙_ C)) (leftUnitorNatIso C) ≪≫
    Functor.rightUnitor (tensorRight (𝟙_ C)) ≪≫ rightUnitorNatIso C

/-- The component formula for the pure tensor unit comparison. -/
@[simp]
theorem twoSidedTensorPairUnitIso_hom_app (Z : C) :
    (twoSidedTensorPairUnitIso C).hom.app Z = (λ_ (Z ⊗ 𝟙_ C)).hom ≫ (ρ_ Z).hom := by
  simp [twoSidedTensorPairUnitIso]

/-- The inverse component of the pure tensor unit comparison. -/
@[simp]
theorem twoSidedTensorPairUnitIso_inv_app (Z : C) :
    (twoSidedTensorPairUnitIso C).inv.app Z = (ρ_ Z).inv ≫ (λ_ (Z ⊗ 𝟙_ C)).inv := by
  simp [twoSidedTensorPairUnitIso]

end Pure

variable (k : Type w) [CommSemiring k] (C : Type u) [Category.{u} C]
  [MonoidalCategory C] [Preadditive C] [CategoryTheory.Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C]

/-- The Deligne tensor unit acts by the identity endofunctor. -/
noncomputable def twoSidedTensorUnitIso :
    (twoSidedTensorFunctor k C).obj (𝟙_ (DeligneProduct k C Cᴹᵒᵖ)) ≅ 𝟭 C :=
  twoSidedTensorPairIso k C (𝟙_ C) (mop (𝟙_ C)) ≪≫
    twoSidedTensorPairUnitIso C

/-- The component formula of the Deligne unit comparison. -/
@[simp]
theorem twoSidedTensorUnitIso_hom_app (Z : C) :
    (twoSidedTensorUnitIso k C).hom.app Z =
      (twoSidedTensorPairIso k C (𝟙_ C) (mop (𝟙_ C))).hom.app Z ≫
        (λ_ (Z ⊗ 𝟙_ C)).hom ≫ (ρ_ Z).hom := by
  -- Evaluate the two natural transformations defining the composite comparison.
  change (twoSidedTensorPairIso k C (𝟙_ C) (mop (𝟙_ C))).hom.app Z ≫
    (twoSidedTensorPairUnitIso C).hom.app Z = _
  rw [twoSidedTensorPairUnitIso_hom_app]

/-- The inverse component formula of the Deligne unit comparison. -/
@[simp]
theorem twoSidedTensorUnitIso_inv_app (Z : C) :
    (twoSidedTensorUnitIso k C).inv.app Z =
      (ρ_ Z).inv ≫ (λ_ (Z ⊗ 𝟙_ C)).inv ≫
        (twoSidedTensorPairIso k C (𝟙_ C) (mop (𝟙_ C))).inv.app Z := by
  -- The inverse composite evaluates in the reverse order.
  change (twoSidedTensorPairUnitIso C).inv.app Z ≫
    (twoSidedTensorPairIso k C (𝟙_ C) (mop (𝟙_ C))).inv.app Z = _
  rw [twoSidedTensorPairUnitIso_inv_app, Category.assoc]

end TauCeti.DeligneProduct
