/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Centralizer

/-!
# The interchange `tensorμ` composed with morphisms out of tensor products

In a braided monoidal category `C`, Mathlib's `tensorμ X₁ X₂ Y₁ Y₂ :
(X₁ ⊗ X₂) ⊗ (Y₁ ⊗ Y₂) ⟶ (X₁ ⊗ Y₁) ⊗ (X₂ ⊗ Y₂)` is the tensorator making the tensor product
`C × C ⥤ C` a monoidal functor; its naturality, associativity and unitality are
`CategoryTheory.MonoidalCategory.tensorμ_natural_left`,
`CategoryTheory.MonoidalCategory.tensor_left_unitality`,
`CategoryTheory.MonoidalCategory.tensor_associativity`,
`CategoryTheory.MonoidalCategory.associator_monoidal`,
`CategoryTheory.MonoidalCategory.leftUnitor_monoidal` and
`CategoryTheory.MonoidalCategory.rightUnitor_monoidal`. This file restates these identities
followed by arbitrary morphisms `φᵢ : tᵢ ⊗ pᵢ ⟶ qᵢ` out of the interchanged factors, in the form
in which they compare composites of such morphisms. These are the identities behind the
componentwise tensor product of morphisms of the form `t ⊗ p ⟶ q`, as in Quillen's category
`S⁻¹S`.

Inserting units by inverse unitors before `tensorμ` is again an insertion of units
(`TauCeti.rightUnitor_inv_tensorHom_rightUnitor_inv_comp_tensorμ`,
`TauCeti.leftUnitor_inv_tensorHom_leftUnitor_inv_comp_tensorμ`, the inverse forms of
`CategoryTheory.MonoidalCategory.rightUnitor_monoidal` and
`CategoryTheory.MonoidalCategory.leftUnitor_monoidal`). When `tensorμ` interchanges the two
inserted units it changes nothing (`TauCeti.rightUnitor_inv_tensorHom_leftUnitor_inv_comp_tensorμ`),
and when it interchanges the two objects it braids them
(`TauCeti.leftUnitor_inv_tensorHom_rightUnitor_inv_comp_tensorμ`).

For a lax braided functor `F`, the tensorators of `F` move past `tensorμ` followed by such
morphisms (`TauCeti.whiskerRight_μ_comp_whiskerLeft_μ_comp_μ_comp_map_tensorμ`), extending
Mathlib's `CategoryTheory.MonoidalCategory.tensorμ_comp_μ_tensorHom_μ_comp_μ`.

In a symmetric monoidal category, `TauCeti.tensorμ_comp_braiding` compares interchanging
and then braiding the interchanged tensor products with braiding factorwise and then
interchanging. It generalises Mathlib's `CategoryTheory.SymmetricCategory.tensorμ_braid_swap`,
the case `X₁ = X₂` and `Y₁ = Y₂`. The symmetric specialization of the general identity
below, with the braiding on the original tensor products, is `TauCeti.braiding_comp_tensorμ`.

In a braided monoidal category, `TauCeti.tensorμ_comp_tensorHom_braiding` says that
interchanging `(A ⊗ B) ⊗ (A' ⊗ B')` and then braiding factorwise agrees with braiding
`A ⊗ B` past `A' ⊗ B'` and then interchanging, provided `B'` centralizes `A`. This is
the braided functor compatibility equation for the tensor product at `(A, B)` and `(A', B')`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Grad. Stud. Math. 145, AMS,
  2013, Chapter IV, Definition 4.2, p. IV.37.
-/

public section

universe v u v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory BraidedCategory

namespace TauCeti

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- If `B'` centralizes `A`, interchanging `(A ⊗ B) ⊗ (A' ⊗ B')` and then braiding `A` past `A'`
and `B` past `B'` is braiding `A ⊗ B` past `A' ⊗ B'` and then interchanging. -/
@[reassoc]
theorem tensorμ_comp_tensorHom_braiding {A B A' B' : C} (h : braidedCentralizer B' A) :
    tensorμ A B A' B' ≫ ((β_ A A').hom ⊗ₘ (β_ B B').hom) =
      (β_ (A ⊗ B) (A' ⊗ B')).hom ≫ tensorμ A' B' A B := by
  have h' := (Iso.hom_comp_eq_id _).1 (braidedCentralizer_iff.1 h)
  simp [tensorμ, h', tensorHom_def]

/-- Naturality of `tensorμ` in `t₁` and `t₂`, followed by morphisms `φ : s₁ ⊗ p ⟶ r` and
`ψ : s₂ ⊗ q ⟶ r'`: applying `f₁ ⊗ f₂` before interchanging is interchanging and then precomposing
`φ` and `ψ` with `f₁ ▷ p` and `f₂ ▷ q`. -/
@[reassoc]
theorem whiskerRight_tensorμ_comp_tensorHom {t₁ t₂ s₁ s₂ p q r r' : C} (f₁ : t₁ ⟶ s₁)
    (f₂ : t₂ ⟶ s₂) (φ : s₁ ⊗ p ⟶ r) (ψ : s₂ ⊗ q ⟶ r') :
    (f₁ ⊗ₘ f₂) ▷ (p ⊗ q) ≫ tensorμ s₁ s₂ p q ≫ (φ ⊗ₘ ψ) =
      tensorμ t₁ t₂ p q ≫ ((f₁ ▷ p ≫ φ) ⊗ₘ (f₂ ▷ q ≫ ψ)) := by
  rw [tensorμ_natural_left_assoc, tensorHom_comp_tensorHom]

/-- Left unitality of `tensorμ` followed by morphisms `f : p ⟶ p'` and `g : q ⟶ q'`: removing the
units from `(𝟙_ C ⊗ 𝟙_ C) ⊗ (p ⊗ q)` and applying `f ⊗ g` is interchanging, removing the unit in
each factor, and applying `f ⊗ g`. -/
@[reassoc]
theorem leftUnitor_whiskerRight_comp_leftUnitor_comp_tensorHom {p q p' q' : C} (f : p ⟶ p')
    (g : q ⟶ q') :
    (λ_ (𝟙_ C)).hom ▷ (p ⊗ q) ≫ (λ_ (p ⊗ q)).hom ≫ (f ⊗ₘ g) =
      tensorμ (𝟙_ C) (𝟙_ C) p q ≫ (((λ_ p).hom ≫ f) ⊗ₘ ((λ_ q).hom ≫ g)) := by
  rw [tensor_left_unitality]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc, tensorHom_comp_tensorHom]

/-- Associativity of `tensorμ` followed by morphisms `φᵢ : tᵢ ⊗ pᵢ ⟶ qᵢ` and
`ψᵢ : sᵢ ⊗ qᵢ ⟶ rᵢ`: interchanging `(s₁ ⊗ s₂) ⊗ (t₁ ⊗ t₂)` and then `(s₁ ⊗ t₁) ⊗ (s₂ ⊗ t₂)` with
`p₁ ⊗ p₂` before applying `φᵢ` and `ψᵢ` in each factor is interchanging `t₁ ⊗ t₂` with
`p₁ ⊗ p₂`, applying `φ₁ ⊗ φ₂`, and then interchanging `s₁ ⊗ s₂` with `q₁ ⊗ q₂` and applying
`ψ₁ ⊗ ψ₂`. -/
@[reassoc]
theorem tensorμ_whiskerRight_comp_tensorμ_comp_tensorHom {s₁ s₂ t₁ t₂ p₁ p₂ q₁ q₂ r₁ r₂ : C}
    (φ₁ : t₁ ⊗ p₁ ⟶ q₁) (φ₂ : t₂ ⊗ p₂ ⟶ q₂) (ψ₁ : s₁ ⊗ q₁ ⟶ r₁) (ψ₂ : s₂ ⊗ q₂ ⟶ r₂) :
    tensorμ s₁ s₂ t₁ t₂ ▷ (p₁ ⊗ p₂) ≫ tensorμ (s₁ ⊗ t₁) (s₂ ⊗ t₂) p₁ p₂ ≫
        (((α_ s₁ t₁ p₁).hom ≫ s₁ ◁ φ₁ ≫ ψ₁) ⊗ₘ ((α_ s₂ t₂ p₂).hom ≫ s₂ ◁ φ₂ ≫ ψ₂)) =
      (α_ (s₁ ⊗ s₂) (t₁ ⊗ t₂) (p₁ ⊗ p₂)).hom ≫
        (s₁ ⊗ s₂) ◁ (tensorμ t₁ t₂ p₁ p₂ ≫ (φ₁ ⊗ₘ φ₂)) ≫ tensorμ s₁ s₂ q₁ q₂ ≫ (ψ₁ ⊗ₘ ψ₂) := by
  rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, tensor_associativity_assoc,
    whiskerLeft_comp, Category.assoc, tensorμ_natural_right_assoc]

/-- Compatibility of `tensorμ` with the associators, followed by morphisms
`φᵢ : tᵢ ⊗ pᵢ ⟶ qᵢ`: the two ways of interchanging `t₁ ⊗ t₂ ⊗ t₃` with `p₁ ⊗ p₂ ⊗ p₃`,
bracketed on the right or on the left, agree up to the associators. -/
@[reassoc]
theorem associator_whiskerRight_comp_whiskerLeft_associator_comp_tensorμ
    {t₁ t₂ t₃ p₁ p₂ p₃ q₁ q₂ q₃ : C} (φ₁ : t₁ ⊗ p₁ ⟶ q₁) (φ₂ : t₂ ⊗ p₂ ⟶ q₂)
    (φ₃ : t₃ ⊗ p₃ ⟶ q₃) :
    (α_ t₁ t₂ t₃).hom ▷ ((p₁ ⊗ p₂) ⊗ p₃) ≫ (t₁ ⊗ t₂ ⊗ t₃) ◁ (α_ p₁ p₂ p₃).hom ≫
        tensorμ t₁ (t₂ ⊗ t₃) p₁ (p₂ ⊗ p₃) ≫ (φ₁ ⊗ₘ (tensorμ t₂ t₃ p₂ p₃ ≫ (φ₂ ⊗ₘ φ₃))) =
      tensorμ (t₁ ⊗ t₂) t₃ (p₁ ⊗ p₂) p₃ ≫ ((tensorμ t₁ t₂ p₁ p₂ ≫ (φ₁ ⊗ₘ φ₂)) ⊗ₘ φ₃) ≫
        (α_ q₁ q₂ q₃).hom := by
  have h₁ : φ₁ ⊗ₘ (tensorμ t₂ t₃ p₂ p₃ ≫ (φ₂ ⊗ₘ φ₃)) =
      (t₁ ⊗ p₁) ◁ tensorμ t₂ t₃ p₂ p₃ ≫ (φ₁ ⊗ₘ (φ₂ ⊗ₘ φ₃)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  have h₂ : (tensorμ t₁ t₂ p₁ p₂ ≫ (φ₁ ⊗ₘ φ₂)) ⊗ₘ φ₃ =
      tensorμ t₁ t₂ p₁ p₂ ▷ (t₃ ⊗ p₃) ≫ ((φ₁ ⊗ₘ φ₂) ⊗ₘ φ₃) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  rw [← tensorHom_def_assoc, h₁, ← associator_monoidal_assoc, h₂, Category.assoc,
    associator_naturality]

/-- Left unitality of `tensorμ` followed by a morphism `φ : t ⊗ p ⟶ q`: removing the units from
`(𝟙_ C ⊗ t) ⊗ (𝟙_ C ⊗ p)` and applying `φ` is interchanging, applying `λ_ (𝟙_ C) ⊗ φ`, and
removing the remaining unit. -/
@[reassoc]
theorem leftUnitor_whiskerRight_comp_whiskerLeft_leftUnitor_comp {t p q : C}
    (φ : t ⊗ p ⟶ q) :
    (λ_ t).hom ▷ (𝟙_ C ⊗ p) ≫ t ◁ (λ_ p).hom ≫ φ =
      tensorμ (𝟙_ C) t (𝟙_ C) p ≫ ((λ_ (𝟙_ C)).hom ⊗ₘ φ) ≫ (λ_ q).hom := by
  rw [← tensorHom_def_assoc, leftUnitor_monoidal_assoc, tensorHom_def_assoc,
    leftUnitor_naturality]

/-- Right unitality of `tensorμ` followed by a morphism `φ : t ⊗ p ⟶ q`: removing the units from
`(t ⊗ 𝟙_ C) ⊗ (p ⊗ 𝟙_ C)` and applying `φ` is interchanging, applying `φ ⊗ λ_ (𝟙_ C)`, and
removing the remaining unit. -/
@[reassoc]
theorem rightUnitor_whiskerRight_comp_whiskerLeft_rightUnitor_comp {t p q : C}
    (φ : t ⊗ p ⟶ q) :
    (ρ_ t).hom ▷ (p ⊗ 𝟙_ C) ≫ t ◁ (ρ_ p).hom ≫ φ =
      tensorμ t (𝟙_ C) p (𝟙_ C) ≫ (φ ⊗ₘ (λ_ (𝟙_ C)).hom) ≫ (ρ_ q).hom := by
  rw [← tensorHom_def_assoc, rightUnitor_monoidal_assoc, tensorHom_def'_assoc,
    rightUnitor_naturality]

/-- The inverse of `CategoryTheory.MonoidalCategory.rightUnitor_monoidal`: inserting a right unit
in each factor and interchanging is inserting a right unit on `X₁ ⊗ X₂` and splitting it. -/
@[reassoc]
theorem rightUnitor_inv_tensorHom_rightUnitor_inv_comp_tensorμ (X₁ X₂ : C) :
    ((ρ_ X₁).inv ⊗ₘ (ρ_ X₂).inv) ≫ tensorμ X₁ (𝟙_ C) X₂ (𝟙_ C) =
      (ρ_ (X₁ ⊗ X₂)).inv ≫ (X₁ ⊗ X₂) ◁ (λ_ (𝟙_ C)).inv := by
  rw [← cancel_mono ((X₁ ⊗ X₂) ◁ (λ_ (𝟙_ C)).hom ≫ (ρ_ (X₁ ⊗ X₂)).hom), Category.assoc,
    ← rightUnitor_monoidal, tensorHom_comp_tensorHom]
  simp

/-- The inverse of `CategoryTheory.MonoidalCategory.leftUnitor_monoidal`: inserting a left unit in
each factor and interchanging is inserting a left unit on `X₁ ⊗ X₂` and splitting it. -/
@[reassoc]
theorem leftUnitor_inv_tensorHom_leftUnitor_inv_comp_tensorμ (X₁ X₂ : C) :
    ((λ_ X₁).inv ⊗ₘ (λ_ X₂).inv) ≫ tensorμ (𝟙_ C) X₁ (𝟙_ C) X₂ =
      (λ_ (X₁ ⊗ X₂)).inv ≫ (λ_ (𝟙_ C)).inv ▷ (X₁ ⊗ X₂) := by
  rw [← cancel_mono ((λ_ (𝟙_ C)).hom ▷ (X₁ ⊗ X₂) ≫ (λ_ (X₁ ⊗ X₂)).hom), Category.assoc,
    ← leftUnitor_monoidal, tensorHom_comp_tensorHom]
  simp

/-- Inserting a right unit after `X₁` and a left unit before `X₂`, then interchanging the two
units, changes nothing. -/
@[reassoc]
theorem rightUnitor_inv_tensorHom_leftUnitor_inv_comp_tensorμ (X₁ X₂ : C) :
    ((ρ_ X₁).inv ⊗ₘ (λ_ X₂).inv) ≫ tensorμ X₁ (𝟙_ C) (𝟙_ C) X₂ =
      (ρ_ X₁).inv ⊗ₘ (λ_ X₂).inv := by
  simp only [tensorμ, braiding_tensorUnit_left, tensorHom_def, Category.assoc]
  monoidal

/-- Inserting a left unit before `X₁` and a right unit after `X₂`, then interchanging `X₁` with
`X₂`, is braiding `X₁` past `X₂` and inserting the units on the other sides. -/
@[reassoc]
theorem leftUnitor_inv_tensorHom_rightUnitor_inv_comp_tensorμ (X₁ X₂ : C) :
    ((λ_ X₁).inv ⊗ₘ (ρ_ X₂).inv) ≫ tensorμ (𝟙_ C) X₁ X₂ (𝟙_ C) =
      (β_ X₁ X₂).hom ≫ ((λ_ X₂).inv ⊗ₘ (ρ_ X₁).inv) := by
  simp only [tensorHom_def, leftUnitor_inv_whiskerRight, whiskerLeft_rightUnitor_inv,
    Category.assoc, tensorμ, id_whiskerLeft, whiskerRight_id, whiskerLeft_comp,
    whiskerLeft_rightUnitor]
  monoidal

end Braided

section LaxBraided

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]

open Functor.LaxMonoidal in
/-- For a lax braided functor `F` and morphisms `φ : t ⊗ a ⟶ a'` and `ψ : t' ⊗ b ⟶ b'`, the
tensorators of `F` move past `tensorμ` and past `φ ⊗ ψ`: Mathlib's
`CategoryTheory.MonoidalCategory.tensorμ_comp_μ_tensorHom_μ_comp_μ`, followed by `F.map (φ ⊗ ψ)`.
This is the identity, in each factor, behind the naturality of the tensorator of the functor
`S⁻¹F` induced on Quillen's category `S⁻¹S`. -/
theorem whiskerRight_μ_comp_whiskerLeft_μ_comp_μ_comp_map_tensorμ (F : C ⥤ D) [F.LaxBraided]
    {t t' a b a' b' : C} (φ : t ⊗ a ⟶ a') (ψ : t' ⊗ b ⟶ b') :
    μ F t t' ▷ (F.obj a ⊗ F.obj b) ≫ F.obj (t ⊗ t') ◁ μ F a b ≫ μ F (t ⊗ t') (a ⊗ b) ≫
        F.map (tensorμ t t' a b) ≫ F.map (φ ⊗ₘ ψ) =
      tensorμ (F.obj t) (F.obj t') (F.obj a) (F.obj b) ≫
        ((μ F t a ≫ F.map φ) ⊗ₘ (μ F t' b ≫ F.map ψ)) ≫ μ F a' b' := by
  rw [← tensorHom_def_assoc, ← tensorμ_comp_μ_tensorHom_μ_comp_μ_assoc, ← μ_natural,
    tensorHom_comp_tensorHom_assoc]

end LaxBraided

section Symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- In a symmetric monoidal category, `tensorμ` commutes with the braiding: interchanging and then
braiding `X₁ ⊗ Y₁` past `X₂ ⊗ Y₂` is braiding `X₁` past `X₂` and `Y₁` past `Y₂` and then
interchanging. -/
@[reassoc]
theorem tensorμ_comp_braiding (X₁ X₂ Y₁ Y₂ : C) :
    tensorμ X₁ X₂ Y₁ Y₂ ≫ (β_ (X₁ ⊗ Y₁) (X₂ ⊗ Y₂)).hom =
      ((β_ X₁ X₂).hom ⊗ₘ (β_ Y₁ Y₂).hom) ≫ tensorμ X₂ X₁ Y₂ Y₁ := by
  simp [tensorμ, SymmetricCategory.braiding_swap_eq_inv_braiding Y₁ X₂, tensorHom_def]

/-- In a symmetric monoidal category, braiding `X₁ ⊗ X₂` past `Y₁ ⊗ Y₂` and interchanging is
interchanging and braiding each `Xᵢ` past `Yᵢ`. -/
@[reassoc]
theorem braiding_comp_tensorμ (X₁ X₂ Y₁ Y₂ : C) :
    (β_ (X₁ ⊗ X₂) (Y₁ ⊗ Y₂)).hom ≫ tensorμ Y₁ Y₂ X₁ X₂ =
      tensorμ X₁ X₂ Y₁ Y₂ ≫ ((β_ X₁ Y₁).hom ⊗ₘ (β_ X₂ Y₂).hom) := by
  exact (tensorμ_comp_tensorHom_braiding
    (braidedCentralizer_iff.2 (SymmetricCategory.symmetry X₁ Y₂))).symm

/-- In a symmetric monoidal category, `tensorμ` followed by morphisms `φᵢ : tᵢ ⊗ pᵢ ⟶ qᵢ` commutes
with the braiding: braiding `t₁` past `t₂` and `p₁` past `p₂`, interchanging, and applying
`φ₂ ⊗ φ₁` is interchanging, applying `φ₁ ⊗ φ₂`, and braiding `q₁` past `q₂`. -/
@[reassoc]
theorem braiding_whiskerRight_comp_whiskerLeft_braiding_comp_tensorμ {t₁ t₂ p₁ p₂ q₁ q₂ : C}
    (φ₁ : t₁ ⊗ p₁ ⟶ q₁) (φ₂ : t₂ ⊗ p₂ ⟶ q₂) :
    (β_ t₁ t₂).hom ▷ (p₁ ⊗ p₂) ≫ (t₂ ⊗ t₁) ◁ (β_ p₁ p₂).hom ≫ tensorμ t₂ t₁ p₂ p₁ ≫
        (φ₂ ⊗ₘ φ₁) =
      tensorμ t₁ t₂ p₁ p₂ ≫ (φ₁ ⊗ₘ φ₂) ≫ (β_ q₁ q₂).hom := by
  rw [← tensorHom_def_assoc, ← tensorμ_comp_braiding_assoc, braiding_naturality]

end Symmetric

end TauCeti
