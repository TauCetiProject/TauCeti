/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Opposites
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Adjunctions in the 1-cell opposite bicategory

Reversing the 1-cells of a bicategory exchanges left and right adjoints while keeping 2-cells in
the same direction. An adjunction `f ⊣ g` in `B` gives an adjunction `g.op ⊣ f.op` in `Bᵒᵖ`,
whose unit and counit are the opposites of `adj.unit` and `adj.counit`. The constructions
`Adjunction.op` and `Adjunction.unop` are mutually inverse on specified adjunctions, including
their units and counits, and are bundled as `Adjunction.opEquiv`.

## Main declarations

* `CategoryTheory.Bicategory.Adjunction.op`, `CategoryTheory.Bicategory.Adjunction.unop`:
  transport specified adjunctions between `B` and `Bᵒᵖ`.
* `CategoryTheory.Bicategory.Adjunction.opEquiv`: bijection `(f ⊣ g) ≃ (g.op ⊣ f.op)`.
* `CategoryTheory.Bicategory.Adjunction.op_id`, `CategoryTheory.Bicategory.Adjunction.op_comp`:
  compatibility of 1-cell duality with identity and composite adjunctions.

## References

* G. M. Kelly and R. Street, *Review of the elements of 2-categories*, Category Seminar,
  Lecture Notes in Mathematics **420** (1974), 75–103: duality of 2-categories.
* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738, §5: companion–conjoint adjunctions.
-/

public section

universe w v u

open CategoryTheory Bicategory Opposite

namespace CategoryTheory.Bicategory.Opposite

variable {B : Type u} [Bicategory.{w, v} B]

/-- Two 2-morphisms in `Bᵒᵖ` are equal when their underlying 2-morphisms in `B` are equal. -/
theorem hom₂_ext {a b : Bᵒᵖ} {f g : a ⟶ b} {η θ : f ⟶ g} (h : η.unop2 = θ.unop2) : η = θ := by
  cases η
  cases θ
  exact congrArg _ h

/-- Reversing 1-cells turns the left triangle pasting into the right triangle pasting. -/
@[simp]
theorem unop2_leftZigzag {a b : Bᵒᵖ} {f : a ⟶ b} {g : b ⟶ a}
    (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    (leftZigzag η ε).unop2 = rightZigzag η.unop2 ε.unop2 := by
  rw [leftZigzag_eq, rightZigzag_eq]
  simp

/-- Reversing 1-cells turns the right triangle pasting into the left triangle pasting. -/
@[simp]
theorem unop2_rightZigzag {a b : Bᵒᵖ} {f : a ⟶ b} {g : b ⟶ a}
    (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    (rightZigzag η ε).unop2 = leftZigzag η.unop2 ε.unop2 := by
  rw [rightZigzag_eq, leftZigzag_eq]
  simp

end CategoryTheory.Bicategory.Opposite

namespace CategoryTheory.Bicategory.Adjunction

variable {B : Type u} [Bicategory.{w, v} B]

/-- Reversing 1-cells exchanges left and right adjoints while keeping the unit and counit. -/
def op {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    Adjunction (B := Bᵒᵖ) (a := Opposite.op a) (b := Opposite.op b) g.op f.op where
  unit := Bicategory.Opposite.op2 adj.unit
  counit := Bicategory.Opposite.op2 adj.counit
  left_triangle := by
    apply Bicategory.Opposite.hom₂_ext
    rw [Bicategory.Opposite.unop2_leftZigzag]
    simp only [Bicategory.Opposite.unop2_op2, Bicategory.Opposite.unop2_comp,
      Bicategory.Opposite.bicategory_leftUnitor_hom_unop2,
      Bicategory.Opposite.bicategory_rightUnitor_inv_unop2]
    exact adj.right_triangle
  right_triangle := by
    apply Bicategory.Opposite.hom₂_ext
    rw [Bicategory.Opposite.unop2_rightZigzag]
    simp only [Bicategory.Opposite.unop2_op2, Bicategory.Opposite.unop2_comp,
      Bicategory.Opposite.bicategory_rightUnitor_hom_unop2,
      Bicategory.Opposite.bicategory_leftUnitor_inv_unop2]
    exact adj.left_triangle

/-- The unit of `adj.op` is the 1-cell opposite of `adj.unit`. -/
@[simp]
theorem op_unit {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    adj.op.unit = Bicategory.Opposite.op2 adj.unit := (rfl)

/-- The counit of `adj.op` is the 1-cell opposite of `adj.counit`. -/
@[simp]
theorem op_counit {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    adj.op.counit = Bicategory.Opposite.op2 adj.counit := (rfl)

/-- Recover an adjunction in `B` from an adjunction in the 1-cell opposite `Bᵒᵖ`. -/
def unop {a b : Bᵒᵖ} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    g.unop ⊣ f.unop where
  unit := adj.unit.unop2
  counit := adj.counit.unop2
  left_triangle := by
    simpa only [Bicategory.Opposite.unop2_rightZigzag, Bicategory.Opposite.unop2_comp,
      Bicategory.Opposite.bicategory_rightUnitor_hom_unop2,
      Bicategory.Opposite.bicategory_leftUnitor_inv_unop2] using
      congrArg Bicategory.Opposite.Hom2.unop2 adj.right_triangle
  right_triangle := by
    simpa only [Bicategory.Opposite.unop2_leftZigzag, Bicategory.Opposite.unop2_comp,
      Bicategory.Opposite.bicategory_leftUnitor_hom_unop2,
      Bicategory.Opposite.bicategory_rightUnitor_inv_unop2] using
      congrArg Bicategory.Opposite.Hom2.unop2 adj.left_triangle

/-- The unit of `adj.unop` is the underlying 2-morphism of `adj.unit`. -/
@[simp]
theorem unop_unit {a b : Bᵒᵖ} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    adj.unop.unit = adj.unit.unop2 := (rfl)

/-- The counit of `adj.unop` is the underlying 2-morphism of `adj.counit`. -/
@[simp]
theorem unop_counit {a b : Bᵒᵖ} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    adj.unop.counit = adj.counit.unop2 := (rfl)

/-- Dualizing and then recovering an adjunction preserves its full specified data. -/
@[simp]
theorem unop_op {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    adj.op.unop = adj := by
  ext <;> rfl

/-- Recovering and then dualizing an adjunction preserves its full specified data. -/
@[simp]
theorem op_unop {a b : Bᵒᵖ} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    adj.unop.op = adj := by
  ext <;> rfl

/-- Specified adjunctions correspond bijectively to reversed adjunctions in the 1-cell opposite. -/
def opEquiv {a b : B} (f : a ⟶ b) (g : b ⟶ a) :
    (f ⊣ g) ≃ Adjunction (B := Bᵒᵖ) g.op f.op where
  toFun := op
  invFun := unop
  left_inv := unop_op
  right_inv := op_unop

@[simp]
theorem opEquiv_apply {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    opEquiv f g adj = adj.op := (rfl)

@[simp]
theorem opEquiv_symm_apply {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (adj : Adjunction (B := Bᵒᵖ) g.op f.op) :
    (opEquiv f g).symm adj = adj.unop := (rfl)

/-- The identity adjunction is preserved by 1-cell duality. -/
@[simp]
theorem op_id (a : B) : (Adjunction.id a).op = Adjunction.id (Opposite.op a) := by
  ext
  · apply Bicategory.Opposite.hom₂_ext
    simp [Adjunction.id, Bicategory.unitors_inv_equal]
  · apply Bicategory.Opposite.hom₂_ext
    simp [Adjunction.id, Bicategory.unitors_equal]

/-- The identity adjunction in the 1-cell opposite recovers the original identity adjunction. -/
@[simp]
theorem unop_id (a : Bᵒᵖ) : (Adjunction.id a).unop = Adjunction.id a.unop := by
  ext
  · simp [Adjunction.id, Bicategory.unitors_inv_equal]
  · simp [Adjunction.id, Bicategory.unitors_equal]

/-- Recovering an adjunction from the 1-cell opposite preserves composition of specified
adjunctions. -/
@[simp]
theorem unop_comp {a b c : Bᵒᵖ} {f₁ : a ⟶ b} {g₁ : b ⟶ a}
    {f₂ : b ⟶ c} {g₂ : c ⟶ b} (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    (adj₁.comp adj₂).unop = adj₁.unop.comp adj₂.unop := by
  apply Adjunction.ext
  · simp only [unop_unit, comp_unit, compUnit_eq,
      Bicategory.Opposite.unop2_comp, Bicategory.Opposite.bicategory_whiskerLeft_unop2,
      Bicategory.Opposite.bicategory_whiskerRight_unop2,
      Bicategory.Opposite.bicategory_associator_hom_unop2,
      Bicategory.Opposite.bicategory_associator_inv_unop2,
      Bicategory.Opposite.bicategory_rightUnitor_inv_unop2]
    bicategory
  · simp only [unop_counit, comp_counit, compCounit_eq,
      Bicategory.Opposite.unop2_comp, Bicategory.Opposite.bicategory_whiskerLeft_unop2,
      Bicategory.Opposite.bicategory_whiskerRight_unop2,
      Bicategory.Opposite.bicategory_associator_hom_unop2,
      Bicategory.Opposite.bicategory_associator_inv_unop2,
      Bicategory.Opposite.bicategory_rightUnitor_hom_unop2]
    bicategory

/-- 1-cell duality preserves composition of specified adjunctions, including their units and
counits. -/
@[simp]
theorem op_comp {a b c : B} {f₁ : a ⟶ b} {g₁ : b ⟶ a}
    {f₂ : b ⟶ c} {g₂ : c ⟶ b} (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    (adj₁.comp adj₂).op = adj₁.op.comp adj₂.op := by
  simpa only [unop_op, op_unop] using congrArg op (unop_comp adj₁.op adj₂.op).symm

end CategoryTheory.Bicategory.Adjunction
