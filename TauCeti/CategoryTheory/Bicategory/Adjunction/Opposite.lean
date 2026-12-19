/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
public import Mathlib.CategoryTheory.Bicategory.Opposites

/-!
# Adjunctions and square pasting in the 1-cell opposite bicategory

Unwrapping the 1-cell opposite `Bᵒᵖ` of a bicategory `B` sends Mathlib's pasting of
left-adjoint squares to pasting of right-adjoint squares. Horizontal pasting preserves the order
of the two squares, while vertical pasting reverses it. No adjunction data are required for these
2-cell identities.

Reversing 1-cells exchanges left and right adjoints. An adjunction `f ⊣ g` in `B` gives an
adjunction `g.op ⊣ f.op` in `Bᵒᵖ`, with the same unit and counit. Together with
`CategoryTheory.Pseudofunctor.mapAdjunction`, a pseudofunctor `F : Bᵒᵖ ⥤ᵖ C` sends `f ⊣ g`
to `F.map g.op ⊣ F.map f.op`.

## Main results

* `CategoryTheory.Bicategory.unop2_leftAdjointSquare_hcomp`: unwrapping `leftAdjointSquare.hcomp`
  in `Bᵒᵖ` gives `rightAdjointSquare.hcomp` in `B`.
* `CategoryTheory.Bicategory.unop2_leftAdjointSquare_vcomp`: unwrapping `leftAdjointSquare.vcomp`
  in `Bᵒᵖ` reverses the order into `rightAdjointSquare.vcomp` in `B`.
* `CategoryTheory.Bicategory.unop2_leftZigzag`, `CategoryTheory.Bicategory.unop2_rightZigzag`:
  unwrapping a zigzag in `Bᵒᵖ` gives the other zigzag in `B`.
* `CategoryTheory.Bicategory.Adjunction.op`, `CategoryTheory.Bicategory.Adjunction.unop`:
  transport of an adjunction between `B` and `Bᵒᵖ`, exchanging the two adjoints.
* `CategoryTheory.Bicategory.Adjunction.opEquiv`: the bijection between `f ⊣ g` in `B` and
  `g.op ⊣ f.op` in `Bᵒᵖ`.
* `CategoryTheory.Bicategory.Adjunction.op_id`, `CategoryTheory.Bicategory.Adjunction.unop_id`:
  the transport keeps the identity adjunctions.
* `CategoryTheory.Bicategory.Adjunction.op_comp`,
  `CategoryTheory.Bicategory.Adjunction.unop_comp`: the transport keeps the composition of
  adjunctions.

## References

* C. Heyer and L. Mann, *6-functor formalisms and smooth representations*, arXiv:2410.13038
  (2024), §4.4: suave and prim objects as adjoints of kernels.
-/

public section

universe w v u

namespace CategoryTheory.Bicategory

open _root_.Bicategory.Opposite

variable {B : Type u} [Bicategory.{w, v} B]

/-- Unwrapping the 1-cell opposite sends horizontal pasting of left-adjoint squares to
horizontal pasting of right-adjoint squares. -/
@[simp]
theorem unop2_leftAdjointSquare_hcomp {a b c d e f : Bᵒᵖ}
    {g : a ⟶ d} {h : b ⟶ e} {k : c ⟶ f}
    {l₁ : a ⟶ b} {l₂ : d ⟶ e} {l₃ : b ⟶ c} {l₄ : e ⟶ f}
    (α : g ≫ l₂ ⟶ l₁ ≫ h) (β : h ≫ l₄ ⟶ l₃ ≫ k) :
    (leftAdjointSquare.hcomp α β).unop2 = rightAdjointSquare.hcomp α.unop2 β.unop2 := by
  simp only [leftAdjointSquare.hcomp, rightAdjointSquare.hcomp, unop2_comp,
    bicategory_whiskerLeft_unop2, bicategory_whiskerRight_unop2,
    bicategory_associator_hom_unop2, bicategory_associator_inv_unop2]

/-- Unwrapping the 1-cell opposite reverses vertical pasting of left-adjoint squares into
vertical pasting of right-adjoint squares. -/
@[simp]
theorem unop2_leftAdjointSquare_vcomp {a b c d e f : Bᵒᵖ}
    {g₁ : a ⟶ c} {g₂ : c ⟶ e} {h₁ : b ⟶ d} {h₂ : d ⟶ f}
    {l₁ : a ⟶ b} {l₂ : c ⟶ d} {l₃ : e ⟶ f}
    (α : g₁ ≫ l₂ ⟶ l₁ ≫ h₁) (β : g₂ ≫ l₃ ⟶ l₂ ≫ h₂) :
    (leftAdjointSquare.vcomp α β).unop2 = rightAdjointSquare.vcomp β.unop2 α.unop2 := by
  simp only [leftAdjointSquare.vcomp, rightAdjointSquare.vcomp, unop2_comp,
    bicategory_whiskerLeft_unop2, bicategory_whiskerRight_unop2,
    bicategory_associator_hom_unop2, bicategory_associator_inv_unop2]

/-- Two 2-morphisms of the 1-cell opposite are equal if their unwrappings are equal. -/
@[ext]
theorem _root_.Bicategory.Opposite.hom2_ext {a b : Bᵒᵖ} {f g : a ⟶ b} {x y : f ⟶ g}
    (h : x.unop2 = y.unop2) : x = y :=
  (op2_unop2 x).symm.trans ((congrArg op2 h).trans (op2_unop2 y))

/-- Unwrapping the 1-cell opposite turns the left zigzag into the right zigzag. -/
@[simp]
theorem unop2_leftZigzag {a b : Bᵒᵖ} {f : a ⟶ b} {g : b ⟶ a}
    (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    (leftZigzag η ε).unop2 =
      rightZigzag (a := a.unop) (b := b.unop) (f := g.unop) (g := f.unop) η.unop2 ε.unop2 := by
  simp [leftZigzag, rightZigzag, bicategoricalComp]

/-- Unwrapping the 1-cell opposite turns the right zigzag into the left zigzag. -/
@[simp]
theorem unop2_rightZigzag {a b : Bᵒᵖ} {f : a ⟶ b} {g : b ⟶ a}
    (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    (rightZigzag η ε).unop2 =
      leftZigzag (a := a.unop) (b := b.unop) (f := g.unop) (g := f.unop) η.unop2 ε.unop2 := by
  simp [leftZigzag, rightZigzag, bicategoricalComp]

namespace Adjunction

/-- Reversing 1-cells exchanges the two adjoints and keeps the unit and counit. -/
def op {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) : g.op ⊣ f.op where
  unit := op2 adj.unit
  counit := op2 adj.counit
  left_triangle := by
    apply hom2_ext
    simp only [unop2_leftZigzag, unop2_op2, unop2_comp, bicategory_leftUnitor_hom_unop2,
      bicategory_rightUnitor_inv_unop2]
    exact adj.right_triangle
  right_triangle := by
    apply hom2_ext
    simp only [unop2_rightZigzag, unop2_op2, unop2_comp, bicategory_rightUnitor_hom_unop2,
      bicategory_leftUnitor_inv_unop2]
    exact adj.left_triangle

@[simp]
theorem op_unit {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    adj.op.unit = op2 adj.unit := (rfl)

@[simp]
theorem op_counit {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    adj.op.counit = op2 adj.counit := (rfl)

/-- Recover an adjunction from the reversed adjunction in the 1-cell opposite. -/
def unop {a b : Bᵒᵖ} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) : g.unop ⊣ f.unop where
  unit := adj.unit.unop2
  counit := adj.counit.unop2
  left_triangle := by
    have h := congrArg (fun x ↦ x.unop2) adj.right_triangle
    simp only [unop2_rightZigzag, unop2_comp, bicategory_rightUnitor_hom_unop2,
      bicategory_leftUnitor_inv_unop2] at h
    exact h
  right_triangle := by
    have h := congrArg (fun x ↦ x.unop2) adj.left_triangle
    simp only [unop2_leftZigzag, unop2_comp, bicategory_leftUnitor_hom_unop2,
      bicategory_rightUnitor_inv_unop2] at h
    exact h

@[simp]
theorem unop_unit {a b : Bᵒᵖ} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    adj.unop.unit = adj.unit.unop2 := (rfl)

@[simp]
theorem unop_counit {a b : Bᵒᵖ} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    adj.unop.counit = adj.counit.unop2 := (rfl)

/-- Transporting an adjunction to the 1-cell opposite and back gives the original one. -/
@[simp]
theorem unop_op {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) : adj.op.unop = adj := by
  ext <;> simp

/-- Transporting an adjunction from the 1-cell opposite and back gives the original one. -/
@[simp]
theorem op_unop {a b : Bᵒᵖ} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    adj.unop.op = adj := by
  ext <;> simp

/-- Specified adjunctions `f ⊣ g` in `B` correspond to specified adjunctions `g.op ⊣ f.op`
in the 1-cell opposite. -/
def opEquiv {a b : B} (f : a ⟶ b) (g : b ⟶ a) : (f ⊣ g) ≃ (g.op ⊣ f.op) where
  toFun := op
  invFun := unop
  left_inv := unop_op
  right_inv := op_unop

@[simp]
theorem opEquiv_apply {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    opEquiv f g adj = adj.op := (rfl)

@[simp]
theorem opEquiv_symm_apply {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : g.op ⊣ f.op) :
    (opEquiv f g).symm adj = adj.unop := (rfl)

/-- The identity adjunction of `Bᵒᵖ` goes to the identity adjunction of `B`. -/
@[simp]
theorem unop_id (a : Bᵒᵖ) : (Adjunction.id a).unop = Adjunction.id a.unop := by
  ext <;> simp [Adjunction.id, unitors_inv_equal, unitors_equal]

/-- The identity adjunction of `B` goes to the identity adjunction of `Bᵒᵖ`. -/
@[simp]
theorem op_id (a : B) : (Adjunction.id a).op = Adjunction.id (Opposite.op a) := by
  rw [← op_unop (Adjunction.id (Opposite.op a)), unop_id]

/-- Transport to the 1-cell opposite is compatible with the composition of adjunctions. The order
of the two adjunctions does not change, because both adjoints change their places. -/
@[simp]
theorem op_comp {a b c : B} {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}
    (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) : (adj₁.comp adj₂).op = adj₁.op.comp adj₂.op := by
  ext <;> simp [bicategoricalComp]

/-- Transport from the 1-cell opposite is compatible with the composition of adjunctions. -/
@[simp]
theorem unop_comp {a b c : Bᵒᵖ} {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}
    (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) : (adj₁.comp adj₂).unop = adj₁.unop.comp adj₂.unop := by
  ext <;> simp [bicategoricalComp]

end Adjunction

end CategoryTheory.Bicategory
