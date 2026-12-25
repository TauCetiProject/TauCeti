/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# The bilinear form of a bicharacter on a monoid algebra

A bicharacter `β` on an additive monoid `A` with values in a commutative semiring `R` extends
bilinearly to a form on `R[A]`, with `(e_a, e_b) ↦ β(a, b)`. Pairing with `1 = e_0` on either side
is the augmentation `e_a ↦ 1`.

## Main definitions

* `AddChar.addMonoidAlgebraBilinForm β`: the bilinear extension of `β` to `R[A]`.
-/

public section

namespace AddChar

variable {A R : Type*} [AddMonoid A] [CommSemiring R] (β : AddChar A (AddChar A R))

/-- The bilinear extension `R[A] × R[A] → R` of a bicharacter `β`, `(e_a, e_b) ↦ β(a, b)`. -/
noncomputable def addMonoidAlgebraBilinForm : LinearMap.BilinForm R (AddMonoidAlgebra R A) :=
  Finsupp.linearCombination R (fun a => Finsupp.linearCombination R (fun b => β a b) ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

@[simp]
theorem addMonoidAlgebraBilinForm_single (a b : A) (r s : R) :
    addMonoidAlgebraBilinForm β (AddMonoidAlgebra.single a r) (AddMonoidAlgebra.single b s) =
      r * s * β a b := by
  simp [addMonoidAlgebraBilinForm, mul_assoc]

/-- Pairing with `e_0 = 1` on the left is the augmentation `e_b ↦ 1`. -/
@[simp]
theorem addMonoidAlgebraBilinForm_one_left (x : AddMonoidAlgebra R A) :
    addMonoidAlgebraBilinForm β 1 x = AddMonoidAlgebra.lift R R A 1 x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single b s => simp [AddMonoidAlgebra.one_def]

/-- Pairing with `e_0 = 1` on the right is the augmentation `e_a ↦ 1`. -/
@[simp]
theorem addMonoidAlgebraBilinForm_one_right (x : AddMonoidAlgebra R A) :
    addMonoidAlgebraBilinForm β x 1 = AddMonoidAlgebra.lift R R A 1 x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, LinearMap.add_apply, map_add, hx, hy]
  | single a r => simp [AddMonoidAlgebra.one_def]

end AddChar
