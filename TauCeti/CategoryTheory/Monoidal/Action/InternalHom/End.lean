/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.Composition
public import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Internal endomorphism algebras of a monoidal action

If the functor sending `X` to `X ⊙ₗ m` has a right adjoint `R`, the internal
endomorphism object `R.obj m` is an algebra object. Its multiplication is the transpose
of two successive evaluations. Its unit is the transpose of the action unitor.
No braiding, rigidity, semisimplicity or simplicity of the tensor unit is required.
Existence of the right adjoint is a separate representability requirement.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  §7.9, Exercise 7.9.9.
-/

public section

open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
  {m : M} {R : M ⥤ C} (adj : actionRight C m ⊣ R)

/-- The internal endomorphism object of a representable monoidal action is an algebra. -/
@[instance_reducible]
noncomputable def internalEndMonObj : MonObj (R.obj m) where
  one := internalEndOne adj
  mul := internalHomComp adj adj m
  one_mul := by
    exact internalHomComp_one_left adj adj
  mul_one := by
    exact internalHomComp_one_right adj m
  mul_assoc := by
    exact internalHomComp_assoc adj adj adj m

/-- The unit of the internal endomorphism algebra is the transposed action unitor. -/
@[simp] theorem internalEndMonObj_one :
    (internalEndMonObj adj).one = internalEndOne adj := by
  rfl

/-- The multiplication of the internal endomorphism algebra is successive evaluation. -/
@[simp] theorem internalEndMonObj_mul :
    (internalEndMonObj adj).mul = internalHomComp adj adj m := by
  rfl

/-- Right-module associativity in the orientation with the inverse associator. -/
@[reassoc] theorem internalHomComp_self_mul (n : M) :
    R.obj n ◁ internalHomComp adj adj m ≫ internalHomComp adj adj n =
      (α_ (R.obj n) (R.obj m) (R.obj m)).inv ≫
        internalHomComp adj adj n ▷ R.obj m ≫ internalHomComp adj adj n := by
  rw [Iso.eq_inv_comp]
  exact (internalHomComp_assoc adj adj adj n).symm

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
