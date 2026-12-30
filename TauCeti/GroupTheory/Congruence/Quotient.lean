/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Order.Setoid.Basic

/-!
# Commutative monoids of equivalence classes

Let `r` be an equivalence relation on a type `α` and let `mul` be an operation on `α` which respects
`r`. If `mul` is commutative, associative and unital up to `r`, then the classes of `r` form a
commutative monoid. An example is the monoid of isometry classes of forms under orthogonal sum.
Here `α` need not be a monoid. The quotient of a monoid by a congruence is Mathlib's `Con.Quotient`.

## Main definitions

* `Quotient.commMonoidOfRel`, `Quotient.addCommMonoidOfRel`: the commutative monoid of equivalence
  classes.
* `Quotient.liftMonoidHom`, `Quotient.liftAddMonoidHom`: homomorphisms out of it.
-/

public section

/-- The commutative monoid structure on the classes of an equivalence relation, induced by an
operation on representatives which respects the relation, and is commutative, associative and unital
up to it. -/
@[to_additive
  /-- The additive commutative monoid structure on the classes of an equivalence relation,
induced by an operation on representatives which respects the relation, and is commutative,
associative and unital up to it. -/]
abbrev Quotient.commMonoidOfRel {α : Type*} {r : Setoid α} (one : α) (mul : α → α → α)
    (mul_congr : ∀ {x x' y y'}, r x x' → r y y' → r (mul x y) (mul x' y'))
    (mul_comm : ∀ x y, r (mul x y) (mul y x))
    (mul_assoc : ∀ x y z, r (mul (mul x y) z) (mul x (mul y z)))
    (one_mul : ∀ x, r (mul one x) x) : CommMonoid (Quotient r) where
  one := Quotient.mk r one
  mul := Quotient.map₂ mul fun _ _ h _ _ h' ↦ mul_congr h h'
  mul_comm := Quotient.ind₂ fun x y ↦ Quotient.sound (mul_comm x y)
  mul_assoc x y z := Quotient.inductionOn₃ x y z fun x y z ↦ Quotient.sound (mul_assoc x y z)
  one_mul := Quotient.ind fun x ↦ Quotient.sound (one_mul x)
  mul_one := Quotient.ind fun x ↦ Quotient.sound (r.trans (mul_comm x one) (one_mul x))

/-- The homomorphism out of a monoid of equivalence classes, with operations induced by `one` and
`mul` on representatives, given by a function `f` on representatives which respects the relation and
the operations. -/
@[to_additive
  /-- The homomorphism out of an additive monoid of equivalence classes, with operations induced by
`zero` and `add` on representatives, given by a function `f` on representatives which respects the
relation and the operations. -/]
def Quotient.liftMonoidHom {α A : Type*} {r : Setoid α} [MulOneClass (Quotient r)] [MulOneClass A]
    {one : α} {mul : α → α → α} (mk_one : Quotient.mk r one = 1)
    (mk_mul : ∀ x y, Quotient.mk r (mul x y) = Quotient.mk r x * Quotient.mk r y)
    (f : α → A) (hf : ∀ x y, r x y → f x = f y) (map_one : f one = 1)
    (map_mul : ∀ x y, f (mul x y) = f x * f y) : Quotient r →* A where
  toFun := Quotient.lift f hf
  map_one' := by rw [← mk_one, Quotient.lift_mk, map_one]
  map_mul' := Quotient.ind₂ fun x y ↦ by
    rw [← mk_mul, Quotient.lift_mk, Quotient.lift_mk, Quotient.lift_mk, map_mul]

/-- The homomorphism given by `f` takes the class of `x` to `f x`. -/
@[to_additive (attr := simp)
  /-- The homomorphism given by `f` takes the class of `x` to `f x`. -/]
theorem Quotient.liftMonoidHom_mk {α A : Type*} {r : Setoid α} [MulOneClass (Quotient r)]
    [MulOneClass A] {one : α} {mul : α → α → α} (mk_one : Quotient.mk r one = 1)
    (mk_mul : ∀ x y, Quotient.mk r (mul x y) = Quotient.mk r x * Quotient.mk r y)
    (f : α → A) (hf : ∀ x y, r x y → f x = f y) (map_one : f one = 1)
    (map_mul : ∀ x y, f (mul x y) = f x * f y) (x : α) :
    Quotient.liftMonoidHom mk_one mk_mul f hf map_one map_mul (Quotient.mk r x) = f x :=
  (rfl)
