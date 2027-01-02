/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.SingleObj

/-!
# Functors to a commutative group

A monoid `A` is a category `SingleObj A` with one object. A functor `F` from a category `D` to
`SingleObj A` assigns an element of `A` to each morphism of `D`, with `F (f ≫ g) = F g * F f`. If
`A` is commutative, the pointwise product of two such functors is again a functor. So the functors
from `D` to `SingleObj A` form a commutative monoid, and a commutative group if `A` is one.
Commutativity is needed: for `D = SingleObj A` and `F` the identity functor, the pointwise square
of `F` is the map `a ↦ a * a`, which is multiplicative on a group only if the group is commutative.

## Main declarations

* `CategoryTheory.SingleObj.instCommMonoidFunctor` and
  `CategoryTheory.SingleObj.instCommGroupFunctor`: the pointwise structures. The values are given by
  `CategoryTheory.Functor.one_map`, `CategoryTheory.Functor.mul_map`,
  `CategoryTheory.Functor.inv_map`, `CategoryTheory.Functor.div_map`,
  `CategoryTheory.Functor.pow_map` and `CategoryTheory.Functor.zpow_map`. The functor `1` exists for
  every monoid `A`, and the inverse for every commutative division monoid;
* `CategoryTheory.SingleObj.evalHom`: the value at a morphism, as a homomorphism to `A`.
-/

public section

open CategoryTheory

universe v u w

variable {D : Type u} [Category.{v} D] {A : Type w}

namespace CategoryTheory.SingleObj

/-- The functor with constant value `1`. -/
instance instOneFunctor [Monoid A] : One (D ⥤ SingleObj A) where
  one := (Functor.const D).obj (star A)

/-- The pointwise product of functors to a commutative monoid. -/
instance instMulFunctor [CommMonoid A] : Mul (D ⥤ SingleObj A) where
  mul F G :=
    { obj _ := star A
      map f := HMul.hMul (α := A) (β := A) (F.map f) (G.map f)
      map_id x := by
        rw [F.map_id, G.map_id, id_as_one, id_as_one, id_as_one]
        exact mul_one (1 : A)
      map_comp f g := by
        rw [F.map_comp, G.map_comp, comp_as_mul, comp_as_mul, comp_as_mul]
        exact mul_mul_mul_comm (G := A) _ _ _ _ }

/-- The pointwise inverse of a functor to a commutative group, or more generally to a commutative
division monoid, such as a commutative group with zero. -/
instance instInvFunctor [DivisionCommMonoid A] : Inv (D ⥤ SingleObj A) where
  inv F := F ⋙ mapHom A A invMonoidHom

end CategoryTheory.SingleObj

namespace CategoryTheory.Functor

/-- The values of the functor `1` are `1`. -/
@[simp]
theorem one_map [Monoid A] {x y : D} (f : x ⟶ y) : (1 : D ⥤ SingleObj A).map f = (1 : A) := (rfl)

/-- The values of a product of functors are the products of their values. -/
@[simp]
theorem mul_map [CommMonoid A] (F G : D ⥤ SingleObj A) {x y : D} (f : x ⟶ y) :
    (F * G).map f = HMul.hMul (α := A) (β := A) (F.map f) (G.map f) := (rfl)

/-- The values of the inverse of a functor are the inverses of its values. -/
@[simp]
theorem inv_map [DivisionCommMonoid A] (F : D ⥤ SingleObj A) {x y : D} (f : x ⟶ y) :
    F⁻¹.map f = Inv.inv (α := A) (F.map f) := (rfl)

end CategoryTheory.Functor

namespace CategoryTheory.SingleObj

/-- Functors to a commutative monoid, as a category with one object, form a commutative monoid under
pointwise multiplication. -/
instance instCommMonoidFunctor [CommMonoid A] : CommMonoid (D ⥤ SingleObj A) where
  mul_assoc F G H := functor_ext fun f ↦ by
    simp only [Functor.mul_map]
    exact mul_assoc (G := A) _ _ _
  one_mul F := functor_ext fun f ↦ by
    simp only [Functor.mul_map, Functor.one_map]
    exact one_mul (M := A) _
  mul_one F := functor_ext fun f ↦ by
    simp only [Functor.mul_map, Functor.one_map]
    exact mul_one (M := A) _
  mul_comm F G := functor_ext fun f ↦ by
    simp only [Functor.mul_map]
    exact mul_comm (G := A) _ _

/-- Functors to a commutative group, as a category with one object, form a commutative group under
pointwise multiplication. -/
instance instCommGroupFunctor [CommGroup A] : CommGroup (D ⥤ SingleObj A) where
  inv_mul_cancel F := functor_ext fun f ↦ by
    simp only [Functor.mul_map, Functor.inv_map, Functor.one_map]
    exact inv_mul_cancel (G := A) _

/-- The value at a morphism `f`, as a homomorphism from the monoid of functors to the commutative
monoid `A`. -/
def evalHom [CommMonoid A] {x y : D} (f : x ⟶ y) : (D ⥤ SingleObj A) →* A where
  toFun F := F.map f
  map_one' := Functor.one_map f
  map_mul' F G := F.mul_map G f

/-- The homomorphism `evalHom f` sends a functor to its value at `f`. -/
@[simp]
theorem evalHom_apply [CommMonoid A] {x y : D} (f : x ⟶ y) (F : D ⥤ SingleObj A) :
    evalHom f F = F.map f := (rfl)

end CategoryTheory.SingleObj

namespace CategoryTheory.Functor

/-- The values of a power of a functor are the powers of its values. -/
@[simp]
theorem pow_map [CommMonoid A] (F : D ⥤ SingleObj A) (n : ℕ) {x y : D} (f : x ⟶ y) :
    (F ^ n).map f = HPow.hPow (α := A) (F.map f) n :=
  map_pow (SingleObj.evalHom f) F n

/-- The values of a quotient of functors are the quotients of their values. -/
@[simp]
theorem div_map [CommGroup A] (F G : D ⥤ SingleObj A) {x y : D} (f : x ⟶ y) :
    (F / G).map f = HDiv.hDiv (α := A) (β := A) (F.map f) (G.map f) :=
  map_div (SingleObj.evalHom f) F G

/-- The values of an integer power of a functor are the integer powers of its values. -/
@[simp]
theorem zpow_map [CommGroup A] (F : D ⥤ SingleObj A) (n : ℤ) {x y : D} (f : x ⟶ y) :
    (F ^ n).map f = HPow.hPow (α := A) (F.map f) n :=
  map_zpow (SingleObj.evalHom f) F n

end CategoryTheory.Functor
