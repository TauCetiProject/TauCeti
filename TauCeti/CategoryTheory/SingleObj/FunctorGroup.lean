/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.SingleObj

/-!
# Functors to a commutative group

A monoid `A` is a category `SingleObj A` with one object. A functor `F` from a category `D` to
`SingleObj A` assigns an element of `A` to each morphism of `D`, with `F (f ≫ g) = F g * F f`. If
`A` is commutative, the pointwise product of two such functors is again a functor. So the functors
from `D` to `SingleObj A` form a commutative monoid, and a commutative group if `A` is one.
Commutativity is needed: for `D = SingleObj A` and `F` the identity functor, the pointwise square
of `F` is the map `a ↦ a * a`, which is multiplicative on a group only if the group is commutative.

## Main declarations

* `CategoryTheory.SingleObj.functor_ext`: functors to `SingleObj A` with the same values on
  morphisms are equal;
* `CategoryTheory.SingleObj.instCommMonoidFunctor` and
  `CategoryTheory.SingleObj.instCommGroupFunctor`: the pointwise structures, with values given by
  `CategoryTheory.SingleObj.one_map`, `CategoryTheory.SingleObj.mul_map` and
  `CategoryTheory.SingleObj.inv_map`.
-/

public section

universe v u w

namespace CategoryTheory.SingleObj

variable {D : Type u} [Category.{v} D] {A : Type w}

/-- The morphism of a one-object category defined by an equality of objects is `1`. -/
theorem eqToHom_eq_one [Monoid A] {x y : SingleObj A} (h : x = y) :
    eqToHom h = (1 : A) := by
  subst h
  exact id_as_one A x

/-- In a one-object category, composition with morphisms defined by equalities of objects does not
change a morphism, as an element of the monoid. -/
theorem eqToHom_comp_comp_eqToHom [Monoid A] {w x y z : SingleObj A} (h : w = x) (f : x ⟶ y)
    (h' : y = z) : eqToHom h ≫ f ≫ eqToHom h' = (f : A) := by
  subst h h'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Two functors to a one-object category are equal if they have the same values on morphisms. -/
theorem functor_ext [Monoid A] {F G : D ⥤ SingleObj A}
    (h : ∀ {x y : D} (f : x ⟶ y), (F.map f : A) = G.map f) : F = G := by
  exact CategoryTheory.Functor.ext (fun _ ↦ Subsingleton.elim (α := Unit) _ _) fun x y f ↦
    (h f).trans (eqToHom_comp_comp_eqToHom _ (G.map f) _).symm

section CommMonoid

variable [CommMonoid A]

/-- The functor with constant value `1`. -/
instance instOneFunctor : One (D ⥤ SingleObj A) where
  one :=
    { obj _ := star A
      map _ := (1 : A)
      map_id _ := (id_as_one A _).symm
      map_comp _ _ := (mul_one (1 : A)).symm }

/-- The pointwise product of functors to a commutative monoid. -/
instance instMulFunctor : Mul (D ⥤ SingleObj A) where
  mul F G :=
    { obj _ := star A
      map f := HMul.hMul (α := A) (β := A) (F.map f) (G.map f)
      map_id x := by
        rw [F.map_id, G.map_id, id_as_one, id_as_one, id_as_one]
        exact mul_one (1 : A)
      map_comp f g := by
        rw [F.map_comp, G.map_comp, comp_as_mul, comp_as_mul, comp_as_mul]
        exact mul_mul_mul_comm (G := A) _ _ _ _ }

/-- The values of the functor `1` are `1`. -/
@[simp]
theorem one_map {x y : D} (f : x ⟶ y) : (1 : D ⥤ SingleObj A).map f = (1 : A) := (rfl)

/-- The values of a product of functors are the products of their values. -/
@[simp]
theorem mul_map (F G : D ⥤ SingleObj A) {x y : D} (f : x ⟶ y) :
    (F * G).map f = HMul.hMul (α := A) (β := A) (F.map f) (G.map f) := (rfl)

/-- Functors to a commutative monoid, as a category with one object, form a commutative monoid under
pointwise multiplication. -/
instance instCommMonoidFunctor : CommMonoid (D ⥤ SingleObj A) where
  mul_assoc F G H := functor_ext fun f ↦ by
    simp only [mul_map]
    exact mul_assoc (G := A) _ _ _
  one_mul F := functor_ext fun f ↦ by
    simp only [mul_map, one_map]
    exact one_mul (M := A) _
  mul_one F := functor_ext fun f ↦ by
    simp only [mul_map, one_map]
    exact mul_one (M := A) _
  mul_comm F G := functor_ext fun f ↦ by
    simp only [mul_map]
    exact mul_comm (G := A) _ _

end CommMonoid

section CommGroup

variable [CommGroup A]

/-- The pointwise inverse of a functor to a commutative group. -/
instance instInvFunctor : Inv (D ⥤ SingleObj A) where
  inv F :=
    { obj _ := star A
      map f := Inv.inv (α := A) (F.map f)
      map_id x := by
        rw [F.map_id, id_as_one, id_as_one]
        exact inv_one (G := A)
      map_comp f g := by
        rw [F.map_comp, comp_as_mul, comp_as_mul]
        exact mul_inv (α := A) _ _ }

/-- The values of the inverse of a functor are the inverses of its values. -/
@[simp]
theorem inv_map (F : D ⥤ SingleObj A) {x y : D} (f : x ⟶ y) :
    F⁻¹.map f = Inv.inv (α := A) (F.map f) := (rfl)

/-- Functors to a commutative group, as a category with one object, form a commutative group under
pointwise multiplication. -/
instance instCommGroupFunctor : CommGroup (D ⥤ SingleObj A) where
  inv_mul_cancel F := functor_ext fun f ↦ by
    simp only [mul_map, inv_map, one_map]
    exact inv_mul_cancel (G := A) _

end CommGroup

end CategoryTheory.SingleObj
