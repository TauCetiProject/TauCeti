/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hodge.IntegralCategory
public import TauCeti.Geometry.Hodge.Tate.Twist

/-!
# The Tate twist functor on integral pure Hodge structures

The `m`-th Tate twist `TauCeti.Hodge.HodgeStructureOn.tateTwist` sends a pure Hodge structure of
weight `n` to one of weight `n - 2m`, and acts on integral Hodge morphisms by
`TauCeti.Hodge.HodgeStructure.Hom.tateTwist`. This file packages it as a functor between the
categories `TauCeti.Hodge.HodgeStructureCat` of integral pure Hodge structures. Its functor laws
are `TauCeti.Hodge.HodgeStructure.Hom.tateTwist_id` and
`TauCeti.Hodge.HodgeStructure.Hom.tateTwist_comp`; it is faithful, since it keeps the underlying
integral maps, and additive.

## Main declarations

* `TauCeti.Hodge.HodgeStructureCat.tateTwist`: the Tate twist as a faithful additive functor
  `HodgeStructureCat n ⥤ HodgeStructureCat (n - 2 * m)`.

## References

Voisin, *Hodge Theory and Complex Algebraic Geometry I*, §§7.1–7.2.
-/

public section

namespace TauCeti.Hodge

open CategoryTheory

universe u

namespace HodgeStructureCat

variable {n : ℤ}

/-- The `m`-th Tate twist as a functor from integral pure Hodge structures of weight `n` to those
of weight `n - 2m`. It keeps the lattice, the complexification and the underlying integral maps,
and shifts the Hodge filtration by `m`. -/
@[expose]
noncomputable def tateTwist (m : ℤ) : HodgeStructureCat.{u} n ⥤ HodgeStructureCat.{u} (n - 2 * m)
    where
  obj X := of X.isBaseChangeComplex (X.hs.tateTwist m)
  map f := HodgeStructure.Hom.tateTwist f m
  map_id X := HodgeStructure.Hom.tateTwist_id X.hs m
  map_comp f g := HodgeStructure.Hom.tateTwist_comp g f m

/-- The Tate twist of an object twists its Hodge structure and keeps its carriers. -/
@[simp]
theorem tateTwist_obj (m : ℤ) (X : HodgeStructureCat.{u} n) :
    (tateTwist m).obj X = of X.isBaseChangeComplex (X.hs.tateTwist m) :=
  (rfl)

/-- The Tate twist of a morphism is the twisted Hodge morphism. -/
@[simp]
theorem tateTwist_map (m : ℤ) {X Y : HodgeStructureCat.{u} n} (f : X ⟶ Y) :
    (tateTwist m).map f = HodgeStructure.Hom.tateTwist f m :=
  (rfl)

noncomputable instance (m : ℤ) : (tateTwist (n := n) m).Faithful where
  map_injective {_ _ f g} h := by
    rw [tateTwist_map, tateTwist_map] at h
    exact hom_ext (by simpa using congrArg HodgeStructure.Hom.toIntLinearMap h)

noncomputable instance (m : ℤ) : (tateTwist (n := n) m).Additive where
  map_add {_ _ f g} := HodgeStructure.Hom.tateTwist_add f g m

end HodgeStructureCat

end TauCeti.Hodge
