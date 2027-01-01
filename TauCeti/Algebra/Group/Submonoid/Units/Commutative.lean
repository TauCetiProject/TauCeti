/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.Units

/-!
# Units of a commutative submonoid

Let `S` be a commutative submonoid of a monoid `M` that need not be commutative. The units of `M`
that lie in `S` together with their inverse commute with each other, so the subgroup `S.units` of
`Mˣ` is commutative (`Submonoid.isMulCommutative_units`).
-/

public section

namespace Submonoid

/-- The units of a monoid that lie in a commutative submonoid together with their inverse form a
commutative group. -/
@[to_additive
/-- The additive units of an additive monoid that lie in a commutative additive submonoid together
with their negative form a commutative additive group. -/]
instance isMulCommutative_units {M : Type*} [Monoid M] (S : Submonoid M) [IsMulCommutative S] :
    IsMulCommutative S.units :=
  .of_setLike_mul_comm fun _ ha _ hb ↦ Units.ext <|
    setLike_mul_comm (S.val_mem_of_mem_units ha) (S.val_mem_of_mem_units hb)

end Submonoid
