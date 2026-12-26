/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Algebra.Jordan.Basic
public import TauCeti.Algebra.Group.Subsemigroup.Defs

/-!
# Jordan subalgebras

The Jordan identity on a commutative magma restricts to every multiplicatively closed
subset (`MulMemClass.instIsCommJordan`), generalizing the subsemiring instance
`NonUnitalSubsemiringClass.instIsCommJordan`.

## References

* Faraut and Korányi, *Analysis on Symmetric Cones*, Chapters I–II.
-/

public section

/-- The commutative Jordan identity restricts to every multiplicatively closed subset. -/
instance (priority := 75) MulMemClass.instIsCommJordan {S A : Type*} [CommMagma A]
    [IsCommJordan A] [SetLike S A] [MulMemClass S A] (s : S) : IsCommJordan s where
  lmul_comm_rmul_rmul x y := Subtype.ext (by
    simp only [MulMemClass.coe_mul, IsCommJordan.lmul_comm_rmul_rmul])
