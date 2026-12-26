/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Algebra.Group.Subsemigroup.Defs

/-!
# Commutative submagmas

A multiplicatively closed subset inherits commutativity. This lets identities stated for
commutative magmas restrict to submagmas even when multiplication is nonassociative.
-/

public section

/-- A submagma inherits commutative multiplication. -/
@[to_additive /-- An additive submagma inherits commutative addition. -/]
instance (priority := 75) MulMemClass.toCommMagma {S A : Type*} [CommMagma A]
    [SetLike S A] [MulMemClass S A] (s : S) : CommMagma s :=
  Subtype.val_injective.commMagma Subtype.val (MulMemClass.coe_mul s)
