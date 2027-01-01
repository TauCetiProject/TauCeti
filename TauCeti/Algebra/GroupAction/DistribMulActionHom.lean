/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Hom

/-!
# The additive group of equivariant homomorphisms

Equivariant additive homomorphisms into an additive commutative group form an additive commutative
group under pointwise addition.
-/

public section

namespace DistribMulActionHom

variable {M N : Type*} [Monoid M] [Monoid N] {φ : M →* N} {A : Type*} [AddMonoid A]
  [DistribMulAction M A] {B : Type*} [AddCommGroup B] [DistribMulAction N B]

/-- Pointwise addition of equivariant homomorphisms. -/
instance instAdd : Add (A →ₑ+[φ] B) where
  add f g := { (f : A →+ B) + (g : A →+ B) with
    map_smul' := fun m a ↦ by simp [map_smulₛₗ, smul_add] }

/-- Pointwise negation of equivariant homomorphisms. -/
instance instNeg : Neg (A →ₑ+[φ] B) where
  neg f := { -(f : A →+ B) with map_smul' := fun m a ↦ by simp [map_smulₛₗ, smul_neg] }

/-- The additive commutative group of equivariant homomorphisms. -/
instance instAddCommGroup : AddCommGroup (A →ₑ+[φ] B) where
  add_assoc f g h := ext fun a ↦ add_assoc (f a) (g a) (h a)
  zero_add f := ext fun a ↦ zero_add (f a)
  add_zero f := ext fun a ↦ add_zero (f a)
  add_comm f g := ext fun a ↦ add_comm (f a) (g a)
  neg_add_cancel f := ext fun a ↦ neg_add_cancel (f a)
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp]
theorem add_apply (f g : A →ₑ+[φ] B) (a : A) : (f + g) a = f a + g a := (rfl)

@[simp]
theorem neg_apply (f : A →ₑ+[φ] B) (a : A) : (-f) a = -f a := (rfl)

@[simp]
theorem sub_apply (f g : A →ₑ+[φ] B) (a : A) : (f - g) a = f a - g a := by
  simp [sub_eq_add_neg]

end DistribMulActionHom
