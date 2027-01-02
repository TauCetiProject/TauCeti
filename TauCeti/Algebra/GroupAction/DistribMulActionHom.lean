/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.FunLike
public import Mathlib.Algebra.GroupWithZero.Action.FunLike
public import Mathlib.GroupTheory.GroupAction.Hom

/-!
# The additive group of equivariant homomorphisms

Equivariant additive homomorphisms into an additive commutative monoid form an additive commutative
monoid under pointwise addition, and a group if the target is a group. The instances `IsAddApply`,
`IsSMulApply` and their variants give the evaluation lemmas of Mathlib, for example `add_apply` and
`sum_apply`.
-/

public section

namespace DistribMulActionHom

variable {M N : Type*} [Monoid M] [Monoid N] {φ : M →* N} {A : Type*} [AddMonoid A]
  [DistribMulAction M A] {B : Type*}

section Monoid

variable [AddCommMonoid B] [DistribMulAction N B]

instance : IsZeroApply (A →ₑ+[φ] B) where

/-- Pointwise addition of equivariant homomorphisms. -/
instance instAdd : Add (A →ₑ+[φ] B) where
  add f g := { (f : A →+ B) + (g : A →+ B) with
    map_smul' := fun m a ↦ by simp [map_smulₛₗ, smul_add] }

instance : IsAddApply (A →ₑ+[φ] B) where

/-- Natural multiples of equivariant homomorphisms. -/
instance instNSMul : SMul ℕ (A →ₑ+[φ] B) where
  smul n f := { n • (f : A →+ B) with
    map_smul' := fun m a ↦ by simp [map_smulₛₗ, smul_comm n] }

instance : IsSMulApply ℕ (A →ₑ+[φ] B) where

/-- The additive commutative monoid of equivariant homomorphisms. -/
instance instAddCommMonoid : AddCommMonoid (A →ₑ+[φ] B) := fast_instance% FunLike.addCommMonoid

end Monoid

section Group

variable [AddCommGroup B] [DistribMulAction N B]

/-- Pointwise negation of equivariant homomorphisms. -/
instance instNeg : Neg (A →ₑ+[φ] B) where
  neg f := { -(f : A →+ B) with map_smul' := fun m a ↦ by simp [map_smulₛₗ, smul_neg] }

instance : IsNegApply (A →ₑ+[φ] B) where

/-- Pointwise subtraction of equivariant homomorphisms. -/
instance instSub : Sub (A →ₑ+[φ] B) where
  sub f g := { (f : A →+ B) - (g : A →+ B) with
    map_smul' := fun m a ↦ by simp [map_smulₛₗ, smul_sub] }

instance : IsSubApply (A →ₑ+[φ] B) where

/-- Integral multiples of equivariant homomorphisms. -/
instance instZSMul : SMul ℤ (A →ₑ+[φ] B) where
  smul n f := { n • (f : A →+ B) with
    map_smul' := fun m a ↦ by simp [map_smulₛₗ, smul_comm n] }

instance : IsSMulApply ℤ (A →ₑ+[φ] B) where

/-- The additive commutative group of equivariant homomorphisms. -/
instance instAddCommGroup : AddCommGroup (A →ₑ+[φ] B) := fast_instance% FunLike.addCommGroup

end Group

end DistribMulActionHom
