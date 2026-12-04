/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Invertible.Basic
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.Regular.SMul
public import Mathlib.Algebra.Ring.NonZeroDivisors

/-!
# Nonzerodivisors under multiplicative isomorphisms

A multiplicative isomorphism `e : R ≃* S`, for instance a ring isomorphism, preserves and reflects
the elements whose left multiplication is injective: `a` is `IsSMulRegular` in `R` if and only if
`e a` is in `S` (`TauCeti.isSMulRegular_map_iff`). This specializes Mathlib's
`Equiv.isSMulRegular_congr` to an element acting on its own ring, where the compatibility
hypothesis is `map_mul`.

Over a commutative ring, `IsSMulRegular R a` is equivalent to `a ∈ nonZeroDivisors R`
(`TauCeti.isSMulRegular_iff_mem_nonZeroDivisors`).

Over a scalar ring in which `2` is invertible, doubling is injective on every module
(`TauCeti.isSMulRegular_two`): the module has no `2`-torsion. When `IsSMulRegular M (2 : R)` is
supplied directly, `IsSMulRegular.eq_zero_of_add_self` and `IsSMulRegular.eq_zero_of_eq_neg` deduce
`a = 0` from `a + a = 0` or `a = -a`.
-/

public section

namespace TauCeti

/-- Over a commutative ring, scalar multiplication by a ring element is injective exactly
when the element is a nonzerodivisor. -/
theorem isSMulRegular_iff_mem_nonZeroDivisors {R : Type*} [CommRing R] (a : R) :
    IsSMulRegular R a ↔ a ∈ nonZeroDivisors R :=
  isLeftRegular_iff_isRegular.trans isRegular_iff_mem_nonZeroDivisors

/-- Invertibility of `2` in the scalar ring makes doubling injective on the module. -/
theorem isSMulRegular_two (R J : Type*) [CommRing R] [AddCommGroup J] [Module R J]
    [Invertible (2 : R)] : IsSMulRegular J (2 : ℕ) := by
  intro x y h
  apply (isUnit_of_invertible (2 : R)).isSMulRegular J
  simpa only [← Nat.cast_smul_eq_nsmul R, Nat.cast_ofNat] using h

variable {R S F : Type*} [Mul R] [Mul S] [EquivLike F R S] [MulEquivClass F R S]

/-- A multiplicative isomorphism preserves and reflects nonzerodivisors: `e a` is a nonzerodivisor
of `S` if and only if `a` is one of `R`. -/
@[simp]
theorem isSMulRegular_map_iff (e : F) (a : R) : IsSMulRegular S (e a) ↔ IsSMulRegular R a :=
  (Equiv.isSMulRegular_congr (e := EquivLike.toEquiv e) fun b ↦ map_mul e a b).symm

end TauCeti

namespace IsSMulRegular

/-- If scaling by `2` is regular on a module, then `a + a = 0` implies `a = 0`. -/
theorem eq_zero_of_add_self {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (h2 : IsSMulRegular M (2 : R)) {a : M} (h : a + a = 0) : a = 0 :=
  h2 (by simp [two_smul, h])

/-- If scaling by `2` is regular on a module, then `a = -a` implies `a = 0`. -/
theorem eq_zero_of_eq_neg {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    (h2 : IsSMulRegular M (2 : R)) {a : M} (h : a = -a) : a = 0 :=
  h2.eq_zero_of_add_self (eq_neg_iff_add_eq_zero.mp h)

end IsSMulRegular
