/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Invertible.Basic
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.Regular.SMul
public import Mathlib.Algebra.Ring.NonZeroDivisors

/-!
# Nonzerodivisors under multiplicative isomorphisms

A multiplicative isomorphism `e : R ≃* S`, for instance a ring isomorphism, preserves and reflects
the elements whose left multiplication is injective: `a` is `IsSMulRegular` in `R` if and only if
`e a` is in `S` (`TauCeti.isSMulRegular_map_iff`), and likewise for `IsLeftRegular`
(`TauCeti.isLeftRegular_map_iff`) and `IsRegular` (`TauCeti.isRegular_map_iff`). This
specializes Mathlib's `Equiv.isSMulRegular_congr` to an element acting on its own ring, where the
compatibility hypothesis is `map_mul`.

Over a commutative ring, `IsSMulRegular R a` is equivalent to `a ∈ nonZeroDivisors R`
(`TauCeti.isSMulRegular_iff_mem_nonZeroDivisors`).

Over a scalar ring in which `2` is invertible, doubling is injective on every module
(`TauCeti.isSMulRegular_two`): the module has no `2`-torsion. When `IsSMulRegular M (2 : R)` is
supplied directly, `IsSMulRegular.eq_zero_of_add_self` and `IsSMulRegular.eq_zero_of_eq_neg` deduce
`a = 0` from `a + a = 0` or `a = -a`.

Two companion notions for scalar actions live here as well: `c`-divisibility of a type
(`TauCeti.IsSMulDivisible`), surjectivity of multiplication by `c`, which passes to images under
equivariant surjections (`TauCeti.IsSMulDivisible.of_surjective`), and reductions modulo
a scalar (`TauCeti.IsSMulReductionMod`), the quotients by the multiples of a scalar that
appear in mod-`a` exact sequences for coefficient functors.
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

/-- A type `M` with an action of `R` is *`c`-divisible* if multiplication by `c` is surjective
on `M`. -/
def IsSMulDivisible {R : Type*} (c : R) (M : Type*) [SMul R M] : Prop :=
  Function.Surjective (c • · : M → M)

/-- The defining property of `c`-divisibility, stated as an `Iff` so that it can be used
from other modules. -/
theorem isSMulDivisible_iff {R : Type*} (c : R) (M : Type*) [SMul R M] :
    IsSMulDivisible c M ↔ Function.Surjective (c • · : M → M) :=
  Iff.rfl

/-- The image of a `c`-divisible type under a surjection commuting with multiplication by `c` is
`c`-divisible. -/
theorem IsSMulDivisible.of_surjective {R M N : Type*} [SMul R M] [SMul R N] {c : R} {f : M → N}
    (hf : Function.Surjective f) (hc : ∀ x, f (c • x) = c • f x) (h : IsSMulDivisible c M) :
    IsSMulDivisible c N := fun y ↦ by
  obtain ⟨x, rfl⟩ := hf y
  obtain ⟨x, rfl⟩ := h x
  exact ⟨f x, (hc x).symm⟩

/-- A function `f : A → B`, where `A` carries an action of `R`, is a *reduction modulo `m`*
if it is surjective and `f x = 0` exactly when `x` is a multiple of `m`. This is the notion
`IsReductionMod` of the ShortProof formalization of p-adic comparison: `grh-lean`,
https://github.com/lsernau/grh-lean, file
`src/Lib/PadicComparison/Descent/TestCategory.lean`, declaration
`New.Variety.IsReductionMod`; Apache 2.0, Copyright 2026 Anthropic, PBC. It is unrelated to
`TauCeti.IsReductionMod`, which concerns ring homomorphisms. -/
def IsSMulReductionMod {R A B : Type*} [SMul R A] [Zero B] (m : R) (f : A → B) : Prop :=
  Function.Surjective f ∧ Function.Exact (m • ·) f

/-- The defining property of a reduction modulo `m`, stated as an `Iff` so that it can be
used from other modules. -/
theorem isSMulReductionMod_iff {R A B : Type*} [SMul R A] [Zero B] (m : R) (f : A → B) :
    IsSMulReductionMod m f ↔ Function.Surjective f ∧ Function.Exact (m • ·) f :=
  Iff.rfl

variable {R S F : Type*} [Mul R] [Mul S] [EquivLike F R S] [MulEquivClass F R S]

/-- A multiplicative isomorphism preserves and reflects nonzerodivisors: `e a` is a nonzerodivisor
of `S` if and only if `a` is one of `R`. -/
@[simp]
theorem isSMulRegular_map_iff (e : F) (a : R) : IsSMulRegular S (e a) ↔ IsSMulRegular R a :=
  (Equiv.isSMulRegular_congr (e := EquivLike.toEquiv e) fun b ↦ map_mul e a b).symm

/-- A multiplicative isomorphism preserves and reflects left-regular elements: `e a` is
left-regular in `S` if and only if `a` is left-regular in `R`. -/
@[simp]
theorem isLeftRegular_map_iff (e : F) (a : R) : IsLeftRegular (e a) ↔ IsLeftRegular a := by
  rw [isLeftRegular_iff, isLeftRegular_iff, isSMulRegular_map_iff]

/-- A multiplicative isomorphism preserves and reflects regular elements: `e a` is regular in `S`
if and only if `a` is regular in `R`. -/
@[simp]
theorem isRegular_map_iff (e : F) (a : R) : IsRegular (e a) ↔ IsRegular a := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ ⟨?_, ?_⟩⟩
  · exact (isLeftRegular_map_iff e a).mp h.left
  · intro x y hxy
    exact EquivLike.injective e (h.right (by simpa only [← map_mul] using congrArg e hxy))
  · exact (isLeftRegular_map_iff e a).mpr h.left
  · intro x y hxy
    obtain ⟨x', rfl⟩ := EquivLike.surjective e x
    obtain ⟨y', rfl⟩ := EquivLike.surjective e y
    exact congrArg e (h.right (EquivLike.injective e (by simpa only [← map_mul] using hxy)))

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
