/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import TauCeti.Algebra.Group.Finsupp

/-!
# Additive units of monoid algebras

A monoid algebra is additively its coefficient function, by the additive equivalence
`MonoidAlgebra.coeffAddEquiv`. It therefore has trivial additive units whenever its coefficient
semiring does; for commutative coefficient semirings this says that a sum in the monoid algebra
vanishes only when every summand does. The same holds for additive monoid algebras, and so for
multivariate polynomials `MvPolynomial σ R = AddMonoidAlgebra R (σ →₀ ℕ)`. When mapping a
monoid algebra into a semiring with trivial additive units, evaluation at non-zero-divisors
reflects zero if the coefficient map does.
-/

public section

namespace TauCeti

/-- Monoid algebras over coefficients with trivial additive units have trivial additive units. -/
@[to_additive instSubsingletonAddUnitsAddMonoidAlgebra
  /-- Additive monoid algebras over coefficients with trivial additive units have
trivial additive units. -/]
instance instSubsingletonAddUnitsMonoidAlgebra {R M : Type*} [Semiring R]
    [Subsingleton (AddUnits R)] : Subsingleton (AddUnits (MonoidAlgebra R M)) :=
  (AddUnits.map_injective (f := MonoidAlgebra.coeffAddEquiv.toAddMonoidHom)
    MonoidAlgebra.coeff_injective).subsingleton

end TauCeti

namespace MonoidAlgebra

/-- Evaluation of a monoid algebra at right non-zero-divisors in a zero-sum-free semiring
reflects zero when the coefficient map reflects zero. -/
theorem lift_eq_zero_iff {R A M : Type*} [CommSemiring R] [Semiring A] [Monoid M]
    [Algebra R A] [Subsingleton (AddUnits A)] (p : MonoidAlgebra R M) (f : M →* A)
    (hf : ∀ m, f m ∈ nonZeroDivisorsRight A) (hR : ∀ r, algebraMap R A r = 0 → r = 0) :
    lift R A M f p = 0 ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [lift_apply', Finsupp.sum, Finset.sum_eq_zero_iff] at h
  apply coeff_injective
  ext m
  rw [coeff_zero, Finsupp.zero_apply]
  by_cases hm : m ∈ p.coeff.support
  · exact hR _ ((mul_right_mem_nonZeroDivisorsRight_eq_zero_iff (hf m)).mp (h m hm))
  · exact Finsupp.notMem_support_iff.mp hm

end MonoidAlgebra
