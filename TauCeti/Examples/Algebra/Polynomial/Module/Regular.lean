/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.GroupWithZero.Action.Regular
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Data.ZMod.Basic
import TauCeti.Algebra.Polynomial.Module.Regular
import TauCeti.RingTheory.Polynomial.Cyclotomic.Factorial

/-!
# Polynomials acting injectively on polynomial modules: checks

Over `ℤ`, the module `ℤ/2` is killed by `2`. On its polynomial module the constant `2` is not
injective, while `C 2 * X + C 1`, whose leading coefficient `2` kills `ℤ/2`, is injective by McCoy's
criterion, through its constant coefficient `1`. The factorial polynomial `P_N`, whose leading
coefficient is a unit, is injective on the polynomial module of `ℤ/2`. On the polynomial module of a
zero module every polynomial is injective.
For `M = R`, McCoy's criterion is Mathlib's McCoy theorem for `R[X]`.
-/

public section

open Polynomial PolynomialModule TauCeti
open scoped nonZeroDivisors

/-- The constant `2` is not injective on the polynomial module of `ℤ/2`: it kills the constant
`1`. So the hypothesis on the leading coefficient cannot be dropped. -/
example : ¬IsSMulRegular (PolynomialModule ℤ (ZMod 2)) (2 : ℤ[X]) := by
  rw [isSMulRegular_iff]
  intro h
  refine one_ne_zero (h 1 fun i ↦ ?_)
  rcases i with _ | i
  · rw [coeff_ofNat_zero]
    decide
  · rw [coeff_ofNat_succ, zero_smul]

/-- The leading coefficient `2` of `C 2 * X + C 1` kills `ℤ/2`. -/
example : ¬IsSMulRegular (ZMod 2) (C 2 * X + C 1 : ℤ[X]).leadingCoeff := by
  rw [leadingCoeff_linear two_ne_zero, isSMulRegular_iff_right_eq_zero_of_smul]
  intro h
  exact one_ne_zero (h 1 (by decide))

/-- Still, `C 2 * X + C 1` is injective on the polynomial module of `ℤ/2`: its constant coefficient
`1` kills no nonzero element. -/
example : IsSMulRegular (PolynomialModule ℤ (ZMod 2)) (C 2 * X + C 1 : ℤ[X]) :=
  isSMulRegular_iff.2 fun m hm ↦ by simpa using hm 0

/-- `P_N` is injective on the polynomial module of `ℤ/2`, which has torsion. -/
example (N : ℕ) : IsSMulRegular (PolynomialModule ℤ (ZMod 2)) (factorialPoly ℤ N) :=
  isSMulRegular_factorialPoly (ZMod 2) N

/-- On the polynomial module of a zero module every polynomial is injective, `0` included. -/
example {M : Type*} [AddCommGroup M] [Module ℤ M] [Subsingleton M] (f : ℤ[X]) :
    IsSMulRegular (PolynomialModule ℤ M) f :=
  isSMulRegular_iff.2 fun _ _ ↦ Subsingleton.elim _ _

/-- For `M = R`, McCoy's criterion is Mathlib's McCoy theorem: `f` acts injectively on
`PolynomialModule R R` exactly when it is a non-zero-divisor of `R[X]`. -/
example {R : Type*} [CommRing R] (f : R[X]) :
    IsSMulRegular (PolynomialModule R R) f ↔ f ∈ R[X]⁰ := by
  rw [isSMulRegular_iff, Polynomial.mem_nonZeroDivisors_iff]
  refine forall_congr' fun a ↦ imp_congr_left ?_
  simp [AddMonoidAlgebra.ext_iff, DFunLike.ext_iff, mul_comm]
