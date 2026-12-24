/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import TauCeti.LinearAlgebra.Matrix.Charpoly.Zeta
import TauCeti.RingTheory.PowerSeries.EulerTransform

/-!
# The Gauss congruence for traces of powers of integer matrices

For a square integer matrix `A` and a natural number `m`, the integer
`∑_{d ∣ m} μ(d) tr (A ^ (m / d))` is divisible by `m`. For a `1 × 1` matrix this is the necklace
congruence `Int.natCast_dvd_sum_divisors_moebius_mul_pow`.

The proof takes the logarithmic derivative of `f = det (1 - X A)`: by Newton's identities,
`-X f' / f = ∑_{k ≥ 1} tr (A ^ k) X ^ k`. It compares this series with the integral Euler product
`det (1 - X A) = ∏_{r ≥ 1} (1 - X ^ r) ^ (-e r)`.

## Main results

* `Matrix.natCast_dvd_sum_divisors_moebius_mul_trace_pow`: the congruence for an integer matrix.
-/

public section

open Finset PowerSeries
open scoped ArithmeticFunction.Moebius

/-- **Gauss congruence.** For every square integer matrix `A` and natural number `m`, the integer
`∑_{d ∣ m} μ(d) tr (A ^ (m / d))` is divisible by `m`. -/
theorem Matrix.natCast_dvd_sum_divisors_moebius_mul_trace_pow {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix n n ℤ) (m : ℕ) :
    (m : ℤ) ∣ ∑ d ∈ m.divisors, μ d * (A ^ (m / d)).trace := by
  have hN : X * d⁄dX (A.charpolyRev : ℤ⟦X⟧) = (A.charpolyRev : ℤ⟦X⟧) *
      mk fun k ↦ if k = 0 then 0 else -(A ^ k).trace := by
    have hT : (mk fun k ↦ if k = 0 then 0 else -(A ^ k).trace) =
        -(X * mk fun k ↦ (A ^ (k + 1)).trace) := by
      ext k
      cases k <;> simp
    rw [hT]
    linear_combination X * A.mk_trace_pow_succ_mul_charpolyRev
  have h := natCast_dvd_sum_divisors_moebius_mul_of_X_mul_derivative_eq
    A.constantCoeff_coe_charpolyRev hN m
  rw [← dvd_neg, ← sum_neg_distrib]
  convert h using 1
  refine sum_congr rfl fun d hd ↦ ?_
  rw [ite_eq_right (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)).ne', mul_neg]
