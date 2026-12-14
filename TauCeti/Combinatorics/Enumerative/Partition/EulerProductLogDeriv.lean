/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.Combinatorics.Enumerative.Partition.WeightedGenFun
import TauCeti.Combinatorics.Enumerative.Partition.DivisorSum
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# The logarithmic derivative of the Euler product

Write `E = ∏_{k ≥ 1} (1 - Xᵏ)` for the Euler product, which is Mathlib's
`PowerSeries.pentagonalSeries`, and `σ(k)` for the sum of the divisors of `k`. Over every
commutative ring, `X E' = -E · ∑_{k ≥ 1} σ(k) Xᵏ` (DLMF 27.14.7). Coefficientwise, the
coefficients `e_k` of `E` satisfy `k e_k = -∑_{j=1}^{k} σ(j) e_{k-j}` for every `k`.

The partition series `Π = ∑ p(n) Xⁿ` is `Nat.Partition.partCountGenFun 1`. It satisfies
`Π E = 1`, and the divisor-sum recurrence for all partitions gives `X Π' = Π · ∑ σ(k) Xᵏ`.
Applying the derivation `d⁄dX` to `Π E = 1` gives `Π' E + Π E' = 0`, and multiplying by `X E`
gives the identity for `E`.

## Main results

* `Nat.Partition.X_mul_derivative_partCountGenFun_one`: `X Π' = Π · ∑ σ(k) Xᵏ` over every
  commutative semiring.
* `Nat.Partition.partCountGenFun_one_mul_pentagonalSeries`: `Π E = 1`.
* `PowerSeries.X_mul_derivative_pentagonalSeries`: `X E' = -E · ∑ σ(k) Xᵏ`.
* `PowerSeries.natCast_mul_coeff_pentagonalSeries`: `k e_k = -∑_{j=1}^{k} σ(j) e_{k-j}`.

## References

* F. W. J. Olver et al., *NIST Digital Library of Mathematical Functions* (DLMF), 27.14.7.
-/

public section

open Finset PowerSeries

namespace Nat.Partition

/-- The coefficients of the partition series `partCountGenFun 1` are the partition numbers. -/
theorem coeff_partCountGenFun_one {R : Type*} [Semiring R] (n : ℕ) :
    coeff n (partCountGenFun (1 : R)) = Fintype.card n.Partition := by
  simp [coeff_partCountGenFun]

/-- **The formal divisor-sum recurrence for all partitions.** Over every commutative semiring,
the partition series `Π = ∑ p(n) Xⁿ` satisfies `X Π' = Π · ∑ σ(k) Xᵏ`. -/
theorem X_mul_derivative_partCountGenFun_one (R : Type*) [CommSemiring R] :
    X * d⁄dX (partCountGenFun (1 : R)) =
      partCountGenFun (1 : R) * PowerSeries.mk fun k => (ArithmeticFunction.sigma 1 k : R) := by
  have hP : partCountGenFun (1 : R) =
      PowerSeries.mk fun n => (#(restricted n fun _ => True) : R) := by
    ext n
    rw [coeff_partCountGenFun_one, coeff_mk]
    simp [restricted]
  rw [hP]
  simpa only [filter_true, ← ArithmeticFunction.sigma_one_apply] using
    X_mul_derivative_powerSeriesMk_card_restricted R fun _ => True

/-- The partition series and the Euler product are inverse: `Π E = 1`. -/
theorem partCountGenFun_one_mul_pentagonalSeries (R : Type*) [CommRing R] :
    partCountGenFun (1 : R) * pentagonalSeries R = 1 := by
  rw [← TauCeti.formalQPochhammerTail_one]
  exact partCountGenFun_mul_formalQPochhammerTail 1

end Nat.Partition

namespace PowerSeries

/-- **The logarithmic derivative of the Euler product** (DLMF 27.14.7). Over every commutative
ring, the Euler product `E = ∏_{k ≥ 1} (1 - Xᵏ)` satisfies `X E' = -E · ∑_{k ≥ 1} σ(k) Xᵏ`. -/
theorem X_mul_derivative_pentagonalSeries (R : Type*) [CommRing R] :
    X * d⁄dX (pentagonalSeries R) =
      -(pentagonalSeries R * PowerSeries.mk fun k => (ArithmeticFunction.sigma 1 k : R)) := by
  have hPE := Nat.Partition.partCountGenFun_one_mul_pentagonalSeries R
  have hP := Nat.Partition.X_mul_derivative_partCountGenFun_one R
  -- Differentiate `Π E = 1`: `Π E' + E Π' = 0`.
  have hD : d⁄dX (Nat.Partition.partCountGenFun (1 : R) * pentagonalSeries R) = 0 := by
    rw [hPE, derivative_one]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hD
  set E := pentagonalSeries R
  set S := PowerSeries.mk fun k => (ArithmeticFunction.sigma 1 k : R)
  linear_combination (-(X * d⁄dX E + E * S)) * hPE + (E * X) * hD - (E * E) * hP

/-- **The divisor-sum recurrence for the coefficients of the Euler product.** The coefficients
`e_k` of `E = ∏_{k ≥ 1} (1 - Xᵏ)` satisfy `k e_k = -∑_{j=1}^{k} σ(j) e_{k-j}` for every `k`
(both sides vanish at `k = 0`). -/
theorem natCast_mul_coeff_pentagonalSeries (R : Type*) [CommRing R] (k : ℕ) :
    (k : R) * coeff k (pentagonalSeries R) =
      -∑ j ∈ Icc 1 k,
        (ArithmeticFunction.sigma 1 j : R) * coeff (k - j) (pentagonalSeries R) := by
  -- Index the convolution by the exponent `j` of the divisor-sum series, and drop its `j = 0`
  -- term, which vanishes since `σ(0) = 0`.
  rw [← coeff_X_mul_derivative, X_mul_derivative_pentagonalSeries, map_neg, coeff_mul,
    ← Nat.sum_antidiagonal_swap, Nat.sum_antidiagonal_eq_sum_range_succ_mk, range_eq_Ico,
    sum_eq_sum_Ico_succ_bot k.succ_pos]
  simp only [Nat.succ_eq_add_one, Ico_add_one_right_eq_Icc, Prod.swap_prod_mk, coeff_mk,
    ArithmeticFunction.map_zero, Nat.cast_zero, mul_zero, zero_add]
  exact congrArg Neg.neg (sum_congr rfl fun j _ => mul_comm _ _)

end PowerSeries
