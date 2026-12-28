/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Cast.Commute
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Reciprocal factorials and falling-factorial weights in a division semiring

In a division semiring of characteristic zero, commutative or not, the reciprocal `1 / (a! b!)` of
a product of two factorials can be rewritten with either factorial raised by one, at the cost of
the matching factor: `1 / (a! b!) = 1 / ((a + 1)! b!) * (a + 1)`, and symmetrically in `b`. In
the same way the successor factor of `(n + 1)!` cancels: `(n + 1) (u / (n + 1)!) = u / n!`. These
are the factorial-ratio steps of coefficient comparisons for hypergeometric polynomial families,
whose coefficients carry such reciprocals.

The single-factorial step `1 / n! = 1 / (n + 1)! * (n + 1)`, the case `b = 0`, is stated after
transport along `algebraMap K A` from a semifield `K` to a `K`-algebra `A`, which need not have
inverses: this is the form in which the reciprocals occur in polynomial families over a
`ℚ`-algebra.

In a linearly ordered `K`-algebra the images of the reciprocals `1 / k!` lie in the unit interval.
In an ordered semifield the reciprocals are positive, so for `x ≥ 0` the partial sums
`∑_(k ≤ n) x ^ k / k!` of the exponential series are positive.

The falling-factorial weights `M (M - 1) ⋯ (M - k + 1) r ^ k`, with the falling factorial
`Nat.descFactorial M k`, have a positive sum over `k ≤ M` when `r ≥ 0` in a nontrivial
ordered semiring. In a division semiring of characteristic zero, for `r ≠ 0` and `k ≤ M`, they are
`M! r ^ M` times the Poisson weights `(r⁻¹) ^ (M - k) / (M - k)!` at the reversed index.

## Main results

* `Nat.one_div_factorial_mul_factorial_succ_left`: `1 / (a! b!) = 1 / ((a + 1)! b!) * (a + 1)`.
* `Nat.one_div_factorial_mul_factorial_succ_right`: `1 / (a! b!) = 1 / (a! (b + 1)!) * (b + 1)`.
* `Nat.natCast_add_one_mul_div_factorial_succ`: `(n + 1) (u / (n + 1)!) = u / n!`.
* `Nat.one_div_descFactorial_succ_succ`: in a division ring, for `1 ≤ ν ≤ k`, the reciprocal of
  `(k + 1) k ⋯ (k + 1 - ν)` as a difference of consecutive terms of a sequence.
* `Nat.algebraMap_one_div_factorial_eq_mul`: in a `K`-algebra,
  `algebraMap K A (1 / n!) = algebraMap K A (1 / (n + 1)!) * (n + 1)`.
* `Nat.eq_mul_algebraMap_one_div_factorial_of_natCast_mul`: in a `K`-algebra, dividing
  `n x = y · algebraMap K A (1 / (n - 1)!)` by `n ≠ 0` gives `x = y · algebraMap K A (1 / n!)`.
* `Nat.natCast_factorial_mul_algebraMap_one_div`, `Nat.algebraMap_one_div_mul_natCast_factorial`:
  in a `K`-algebra, `n!` and `algebraMap K A (1 / n!)` are inverse to each other.
* `Nat.algebraMap_one_div_factorial_mem_Icc`: in a linearly ordered `K`-algebra,
  `algebraMap K A (1 / n!) ∈ Set.Icc 0 1`.
* `TauCeti.sum_range_succ_pow_div_factorial_pos`: in an ordered semifield, the partial sum
  `∑_(k ≤ n) x ^ k / k!` of the exponential series is positive for `x ≥ 0`.
* `TauCeti.sum_range_descFactorial_mul_pow_pos`: in a nontrivial ordered semiring, the sum
  `∑_(k ≤ M) M (M - 1) ⋯ (M - k + 1) r ^ k` is positive for `r ≥ 0`.
* `TauCeti.descFactorial_mul_pow_eq_mul_inv_pow_div_factorial`: for `r ≠ 0` and `k ≤ M`,
  `M (M - 1) ⋯ (M - k + 1) r ^ k = M! r ^ M * ((r⁻¹) ^ (M - k) / (M - k)!)`.
-/

public section

namespace Nat

section DivisionSemiring

variable {K : Type*} [DivisionSemiring K] [CharZero K]

/-- For `m ≤ n`, the falling factorial of length `m` at `n` casts to the quotient
`n! / (n - m)!` in a division semiring of characteristic zero. -/
theorem cast_descFactorial_eq_div {n m : ℕ} (hmn : m ≤ n) :
    (n.descFactorial m : K) = n.factorial / (n - m).factorial := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), ← Nat.cast_mul,
    Nat.mul_comm, Nat.factorial_mul_descFactorial hmn]

/-- Raising the left factorial in the reciprocal of a product of factorials:
`1 / (a! b!) = 1 / ((a + 1)! b!) * (a + 1)`. -/
theorem one_div_factorial_mul_factorial_succ_left (a b : ℕ) :
    (1 : K) / (a.factorial * b.factorial) = 1 / ((a + 1).factorial * b.factorial) * (a + 1) := by
  have ha : ((a + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 a.succ_ne_zero
  rw [Nat.factorial_succ, ← Nat.cast_add_one, Nat.cast_mul, mul_assoc, one_div, one_div,
    mul_inv_rev ((a + 1 : ℕ) : K), inv_mul_cancel_right₀ ha]

/-- Raising the right factorial in the reciprocal of a product of factorials:
`1 / (a! b!) = 1 / (a! (b + 1)!) * (b + 1)`. -/
theorem one_div_factorial_mul_factorial_succ_right (a b : ℕ) :
    (1 : K) / (a.factorial * b.factorial) = 1 / (a.factorial * (b + 1).factorial) * (b + 1) := by
  rw [Nat.cast_comm a.factorial, Nat.cast_comm a.factorial,
    one_div_factorial_mul_factorial_succ_left]

/-- Cancelling the successor factor of a factorial: `(n + 1) (u / (n + 1)!) = u / n!`. -/
theorem natCast_add_one_mul_div_factorial_succ (n : ℕ) (u : K) :
    ((n : K) + 1) * (u / (n + 1).factorial) = u / n.factorial := by
  rw [Nat.factorial_succ, Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev, ← mul_assoc u,
    ← Nat.cast_add_one, ← mul_assoc, (Nat.cast_commute (n + 1) (u * _)).eq,
    mul_inv_cancel_right₀ (Nat.cast_ne_zero.2 n.succ_ne_zero)]

end DivisionSemiring

/-- For `1 ≤ ν ≤ k`, in a division ring of characteristic zero, `1 / ((k + 1) k ⋯ (k + 1 - ν))` is
a difference of consecutive terms of the sequence `1 / (ν k (k - 1) ⋯ (k - ν + 1))`. -/
theorem one_div_descFactorial_succ_succ {K : Type*} [DivisionRing K] [CharZero K] {ν k : ℕ}
    (hν : ν ≠ 0) (hk : ν ≤ k) : 1 / ((k + 1).descFactorial (ν + 1) : K) =
      1 / (ν * k.descFactorial ν) - 1 / (ν * (k + 1).descFactorial ν) := by
  -- All terms are casts of rational numbers, so it is enough to prove the identity in `ℚ`.
  suffices h : 1 / ((k + 1).descFactorial (ν + 1) : ℚ) =
      1 / (ν * k.descFactorial ν) - 1 / (ν * (k + 1).descFactorial ν) by
    simpa using congrArg (Rat.cast (K := K)) h
  have h1 := congrArg (Nat.cast (R := ℚ)) (Nat.descFactorial_succ (k + 1) ν)
  rw [Nat.succ_descFactorial_succ, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at h1
  have h2 : (k.descFactorial ν : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.descFactorial_pos.2 hk).ne'
  have h3 : ((k + 1).descFactorial ν : ℚ) ≠ 0 := mod_cast (Nat.descFactorial_pos.2 (by omega)).ne'
  rw [Nat.succ_descFactorial_succ, Nat.cast_mul]
  field_simp
  linear_combination h1

/-- Raising the factorial in the reciprocal `1 / n!`, transported to a `K`-algebra `A`:
`algebraMap K A (1 / n!) = algebraMap K A (1 / (n + 1)!) * (n + 1)`. The algebra `A` need not be a
semifield. Characteristic zero is needed: for `K = A = ZMod 2` and `n = 1` the left side is `1`
and the right side is `1 / 0 * 0 = 0`. -/
theorem algebraMap_one_div_factorial_eq_mul {K A : Type*} [Semifield K] [CharZero K] [Semiring A]
    [Algebra K A] (n : ℕ) :
    algebraMap K A (1 / n.factorial) = algebraMap K A (1 / (n + 1).factorial) * (n + 1) := by
  have h := congrArg (algebraMap K A) (one_div_factorial_mul_factorial_succ_left (K := K) n 0)
  simpa only [Nat.factorial_zero, Nat.cast_one, mul_one, map_mul, map_add, map_natCast, map_one]
    using h

/-- Dividing by `n ≠ 0` in a `K`-algebra turns the factor `1 / (n - 1)!` into `1 / n!`: if
`n x = y · algebraMap K A (1 / (n - 1)!)` then `x = y · algebraMap K A (1 / n!)`. The algebra `A`
need not be commutative or have inverses. -/
theorem eq_mul_algebraMap_one_div_factorial_of_natCast_mul {K A : Type*} [Semifield K]
    [CharZero K] [Semiring A] [Algebra K A] {n : ℕ} (hn : n ≠ 0) {x y : A}
    (h : (n : A) * x = y * algebraMap K A (1 / (n - 1).factorial)) :
    x = y * algebraMap K A (1 / n.factorial) := by
  have hn' : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
  calc x = algebraMap K A (1 / n) * ((n : A) * x) := by
        rw [← mul_assoc, ← map_natCast (algebraMap K A), ← map_mul, one_div_mul_cancel hn',
          map_one, one_mul]
    _ = y * algebraMap K A (1 / n.factorial) := by
        rw [h, ← mul_assoc, Algebra.commutes (1 / (n : K)) y, mul_assoc, ← map_mul,
          one_div_mul_one_div, ← Nat.cast_mul, Nat.mul_factorial_pred hn]

/-- In a `K`-algebra over a semifield of characteristic zero, `n!` is inverse to
`algebraMap K A (1 / n!)`, which for `K = ℚ` is the coefficient of `Xⁿ` in `PowerSeries.exp`. -/
theorem natCast_factorial_mul_algebraMap_one_div {K A : Type*} [Semifield K] [CharZero K]
    [Semiring A] [Algebra K A] (n : ℕ) :
    (n.factorial : A) * algebraMap K A (1 / n.factorial) = 1 := by
  rw [← map_natCast (algebraMap K A), ← map_mul,
    mul_one_div_cancel (Nat.cast_ne_zero.2 n.factorial_ne_zero), map_one]

/-- In a `K`-algebra over a semifield of characteristic zero, `algebraMap K A (1 / n!)` is inverse
to `n!`. -/
theorem algebraMap_one_div_mul_natCast_factorial {K A : Type*} [Semifield K] [CharZero K]
    [Semiring A] [Algebra K A] (n : ℕ) :
    algebraMap K A (1 / n.factorial) * n.factorial = 1 := by
  rw [← (Nat.cast_commute _ _).eq, natCast_factorial_mul_algebraMap_one_div]

/-- The image of a reciprocal factorial lies in the unit interval of a linearly ordered
algebra over a semifield of characteristic zero. -/
theorem algebraMap_one_div_factorial_mem_Icc {K A : Type*} [Semifield K] [CharZero K]
    [Semiring A] [Algebra K A] [LinearOrder A] [IsStrictOrderedRing A] (n : ℕ) :
    algebraMap K A (1 / n.factorial) ∈ Set.Icc (0 : A) 1 := by
  have hpos : (0 : A) < n.factorial := Nat.cast_pos.2 n.factorial_pos
  have hmul := n.algebraMap_one_div_mul_natCast_factorial (K := K) (A := A)
  constructor
  · exact (mul_le_mul_iff_left₀ hpos).1 (by rw [hmul, zero_mul]; exact zero_le_one)
  · apply (mul_le_mul_iff_left₀ hpos).1
    rw [hmul, one_mul]
    exact_mod_cast n.factorial_pos

end Nat

namespace TauCeti

open Finset

/-- In an ordered semifield, for `x ≥ 0` the partial sum `∑_(k ≤ n) x ^ k / k!` of the
exponential series is positive: its terms are nonnegative and the first one is `1`. -/
theorem sum_range_succ_pow_div_factorial_pos {K : Type*} [Semifield K] [LinearOrder K]
    [IsStrictOrderedRing K] {x : K} (hx : 0 ≤ x) (n : ℕ) :
    0 < ∑ k ∈ range (n + 1), x ^ k / k.factorial :=
  sum_pos' (fun k _ => by positivity) ⟨0, by simp, by simp⟩

/-- For `r ≥ 0` the normalizing sum `∑_(k ≤ M) M (M - 1) ⋯ (M - k + 1) rᵏ` is positive: its term
`k = 0` is `1`. -/
theorem sum_range_descFactorial_mul_pow_pos {K : Type*} [Semiring K] [PartialOrder K]
    [IsOrderedRing K] [Nontrivial K] {r : K} (hr : 0 ≤ r) (M : ℕ) :
    0 < ∑ k ∈ range (M + 1), (M.descFactorial k : K) * r ^ k :=
  zero_lt_one.trans_le <| by
    simpa using single_le_sum (f := fun k => (M.descFactorial k : K) * r ^ k)
      (fun k _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr k)) (mem_range.2 M.succ_pos)

open scoped Nat

/-- For `r ≠ 0` and `k ≤ M`, the falling-factorial weight `M (M - 1) ⋯ (M - k + 1) rᵏ` is
`M! rᴹ` times the Poisson weight `(r⁻¹)^(M - k) / (M - k)!`. -/
theorem descFactorial_mul_pow_eq_mul_inv_pow_div_factorial {K : Type*} [DivisionSemiring K]
    [CharZero K] {M : ℕ} {r : K} (hr : r ≠ 0) {k : ℕ} (hk : k ≤ M) :
    (M.descFactorial k : K) * r ^ k = M ! * r ^ M * (r⁻¹ ^ (M - k) / (M - k)!) := by
  have hfac : (M ! : K) = (M - k)! * M.descFactorial k := by
    exact_mod_cast (Nat.factorial_mul_descFactorial hk).symm
  have hpow : r ^ M * r⁻¹ ^ (M - k) = r ^ k := by
    rw [← pow_mul_pow_sub r hk, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ hr)]
  rw [mul_div_assoc', mul_assoc, hpow, hfac, mul_assoc, Nat.cast_comm (M - k)!,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 (M - k).factorial_ne_zero)]

end TauCeti
