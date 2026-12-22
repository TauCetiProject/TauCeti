/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.ModEq
import TauCeti.Algebra.BigOperators.Ring.Finset

/-!
# Geometric sums and binomial truncations in semirings and rings

Mathlib's `Commute.geom_sum₂_mul_add` and its relatives evaluate the two-variable geometric sum
`S = ∑_{i < m} x ^ i * y ^ (m - 1 - i)` when `x` and `y` commute. Without that hypothesis `S` still
satisfies a telescoping identity, `x * S + y ^ m = S * y + x ^ m`. In a ring it says that `S`
intertwines `x` and `y` up to the error `x ^ m - y ^ m`, so `S` is an exact intertwiner
`x * S = S * y` as soon as `x ^ m = y ^ m`.

The file also records the `k`-th order binomial truncation of `(1 + x) ^ r` and the binomial
expansion and `k`-th order truncation of the geometric sum `∑_{j < r} (1 + x) ^ j` in any
semiring.

In any semiring, vanishing of the `x`-integer `[n]_x = ∑_{i < n} x ^ i` implies `x ^ n = 1`.
For `x ≠ 1`, right cancellation away from zero (`IsRightCancelMulZero`) gives the converse.
If the semiring is also commutative and `x ≠ 1`, a product of `x`-integers, such as the
split-semisimplicity product `∏_{d=1}^{n} [d]_x` of a Hecke algebra, is nonzero exactly when
`x ^ d ≠ 1` for each of its indices `d`. In any commutative ring, a product of factors
`1 - x ^ dᵢ` is `(1 - x) ^ #s` times the product of the `x`-integers `[dᵢ]_x`.

In any ring, the `x`-integers satisfy `[m]_x ∣ [n]_{x ^ m} - n`, `[m]_x ^ 2 ∣ [m n]_x - n [m]_x`,
and `[n]_x ∣ [n]_{x ^ c}` for `c` coprime to `n`.

## Main results

* `TauCeti.mul_geom_sum₂_add_pow`: `x * S + y ^ m = S * y + x ^ m` in any semiring.
* `TauCeti.sum_range_pow_mul_sub_mul_pow`: `∑_{i < n} x ^ i (x - y) y ^ (n - 1 - i) = x ^ n - y ^ n`
  in any ring.
* `TauCeti.one_add_pow_eq_sum_add_pow_mul`: the `k`-th order binomial expansion
  `(1 + x) ^ r = ∑_{i < k} C(r, i) x ^ i + x ^ k ∑_{k ≤ i ≤ r} C(r, i) x ^ (i - k)` in any
  semiring, and its second-order case `TauCeti.one_add_pow_eq_one_add_mul_add_sq_mul`.
* `TauCeti.geom_sum_one_add`: `∑_{j < r} (1 + x) ^ j = ∑_{i < r} C(r, i + 1) x ^ i` in any
  semiring.
* `TauCeti.geom_sum_one_add_eq_sum_add_pow_mul`: the `k`-th order truncation of
  `∑_{j < r} (1 + x) ^ j` in any semiring, and its second-order case
  `TauCeti.geom_sum_one_add_eq_add_choose_mul_add_sq_mul`.
* `TauCeti.pow_eq_one_of_geom_sum_eq_zero`: in any semiring, `∑_{i < n} x ^ i = 0` implies
  `x ^ n = 1`; in particular a root of `T² + T + 1` is a cube root of unity
  (`TauCeti.pow_three_eq_one_of_sq_add_add_one_eq_zero`).
* `TauCeti.geom_sum_eq_zero_iff_pow_eq_one`: in a semiring with `IsRightCancelMulZero` and for
  `x ≠ 1`, `∑_{i < n} x ^ i = 0 ↔ x ^ n = 1`.
* `TauCeti.sq_add_add_one_eq_zero_of_pow_three_eq_one`: conversely, with `IsRightCancelMulZero` a
  cube root of unity other than `1` is a root of `T² + T + 1`.
* `Commute.sq_add_add_one_eq_zero_iff_eq_or_eq_sq`,
  `TauCeti.sq_add_add_one_eq_zero_iff_eq_or_eq_sq`: in a semiring without zero divisors, the roots
  of `T² + T + 1` commuting with a root `ω` are `ω` and `ω²`.
* `TauCeti.prod_geom_sum_ne_zero_iff`: in a commutative semiring with `IsRightCancelMulZero`
  and for `x ≠ 1`, a product of `x`-integers is nonzero exactly when every index `dᵢ` satisfies
  `x ^ dᵢ ≠ 1`.
* `TauCeti.prod_one_sub_pow`: `∏_{i ∈ s} (1 - x ^ dᵢ) = (1 - x) ^ #s ∏_{i ∈ s} [dᵢ]_x` in any
  commutative ring.
* `TauCeti.geom_sum_range_mul`: `[m n]_x = [m]_x [n]_{x ^ m}` in any semiring.
* `TauCeti.geom_sum_eq_one_add_mul_of_pow_eq_zero`: if `x ^ n = 0`, then `S = 1 + x S` for
  `S = ∑_{i < n} x ^ i`, in any semiring.
* `TauCeti.geom_sum_dvd_geom_sum_pow_sub`: `[m]_x` divides `[n]_{x ^ m} - n` in any ring.
* `TauCeti.sq_geom_sum_dvd_geom_sum_range_mul_sub`: `[m]_x ^ 2` divides `[m n]_x - n [m]_x` in
  any ring.
* `TauCeti.geom_sum_dvd_geom_sum_pow_of_coprime`: `[n]_x` divides `[n]_{x ^ c}` for `c` coprime
  to `n`, in any ring.
* `TauCeti.mul_pow_sub_one_dvd_pow_sub_one`: if `c ∣ ∑ i < l, x ^ i` and `∑ i < m, x ^ i` is a
  unit in a commutative ring, then `c * (x ^ m - 1) ∣ x ^ l - 1`.

## Provenance

* `TauCeti.mul_pow_sub_one_dvd_pow_sub_one` is adapted and generalized from `grh-lean`
  (https://github.com/lsernau/grh-lean at commit `cf8d57980d503952316f62ee86a46790e7d60e8c`,
  Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicComparison/Crystalline/ComparisonMap.lean`
  (`New.Variety.CrysPeriodAlgebra.p_mul_teichmuller_sub_one_dvd`).
-/

public section

open Finset

namespace TauCeti

/-! ### Two-variable geometric sums -/

/-- Telescoping a two-variable geometric sum in a noncommutative semiring:
`x * S + y ^ m = S * y + x ^ m` for `S = ∑_{i < m} x ^ i * y ^ (m - 1 - i)`. -/
theorem mul_geom_sum₂_add_pow {S : Type*} [Semiring S] (x y : S) (m : ℕ) :
    x * (∑ i ∈ range m, x ^ i * y ^ (m - 1 - i)) + y ^ m =
      (∑ i ∈ range m, x ^ i * y ^ (m - 1 - i)) * y + x ^ m := by
  have h₁ : ∑ i ∈ range (m + 1), x ^ i * y ^ (m - i) =
      x * (∑ i ∈ range m, x ^ i * y ^ (m - 1 - i)) + y ^ m := by
    rw [sum_range_succ', mul_sum]
    simp [pow_succ', mul_assoc, Nat.sub_sub, add_comm]
  have h₂ : ∑ i ∈ range (m + 1), x ^ i * y ^ (m - i) =
      (∑ i ∈ range m, x ^ i * y ^ (m - 1 - i)) * y + x ^ m := by
    rw [sum_range_succ, sum_mul]
    congr 1
    · refine sum_congr rfl fun i hi ↦ ?_
      have hsub : m - 1 - i + 1 = m - i := by have := mem_range.mp hi; omega
      rw [mul_assoc, ← pow_succ, hsub]
    · simp
  exact h₁.symm.trans h₂

/-- The difference of two powers in a noncommutative ring telescopes:
`∑_{i < n} x ^ i * (x - y) * y ^ (n - 1 - i) = x ^ n - y ^ n`. When `x` and `y` commute this is
Mathlib's `Commute.geom_sum₂_mul`. -/
theorem sum_range_pow_mul_sub_mul_pow {R : Type*} [Ring R] (x y : R) (n : ℕ) :
    ∑ i ∈ range n, x ^ i * (x - y) * y ^ (n - 1 - i) = x ^ n - y ^ n := by
  have hterm : ∀ i ∈ range n, x ^ i * (x - y) * y ^ (n - 1 - i) =
      x ^ (i + 1) * y ^ (n - (i + 1)) - x ^ i * y ^ (n - i) := fun i hi ↦ by
    have h₁ : n - i = n - (i + 1) + 1 := by have := mem_range.mp hi; omega
    have h₂ : n - 1 - i = n - (i + 1) := by omega
    rw [h₁, h₂, pow_succ' y, pow_succ x]
    simp only [mul_sub, sub_mul, mul_assoc]
  rw [sum_congr rfl hterm, sum_range_sub (fun i ↦ x ^ i * y ^ (n - i))]
  simp

/-! ### Binomial and geometric-sum expansions of `1 + x` -/

/-- The `k`-th order binomial expansion of `(1 + x) ^ r` in any semiring:
`(1 + x) ^ r = ∑_{i < k} C(r, i) x ^ i + x ^ k ∑_{k ≤ i ≤ r} C(r, i) x ^ (i - k)`. -/
theorem one_add_pow_eq_sum_add_pow_mul {A : Type*} [Semiring A] (x : A) (r k : ℕ) :
    (1 + x) ^ r = (∑ i ∈ range k, (r.choose i : A) * x ^ i) +
      x ^ k * ∑ i ∈ Ico k (r + 1), (r.choose i : A) * x ^ (i - k) := by
  have hpow : (1 + x) ^ r = ∑ i ∈ range (r + 1), (r.choose i : A) * x ^ i := by
    rw [add_comm, (Commute.one_right x).add_pow]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [one_pow, mul_one, Nat.cast_comm]
  rw [hpow]
  exact sum_range_mul_pow_eq_sum_add_pow_mul (fun i _ ↦ Nat.cast_commute (r.choose i) (x ^ k))
    fun i hi ↦ by rw [Nat.choose_eq_zero_of_lt (by have := (mem_Ico.mp hi).1; omega), Nat.cast_zero]

/-- The second-order binomial expansion of `(1 + x) ^ r` in any semiring:
`(1 + x) ^ r = 1 + r * x + x ^ 2 * ∑_{2 ≤ i ≤ r} C(r, i) x ^ (i - 2)`. -/
theorem one_add_pow_eq_one_add_mul_add_sq_mul {A : Type*} [Semiring A] (x : A) (r : ℕ) :
    (1 + x) ^ r = 1 + (r : A) * x +
      x ^ 2 * ∑ i ∈ Ico 2 (r + 1), (r.choose i : A) * x ^ (i - 2) := by
  have h := one_add_pow_eq_sum_add_pow_mul x r 2
  rw [sum_range_succ, sum_range_one, Nat.choose_zero_right, Nat.choose_one_right,
    pow_zero, pow_one, Nat.cast_one, mul_one] at h
  exact h

/-- The binomial expansion of the geometric sum `∑_{j < r} (1 + x) ^ j` in any semiring:
`∑_{j < r} (1 + x) ^ j = ∑_{i < r} C(r, i + 1) x ^ i`. -/
theorem geom_sum_one_add {A : Type*} [Semiring A] (x : A) (r : ℕ) :
    ∑ j ∈ range r, (1 + x) ^ j = ∑ i ∈ range r, (r.choose (i + 1) : A) * x ^ i := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hpow : (1 + x) ^ r = ∑ i ∈ range (r + 1), (r.choose i : A) * x ^ i := by
      simpa using one_add_pow_eq_sum_add_pow_mul x r (r + 1)
    have hr : ∑ i ∈ range r, (r.choose (i + 1) : A) * x ^ i =
        ∑ i ∈ range (r + 1), (r.choose (i + 1) : A) * x ^ i := by
      rw [sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self r), Nat.cast_zero,
        zero_mul, add_zero]
    rw [sum_range_succ, ih, hpow, hr, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← add_mul, ← Nat.cast_add, add_comm, Nat.choose_succ_succ]

/-- The `k`-th order truncation of the geometric sum `∑_{j < r} (1 + x) ^ j` in any semiring:
`∑_{j < r} (1 + x) ^ j = ∑_{i < k} C(r, i + 1) x ^ i + x ^ k ∑_{k ≤ i < r} C(r, i + 1) x ^ (i - k)`.
-/
theorem geom_sum_one_add_eq_sum_add_pow_mul {A : Type*} [Semiring A] (x : A) (r k : ℕ) :
    ∑ j ∈ range r, (1 + x) ^ j = (∑ i ∈ range k, (r.choose (i + 1) : A) * x ^ i) +
      x ^ k * ∑ i ∈ Ico k r, (r.choose (i + 1) : A) * x ^ (i - k) := by
  rw [geom_sum_one_add]
  exact sum_range_mul_pow_eq_sum_add_pow_mul (fun i _ ↦ Nat.cast_commute (r.choose (i + 1)) (x ^ k))
    fun i hi ↦ by rw [Nat.choose_eq_zero_of_lt (by have := (mem_Ico.mp hi).1; omega), Nat.cast_zero]

/-- The second-order expansion of the geometric sum `∑_{j < r} (1 + x) ^ j` in any semiring:
`∑_{j < r} (1 + x) ^ j = r + C(r, 2) * x + x ^ 2 * ∑_{2 ≤ i < r} C(r, i + 1) x ^ (i - 2)`. -/
theorem geom_sum_one_add_eq_add_choose_mul_add_sq_mul {A : Type*} [Semiring A] (x : A) (r : ℕ) :
    ∑ j ∈ range r, (1 + x) ^ j = (r : A) + (r.choose 2 : A) * x +
      x ^ 2 * ∑ i ∈ Ico 2 r, (r.choose (i + 1) : A) * x ^ (i - 2) := by
  have h := geom_sum_one_add_eq_sum_add_pow_mul x r 2
  rw [sum_range_succ, sum_range_one, Nat.choose_one_right, pow_zero, pow_one, mul_one] at h
  exact h

/-! ### Vanishing of geometric sums and cube roots of unity -/

/-- In any semiring, if the `x`-integer `∑_{i < n} x ^ i` vanishes then `x ^ n = 1`. -/
theorem pow_eq_one_of_geom_sum_eq_zero {R : Type*} [Semiring R] {x : R} {n : ℕ}
    (h : ∑ i ∈ range n, x ^ i = 0) : x ^ n = 1 := by
  have h1 : x * ∑ i ∈ range n, x ^ i + 1 = x ^ n + ∑ i ∈ range n, x ^ i :=
    geom_sum_succ.symm.trans geom_sum_succ'
  simpa [h] using h1.symm

/-- In a semiring with right cancellation away from zero and for `x ≠ 1`, the `x`-integer
`∑_{i < n} x ^ i` vanishes exactly when `x ^ n = 1`. -/
theorem geom_sum_eq_zero_iff_pow_eq_one {R : Type*} [Semiring R] [IsRightCancelMulZero R] {x : R}
    (hx : x ≠ 1) (n : ℕ) : ∑ i ∈ range n, x ^ i = 0 ↔ x ^ n = 1 := by
  refine ⟨pow_eq_one_of_geom_sum_eq_zero, fun h ↦ ?_⟩
  cases n with
  | zero => simp
  | succ m =>
    refine eq_zero_of_mul_eq_self_left hx ?_
    rw [mul_sum]
    simp_rw [← pow_succ']
    rw [sum_range_succ, h, ← pow_zero x, ← sum_range_succ']

/-- In any semiring, a root `x` of `T² + T + 1` is a cube root of unity. -/
theorem pow_three_eq_one_of_sq_add_add_one_eq_zero {R : Type*} [Semiring R] {x : R}
    (h : x ^ 2 + x + 1 = 0) : x ^ 3 = 1 :=
  pow_eq_one_of_geom_sum_eq_zero <| by
    rw [sum_range_succ, geom_sum_two, add_comm, ← add_assoc, h]

/-- In a semiring with right cancellation away from zero, a cube root of unity `x ≠ 1` is a root
of `T² + T + 1`. -/
theorem sq_add_add_one_eq_zero_of_pow_three_eq_one {R : Type*} [Semiring R]
    [IsRightCancelMulZero R] {x : R} (h : x ^ 3 = 1) (hx : x ≠ 1) : x ^ 2 + x + 1 = 0 := by
  have h3 := (geom_sum_eq_zero_iff_pow_eq_one hx 3).mpr h
  rwa [sum_range_succ, geom_sum_two, add_comm, ← add_assoc] at h3

/-- In a semiring without zero divisors, the roots of `T² + T + 1` commuting with a root `ω` are
`ω` and `ω²`. -/
theorem _root_.Commute.sq_add_add_one_eq_zero_iff_eq_or_eq_sq {R : Type*} [Semiring R]
    [NoZeroDivisors R] {ω x : R} (hcomm : Commute x ω) (hω : ω ^ 2 + ω + 1 = 0) :
    x ^ 2 + x + 1 = 0 ↔ x = ω ∨ x = ω ^ 2 := by
  set u := ω ^ 2 + ω
  have hu : u + 1 = 0 := hω
  have hu2 : u * u = 1 := by
    calc u * u = u * u + (u + 1) := by rw [hu, add_zero]
      _ = u * (u + 1) + 1 := by rw [← add_assoc, ← mul_add_one]
      _ = 1 := by rw [hu, mul_zero, zero_add]
  have hω3 : ω ^ 3 = 1 := pow_three_eq_one_of_sq_add_add_one_eq_zero hω
  have hxu : Commute x u := (hcomm.pow_right 2).add_right hcomm
  have hωu : Commute ω u := ((Commute.refl ω).pow_right 2).add_right (Commute.refl ω)
  have hfac : (x + u * ω) * (x + u * ω ^ 2) = x ^ 2 + x + 1 := by
    have hmid : x * (u * ω ^ 2) + u * ω * x = x := by
      calc x * (u * ω ^ 2) + u * ω * x = u * (ω ^ 2 * x) + u * (ω * x) := by
            rw [← mul_assoc, hxu.eq, mul_assoc, (hcomm.pow_right 2).eq, mul_assoc]
        _ = u * (u * x) := by rw [← mul_add, ← add_mul]
        _ = x := by rw [← mul_assoc, hu2, one_mul]
    have hconst : u * ω * (u * ω ^ 2) = 1 := by
      calc u * ω * (u * ω ^ 2) = u * (ω * u) * ω ^ 2 := by simp only [mul_assoc]
        _ = (u * u) * (ω * ω ^ 2) := by rw [hωu.eq]; simp only [mul_assoc]
        _ = 1 := by rw [hu2, one_mul, ← pow_succ', hω3]
    calc (x + u * ω) * (x + u * ω ^ 2) = x * x + (x * (u * ω ^ 2) + u * ω * x) +
          u * ω * (u * ω ^ 2) := by simp only [add_mul, mul_add]; ac_rfl
      _ = x ^ 2 + x + 1 := by rw [← sq, hmid, hconst]
  have hroot (y : R) : x + u * y = 0 ↔ x = y := by
    refine ⟨fun h ↦ ?_, fun h ↦ by
      rw [h, ← one_add_mul, add_comm, hu, zero_mul]⟩
    calc x = x + (u + 1) * y := by rw [hu, zero_mul, add_zero]
      _ = (x + u * y) + y := by rw [add_one_mul, add_assoc]
      _ = y := by rw [h, zero_add]
  rw [← hfac, mul_eq_zero, hroot, hroot]

/-- In a commutative semiring without zero divisors, the roots of `T² + T + 1` are a root `ω` and
its square `ω²`. -/
theorem sq_add_add_one_eq_zero_iff_eq_or_eq_sq {R : Type*} [CommSemiring R] [NoZeroDivisors R]
    {ω : R} (hω : ω ^ 2 + ω + 1 = 0) {x : R} : x ^ 2 + x + 1 = 0 ↔ x = ω ∨ x = ω ^ 2 :=
  (Commute.all x ω).sq_add_add_one_eq_zero_iff_eq_or_eq_sq hω

/-! ### Products, factorizations, and divisibility of geometric sums -/

/-- In a commutative semiring with right cancellation away from zero and for `x ≠ 1`, a product of
`x`-integers `∏_{i ∈ s} ∑_{j < dᵢ} x ^ j` is nonzero exactly when `x ^ dᵢ ≠ 1` for every `i ∈ s`.
-/
theorem prod_geom_sum_ne_zero_iff {R ι : Type*} [CommSemiring R] [IsRightCancelMulZero R] {x : R}
    (hx : x ≠ 1) (s : Finset ι) (d : ι → ℕ) :
    ∏ i ∈ s, ∑ j ∈ range (d i), x ^ j ≠ 0 ↔ ∀ i ∈ s, x ^ d i ≠ 1 := by
  have : Nontrivial R := ⟨⟨x, 1, hx⟩⟩
  simp only [Finset.prod_ne_zero_iff, ne_eq, geom_sum_eq_zero_iff_pow_eq_one hx]

/-- A product of factors `1 - x ^ dᵢ` is `(1 - x) ^ #s` times the product of the
`x`-integers `∑_{j < dᵢ} x ^ j`, in any commutative ring. -/
theorem prod_one_sub_pow {R ι : Type*} [CommRing R] (x : R) (s : Finset ι) (d : ι → ℕ) :
    ∏ i ∈ s, (1 - x ^ d i) = (1 - x) ^ #s * ∏ i ∈ s, ∑ j ∈ range (d i), x ^ j := by
  simp_rw [← mul_neg_geom_sum]
  exact pow_card_mul_prod.symm

/-- The `x`-integer of a product factors as `[m n]_x = [m]_x [n]_{x ^ m}`, in any semiring:
`∑_{i < m n} x ^ i = (∑_{i < m} x ^ i) (∑_{j < n} (x ^ m) ^ j)`. -/
theorem geom_sum_range_mul {R : Type*} [Semiring R] (x : R) (m n : ℕ) :
    ∑ i ∈ range (m * n), x ^ i = (∑ i ∈ range m, x ^ i) * ∑ j ∈ range n, (x ^ m) ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_add_one, sum_range_add, ih, sum_range_succ, mul_add, ← pow_mul, sum_mul _ _ (x ^ _)]
    simp only [add_comm (m * n), pow_add]

/-- If `x ^ n = 0`, the geometric sum `S = ∑_{i < n} x ^ i` satisfies `S = 1 + x * S`, in any
semiring. -/
theorem geom_sum_eq_one_add_mul_of_pow_eq_zero {R : Type*} [Semiring R] {x : R} {n : ℕ}
    (hx : x ^ n = 0) : ∑ i ∈ range n, x ^ i = 1 + x * ∑ i ∈ range n, x ^ i := by
  have h := geom_sum_succ' (x := x) (n := n)
  rw [hx, zero_add, geom_sum_succ, add_comm] at h
  exact h.symm

/-- The `x`-integer `[m]_x` divides `[n]_{x ^ m} - n`, in any ring. -/
theorem geom_sum_dvd_geom_sum_pow_sub {R : Type*} [Ring R] (x : R) (m n : ℕ) :
    ∑ i ∈ range m, x ^ i ∣ ∑ j ∈ range n, (x ^ m) ^ j - n := by
  -- `x ^ m ≡ 1` modulo `[m]_x` because `[m]_x * (x - 1) = x ^ m - 1`.
  have h : ∑ j ∈ range n, (x ^ m) ^ j - n = ∑ j ∈ range n, ((x ^ m) ^ j - 1) := by simp
  rw [h]
  exact dvd_sum fun j _ => (Dvd.intro _ (geom_sum_mul x m)).trans (sub_one_dvd_pow_sub_one _ j)

/-- The `x`-integers satisfy `[m n]_x ≡ n [m]_x` modulo `[m]_x ^ 2`, in any ring. -/
theorem sq_geom_sum_dvd_geom_sum_range_mul_sub {R : Type*} [Ring R] (x : R) (m n : ℕ) :
    (∑ i ∈ range m, x ^ i) ^ 2 ∣ ∑ i ∈ range (m * n), x ^ i - n * ∑ i ∈ range m, x ^ i := by
  rw [geom_sum_range_mul, sq, Nat.cast_comm, ← mul_sub]
  exact mul_dvd_mul_left _ (geom_sum_dvd_geom_sum_pow_sub x m n)

/-- For `c` coprime to `n`, the `x`-integer `[n]_x` divides `[n]_{x ^ c}`, in any ring:
`x ^ n ≡ 1` modulo `[n]_x`, and multiplication by `c` permutes the residues modulo `n`. -/
theorem geom_sum_dvd_geom_sum_pow_of_coprime {R : Type*} [Ring R] (x : R) {n c : ℕ}
    (h : c.Coprime n) : ∑ i ∈ range n, x ^ i ∣ ∑ i ∈ range n, (x ^ c) ^ i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hmaps : Set.MapsTo (fun i ↦ c * i % n) (range n : Set ℕ) (range n : Set ℕ) :=
    fun i _ ↦ mem_range.mpr (Nat.mod_lt _ hn)
  have hinj : Set.InjOn (fun i ↦ c * i % n) (range n : Set ℕ) := fun i hi j hj hij ↦
    (Nat.ModEq.cancel_left_of_coprime h.symm hij).eq_of_lt_of_lt (mem_range.mp hi)
      (mem_range.mp hj)
  have hperm : ∑ i ∈ range n, x ^ (c * i % n) = ∑ i ∈ range n, x ^ i :=
    sum_nbij _ hmaps hinj (surjOn_of_injOn_of_card_le _ hmaps hinj le_rfl) fun _ _ ↦ rfl
  -- Each `x ^ (c i)` differs from `x ^ (c i % n)` by a multiple of `x ^ n - 1 = [n]_x (x - 1)`.
  have hdiff : ∑ i ∈ range n, x ^ i ∣ ∑ i ∈ range n, ((x ^ c) ^ i - x ^ (c * i % n)) := by
    refine dvd_sum fun i _ ↦ ?_
    have hi : (x ^ c) ^ i - x ^ (c * i % n) = ((x ^ n) ^ (c * i / n) - 1) * x ^ (c * i % n) := by
      rw [sub_mul, one_mul, ← pow_mul, ← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [hi]
    exact dvd_mul_of_dvd_left
      ((Dvd.intro _ (geom_sum_mul x n)).trans (sub_one_dvd_pow_sub_one _ _)) _
  simpa [hperm] using dvd_add hdiff (dvd_refl (∑ i ∈ range n, x ^ i))

/-- If `c` divides `∑ i < l, x ^ i` and `∑ i < m, x ^ i` is a unit, then
`c * (x ^ m - 1) ∣ x ^ l - 1`. -/
theorem mul_pow_sub_one_dvd_pow_sub_one {R : Type*} [CommRing R] {c x : R} {m l : ℕ}
    (hc : c ∣ ∑ i ∈ range l, x ^ i) (hu : IsUnit (∑ i ∈ range m, x ^ i)) :
    c * (x ^ m - 1) ∣ x ^ l - 1 := by
  simpa only [geom_sum_mul] using mul_dvd_mul hc (hu.mul_left_dvd.mpr (dvd_refl (x - 1)))

end TauCeti
