/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Algebra.BigOperators.Finset.Periodic
import TauCeti.Algebra.BigOperators.ModEq
import Mathlib.Tactic.Ring

/-!
# Geometric sums in semirings and rings

Mathlib's `Commute.geom_sum₂_mul_add` and its relatives evaluate the two-variable geometric sum
`S = ∑_{i < m} x ^ i * y ^ (m - 1 - i)` when `x` and `y` commute. Without that hypothesis `S` still
satisfies a telescoping identity, `x * S + y ^ m = S * y + x ^ m`. In a ring it says that `S`
intertwines `x` and `y` up to the error `x ^ m - y ^ m`, so `S` is an exact intertwiner
`x * S = S * y` as soon as `x ^ m = y ^ m`.

In any semiring, vanishing of the `x`-integer `[n]_x = ∑_{i < n} x ^ i` implies `x ^ n = 1`.
For `x ≠ 1`, right cancellation away from zero (`IsRightCancelMulZero`) gives the converse.
If the semiring is also commutative and `x ≠ 1`, a product of `x`-integers, such as the
split-semisimplicity product `∏_{d=1}^{n} [d]_x` of a Hecke algebra, is nonzero exactly when
`x ^ d ≠ 1` for each of its indices `d`. In any commutative ring, a product of factors
`1 - x ^ dᵢ` is `(1 - x) ^ #s` times the product of the `x`-integers `[dᵢ]_x`.

In any ring, the `x`-integers satisfy `[m]_x ∣ [n]_{x ^ m} - n`, `[m]_x ^ 2 ∣ [m n]_x - n [m]_x`,
and, for `c` coprime to `n`, `[n]_x ∣ [n]_{x ^ c}` and `[n k]_{x ^ c} ≡ k [n]_x` modulo
`x ^ n - 1`.

## Main results

* `TauCeti.mul_geom_sum₂_add_pow`: `x * S + y ^ m = S * y + x ^ m` in any semiring.
* `TauCeti.geom_sum₂_succ_eq_mul_add_pow`: `∑_{i ≤ m} x ^ i * y ^ (m - i) = x * S + y ^ m` in any
  semiring.
* `TauCeti.geom_sum₂_add_two`: the complete homogeneous symmetric polynomials
  `h_m = ∑_{i ≤ m} x ^ i * y ^ (m - i)` in two variables satisfy
  `h_{m + 2} = (x + y) h_{m + 1} - x y h_m` in any commutative ring;
  `TauCeti.geom_sum₂_add_two_add_mul` is the form without subtraction, in a commutative semiring.
* `TauCeti.sum_range_pow_mul_sub_mul_pow`: `∑_{i < n} x ^ i (x - y) y ^ (n - 1 - i) = x ^ n - y ^ n`
  in any ring.
* `TauCeti.pow_eq_one_of_geom_sum_eq_zero`: in any semiring, `∑_{i < n} x ^ i = 0` implies
  `x ^ n = 1`; in particular a root of `T² + T + 1` is a cube root of unity
  (`TauCeti.pow_three_eq_one_of_sq_add_add_one_eq_zero`).
* `TauCeti.pow_three_eq_of_sq_add_mul_add_one_eq_zero`: if `ρ² + cρ + 1 = 0` and `c² = 1`,
  then `ρ³ = c`. Raising both `ρ` and `c` to a power prime to three preserves the equation
  (`TauCeti.pow_sq_add_pow_mul_pow_eq_of_pow_three_eq`).
* `TauCeti.geom_sum_eq_zero_iff_pow_eq_one`: in a semiring with `IsRightCancelMulZero` and for
  `x ≠ 1`, `∑_{i < n} x ^ i = 0 ↔ x ^ n = 1`.
* `TauCeti.sq_add_add_one_eq_zero_of_pow_three_eq_one`: conversely, with `IsRightCancelMulZero` a
  cube root of unity other than `1` is a root of `T² + T + 1`.
* `Commute.sq_add_add_one_eq_zero_iff_eq_or_eq_sq`,
  `TauCeti.sq_add_add_one_eq_zero_iff_eq_or_eq_sq`: in a semiring without zero divisors, the roots
  of `T² + T + 1` commuting with a root `ω` are `ω` and `ω²`.
* `TauCeti.pow_four_eq_self_iff`, `TauCeti.pow_four_eq_self_iff_of_sq_add_add_one`: in a
  commutative ring without zero divisors, the roots of `x⁴ = x` are `0`, `1` and the roots of
  `T² + T + 1`, so `0`, `1`, `ω` and `ω²` given one root `ω`.
* `TauCeti.prod_geom_sum_ne_zero_iff`: in a commutative semiring with `IsRightCancelMulZero`
  and for `x ≠ 1`, a product of `x`-integers is nonzero exactly when every index `dᵢ` satisfies
  `x ^ dᵢ ≠ 1`.
* `TauCeti.prod_one_sub_pow`: `∏_{i ∈ s} (1 - x ^ dᵢ) = (1 - x) ^ #s ∏_{i ∈ s} [dᵢ]_x` in any
  commutative ring.
* `TauCeti.geom_sum_range_mul`: `[m n]_x = [m]_x [n]_{x ^ m}` in any semiring.
* `TauCeti.geom_sum_eq_one_add_mul_of_pow_eq_zero`: if `x ^ n = 0`, then `S = 1 + x S` for
  `S = ∑_{i < n} x ^ i`, in any semiring.
* `TauCeti.pow_mul_geom_sum_of_pow_eq_one`, `TauCeti.geom_sum_mul_pow_of_pow_eq_one`: if
  `x ^ n = 1`, then `∑_{i < n} x ^ i` absorbs the powers of `x` on both sides, in any semiring.
* `TauCeti.one_sub_mul_geom_sum_of_pow_eq_one`: if `x ^ n = 1`, then
  `(1 - x) ∑_{i < n} x ^ i = 0`, in any ring.
* `TauCeti.one_sub_mul_sum_geom_sum`, `TauCeti.sum_geom_sum_mul_one_sub`: the product of `1 - x`
  and `∑_{j < n} [j]_x`, in either order, is `n - [n]_x`, in any ring.
* `TauCeti.geom_sum_dvd_geom_sum_pow_sub`: `[m]_x` divides `[n]_{x ^ m} - n` in any ring.
* `TauCeti.sq_geom_sum_dvd_geom_sum_range_mul_sub`: `[m]_x ^ 2` divides `[m n]_x - n [m]_x` in
  any ring.
* `TauCeti.pow_sub_one_dvd_geom_sum_pow_sub_of_coprime`,
  `TauCeti.pow_sub_one_dvd_geom_sum_range_mul_pow_sub_of_coprime`: `x ^ n - 1` divides
  `[n]_{x ^ c} - [n]_x`, and more generally `[n k]_{x ^ c} - k [n]_x`, for `c` coprime to `n`, in
  any ring.
* `TauCeti.geom_sum_dvd_geom_sum_pow_of_coprime`: `[n]_x` divides `[n]_{x ^ c}` for `c` coprime
  to `n`, in any ring.
* `TauCeti.mul_pow_sub_one_dvd_pow_sub_one`: if `c ∣ ∑ i < l, x ^ i` and `∑ i < m, x ^ i` is a
  unit in a commutative ring, then `c * (x ^ m - 1) ∣ x ^ l - 1`.
* `TauCeti.one_sub_sq_mul_sum_succ_mul_pow`, `TauCeti.one_sub_pow_three_mul_sum_succ_sq_mul_pow`:
  closed forms of the weighted geometric sums `∑_{i < n} (i + 1) xⁱ` and `∑_{i < n} (i + 1)² xⁱ`,
  multiplied by `(1 - x) ^ 2` and `(1 - x) ^ 3` respectively, in any commutative ring.

* `TauCeti.one_sub_sq_mul_sum_range_mul_pow_sub_one`,
  `TauCeti.one_sub_pow_three_mul_sum_range_sq_mul_pow_sub_one`: closed forms of
  `∑_{i ≤ n} i x ^ (i - 1)` and `∑_{i ≤ n} i ² x ^ (i - 1)` after multiplying by `(1 - x) ^ 2`
  and `(1 - x) ^ 3`, in any commutative ring.

* `TauCeti.iterate_smul_pow`: the `n`-fold iterate of `z ↦ c • z ^ k` is
  `z ↦ c ^ (∑_{j < n} k ^ j) • z ^ (k ^ n)`.

* `Units.pow_mul_sum_inv_pow_succ`: `t ^ n * ∑_{i < n} t⁻¹ ^ (i + 1) = ∑_{i < n} t ^ i` for a unit
  `t` of any semiring.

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

/-- Splitting off the last term of a two-variable geometric sum, in a noncommutative semiring:
`∑_{i ≤ m} x ^ i * y ^ (m - i) = x * ∑_{i < m} x ^ i * y ^ (m - 1 - i) + y ^ m`. Mathlib's
`geom_sum₂_succ_eq` splits off the first term instead, in a commutative ring. -/
theorem geom_sum₂_succ_eq_mul_add_pow {S : Type*} [Semiring S] (x y : S) (m : ℕ) :
    ∑ i ∈ range (m + 1), x ^ i * y ^ (m - i) =
      x * (∑ i ∈ range m, x ^ i * y ^ (m - 1 - i)) + y ^ m := by
  rw [sum_range_succ', mul_sum, pow_zero, one_mul, Nat.sub_zero]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [show m - (i + 1) = m - 1 - i by omega, pow_succ', mul_assoc]

/-- Telescoping a two-variable geometric sum in a noncommutative semiring:
`x * S + y ^ m = S * y + x ^ m` for `S = ∑_{i < m} x ^ i * y ^ (m - 1 - i)`. -/
theorem mul_geom_sum₂_add_pow {S : Type*} [Semiring S] (x y : S) (m : ℕ) :
    x * (∑ i ∈ range m, x ^ i * y ^ (m - 1 - i)) + y ^ m =
      (∑ i ∈ range m, x ^ i * y ^ (m - 1 - i)) * y + x ^ m := by
  have h₁ := geom_sum₂_succ_eq_mul_add_pow x y m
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

/-- **The recurrence of the complete homogeneous symmetric polynomials in two variables**, in a
commutative semiring: `h_m = ∑_{i ≤ m} x ^ i * y ^ (m - i)` satisfies
`h_{m + 2} + x y h_m = (x + y) h_{m + 1}`. -/
theorem geom_sum₂_add_two_add_mul {R : Type*} [CommSemiring R] (x y : R) (m : ℕ) :
    ∑ i ∈ range (m + 3), x ^ i * y ^ (m + 2 - i) +
        x * y * ∑ i ∈ range (m + 1), x ^ i * y ^ (m - i) =
      (x + y) * ∑ i ∈ range (m + 2), x ^ i * y ^ (m + 1 - i) := by
  have h₁ : ∑ i ∈ range (m + 3), x ^ i * y ^ (m + 2 - i) =
      x * (∑ i ∈ range (m + 2), x ^ i * y ^ (m + 1 - i)) + y ^ (m + 2) :=
    geom_sum₂_succ_eq_mul_add_pow x y (m + 2)
  have h₂ : y * ∑ i ∈ range (m + 2), x ^ i * y ^ (m + 1 - i) =
      x * y * ∑ i ∈ range (m + 1), x ^ i * y ^ (m - i) + y ^ (m + 2) := by
    rw [geom_sum₂_succ_eq_mul_add_pow x y (m + 1)]
    simp only [Nat.add_sub_cancel]
    ring
  rw [h₁, add_mul, h₂]
  ring

/-- **The recurrence of the complete homogeneous symmetric polynomials in two variables**, in a
commutative ring: `h_m = ∑_{i ≤ m} x ^ i * y ^ (m - i)` satisfies
`h_{m + 2} = (x + y) h_{m + 1} - x y h_m`. -/
theorem geom_sum₂_add_two {R : Type*} [CommRing R] (x y : R) (m : ℕ) :
    ∑ i ∈ range (m + 3), x ^ i * y ^ (m + 2 - i) =
      (x + y) * ∑ i ∈ range (m + 2), x ^ i * y ^ (m + 1 - i) -
        x * y * ∑ i ∈ range (m + 1), x ^ i * y ^ (m - i) := by
  rw [← geom_sum₂_add_two_add_mul, add_sub_cancel_right]

/-! ### Geometric sums of a root of unity -/

/-- If `x ^ n = 1`, then `∑ i < n, x ^ i` absorbs the powers of `x` on the left. -/
theorem pow_mul_geom_sum_of_pow_eq_one {R : Type*} [Semiring R] {x : R} {n : ℕ} (hx : x ^ n = 1)
    (k : ℕ) : x ^ k * ∑ i ∈ range n, x ^ i = ∑ i ∈ range n, x ^ i := by
  have h : x * ∑ i ∈ range n, x ^ i = ∑ i ∈ range n, x ^ i :=
    map_sum_range_eq_self_of_periodic (AddMonoidHom.mulLeft x) (fun i ↦ x ^ i) (by simp [hx])
      fun i ↦ pow_succ' x i
  induction k with
  | zero => rw [pow_zero, one_mul]
  | succ k ih => rw [pow_succ, mul_assoc, h, ih]

/-- If `x ^ n = 1`, then `∑ i < n, x ^ i` absorbs the powers of `x` on the right. -/
theorem geom_sum_mul_pow_of_pow_eq_one {R : Type*} [Semiring R] {x : R} {n : ℕ} (hx : x ^ n = 1)
    (k : ℕ) : (∑ i ∈ range n, x ^ i) * x ^ k = ∑ i ∈ range n, x ^ i := by
  have h : Commute (x ^ k) (∑ i ∈ range n, x ^ i) :=
    Commute.sum_right _ _ _ fun i _ ↦ Commute.pow_pow_self x k i
  rw [← h.eq, pow_mul_geom_sum_of_pow_eq_one hx]

/-- If `x ^ n = 1`, then `1 - x` annihilates `∑ i < n, x ^ i`, in any ring. -/
theorem one_sub_mul_geom_sum_of_pow_eq_one {R : Type*} [Ring R] {x : R} {n : ℕ} (hx : x ^ n = 1) :
    (1 - x) * ∑ i ∈ range n, x ^ i = 0 := by
  rw [mul_neg_geom_sum, hx, sub_self]

/-! ### Sums of geometric sums -/

/-- Telescoping a sum of geometric sums: `(1 - x) ∑_{j < n} (1 + x + ⋯ + x ^ (j - 1))` is
`n - (1 + x + ⋯ + x ^ (n - 1))`, in any ring. -/
theorem one_sub_mul_sum_geom_sum {R : Type*} [Ring R] (x : R) (n : ℕ) :
    (1 - x) * ∑ j ∈ range n, ∑ i ∈ range j, x ^ i = n - ∑ j ∈ range n, x ^ j := by
  simp only [mul_sum (range n), mul_neg_geom_sum]
  simp

/-- Telescoping a sum of geometric sums: `(∑_{j < n} (1 + x + ⋯ + x ^ (j - 1))) (1 - x)` is
`n - (1 + x + ⋯ + x ^ (n - 1))`, in any ring. -/
theorem sum_geom_sum_mul_one_sub {R : Type*} [Ring R] (x : R) (n : ℕ) :
    (∑ j ∈ range n, ∑ i ∈ range j, x ^ i) * (1 - x) = n - ∑ j ∈ range n, x ^ j := by
  simp only [sum_mul (range n), geom_sum_mul_neg]
  simp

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
  refine ⟨pow_eq_one_of_geom_sum_eq_zero, fun h ↦ eq_zero_of_mul_eq_self_left hx ?_⟩
  simpa only [pow_one] using pow_mul_geom_sum_of_pow_eq_one h 1

/-- In any semiring, a root `x` of `T² + T + 1` is a cube root of unity. -/
theorem pow_three_eq_one_of_sq_add_add_one_eq_zero {R : Type*} [Semiring R] {x : R}
    (h : x ^ 2 + x + 1 = 0) : x ^ 3 = 1 :=
  pow_eq_one_of_geom_sum_eq_zero <| by
    rw [sum_range_succ, geom_sum_two, add_comm, ← add_assoc, h]

/-- A root of `T² + c T + 1` with `c² = 1` has cube `c`. -/
theorem pow_three_eq_of_sq_add_mul_add_one_eq_zero {R : Type*} [Semiring R] {ρ c : R}
    (hz : ρ ^ 2 + c * ρ + 1 = 0) (hc2 : c ^ 2 = 1) : ρ ^ 3 = c := by
  have hsum : ∑ i ∈ range 3, c ^ i * ρ ^ (3 - 1 - i) = 0 := by
    norm_num [sum_range_succ, hc2, hz]
  have h := mul_geom_sum₂_add_pow c ρ 3
  simpa only [hsum, mul_zero, zero_mul, zero_add, pow_succ c 2, hc2, one_mul] using h

/-- If `ρ³ = c` and `c² = 1`, raising both `ρ` and `c` to a power prime to three
preserves `ρ² + cρ`. -/
theorem pow_sq_add_pow_mul_pow_eq_of_pow_three_eq {R : Type*} [Semiring R] {ρ c : R}
    (h3 : ρ ^ 3 = c) (hc2 : c ^ 2 = 1) {a : ℕ} (ha : ¬ 3 ∣ a) :
    (ρ ^ a) ^ 2 + c ^ a * ρ ^ a = ρ ^ 2 + c * ρ := by
  have h6 : ρ ^ 6 = 1 := by rw [show 6 = 3 * 2 from rfl, pow_mul, h3, hc2]
  have hs : (ρ ^ a) ^ 2 = ρ ^ (a * 2 % 6) := by
    rw [← pow_mul, pow_eq_pow_mod (a * 2) h6]
  have hp : c ^ a * ρ ^ a = ρ ^ ((3 * a + a) % 6) := by
    rw [← h3, ← pow_mul, ← pow_add, pow_eq_pow_mod (3 * a + a) h6]
  have h4 : c * ρ = ρ ^ 4 := by rw [pow_succ ρ 3, h3]
  rw [hs, hp, h4]
  have h : (a * 2 % 6 = 2 ∧ (3 * a + a) % 6 = 4) ∨
      (a * 2 % 6 = 4 ∧ (3 * a + a) % 6 = 2) := by
    rcases (by omega : a % 3 = 1 ∨ a % 3 = 2) with ha | ha <;> omega
  rcases h with ⟨h₂, h₄⟩ | ⟨h₄, h₂⟩
  · rw [h₂, h₄]
  · rw [h₂, h₄, add_comm]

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

/-- In a commutative ring without zero divisors, the roots of `x⁴ = x` are `0`, `1` and the roots
of `T² + T + 1`, since `x⁴ - x = x (x - 1) (x² + x + 1)`. -/
theorem pow_four_eq_self_iff {R : Type*} [CommRing R] [NoZeroDivisors R] {x : R} :
    x ^ 4 = x ↔ x = 0 ∨ x = 1 ∨ x ^ 2 + x + 1 = 0 := by
  rw [← sub_eq_zero, show x ^ 4 - x = x * ((x - 1) * (x ^ 2 + x + 1)) by ring, mul_eq_zero,
    mul_eq_zero, sub_eq_zero]

/-- In a commutative ring without zero divisors containing a root `ω` of `T² + T + 1`, the roots
of `x⁴ = x` are `0`, `1`, `ω` and `ω²`. -/
theorem pow_four_eq_self_iff_of_sq_add_add_one {R : Type*} [CommRing R] [NoZeroDivisors R]
    {ω : R} (hω : ω ^ 2 + ω + 1 = 0) {x : R} : x ^ 4 = x ↔ x = 0 ∨ x = 1 ∨ x = ω ∨ x = ω ^ 2 := by
  rw [pow_four_eq_self_iff, sq_add_add_one_eq_zero_iff_eq_or_eq_sq hω]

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

/-- For `c` coprime to `n`, the `x`-integers `[n]_{x ^ c}` and `[n]_x` agree modulo `x ^ n - 1`, in
any ring: multiplication by `c` permutes the residues modulo `n`. -/
theorem pow_sub_one_dvd_geom_sum_pow_sub_of_coprime {R : Type*} [Ring R] (x : R) {n c : ℕ}
    (h : c.Coprime n) : x ^ n - 1 ∣ ∑ i ∈ range n, (x ^ c) ^ i - ∑ i ∈ range n, x ^ i := by
  have hperm : ∑ i ∈ range n, x ^ (c * i % n) = ∑ i ∈ range n, x ^ i :=
    h.sum_range_mul_mod (x ^ ·)
  -- Each `x ^ (c i)` differs from `x ^ (c i % n)` by a multiple of `x ^ n - 1`.
  rw [← hperm, ← sum_sub_distrib]
  refine dvd_sum fun i _ ↦ ?_
  have hi : (x ^ c) ^ i - x ^ (c * i % n) = ((x ^ n) ^ (c * i / n) - 1) * x ^ (c * i % n) := by
    rw [sub_mul, one_mul, ← pow_mul, ← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [hi]
  exact dvd_mul_of_dvd_left (sub_one_dvd_pow_sub_one _ _) _

/-- For `c` coprime to `n`, the `x`-integer `[n]_x` divides `[n]_{x ^ c}`, in any ring, since the
two agree modulo `x ^ n - 1 = [n]_x (x - 1)`. -/
theorem geom_sum_dvd_geom_sum_pow_of_coprime {R : Type*} [Ring R] (x : R) {n c : ℕ}
    (h : c.Coprime n) : ∑ i ∈ range n, x ^ i ∣ ∑ i ∈ range n, (x ^ c) ^ i :=
  (dvd_iff_dvd_of_dvd_sub ((Dvd.intro _ (geom_sum_mul x n)).trans
    (pow_sub_one_dvd_geom_sum_pow_sub_of_coprime x h))).2 dvd_rfl

/-- For `c` coprime to `n`, the `x`-integers satisfy `[n k]_{x ^ c} ≡ k [n]_x` modulo `x ^ n - 1`,
in any ring: the powers of `x ^ c` run `k` times through the powers of `x`. -/
theorem pow_sub_one_dvd_geom_sum_range_mul_pow_sub_of_coprime {R : Type*} [Ring R] (x : R)
    {n c : ℕ} (h : c.Coprime n) (k : ℕ) :
    x ^ n - 1 ∣ ∑ i ∈ range (n * k), (x ^ c) ^ i - k * ∑ i ∈ range n, x ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hshift : ∑ i ∈ range n, (x ^ c) ^ (n * k + i) - ∑ i ∈ range n, (x ^ c) ^ i =
        ((x ^ n) ^ (c * k) - 1) * ∑ i ∈ range n, (x ^ c) ^ i := by
      rw [sub_mul, one_mul, mul_sum]
      congr 1
      refine sum_congr rfl fun i _ ↦ ?_
      rw [pow_add, pow_mul, pow_right_comm x c n, pow_mul (x ^ n)]
    have h1 : x ^ n - 1 ∣
        ∑ i ∈ range n, (x ^ c) ^ (n * k + i) - ∑ i ∈ range n, (x ^ c) ^ i :=
      hshift ▸ dvd_mul_of_dvd_left (sub_one_dvd_pow_sub_one _ _) _
    convert dvd_add ih (dvd_add h1 (pow_sub_one_dvd_geom_sum_pow_sub_of_coprime x h)) using 1
    rw [Nat.mul_add_one, sum_range_add, Nat.cast_succ, add_one_mul, sub_add_sub_cancel,
      add_sub_add_comm]

/-! ### Derivatives of geometric sums -/

/-- The closed form of the derivative `∑_{i ≤ n} i x ^ (i - 1)` of a geometric sum, cleared of
its denominator: `(1 - x) ^ 2 ∑_{i ≤ n} i x ^ (i - 1) = 1 - (n + 1) x ^ n + n x ^ (n + 1)`. -/
theorem one_sub_sq_mul_sum_range_mul_pow_sub_one {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (1 - x) ^ 2 * ∑ i ∈ range (n + 1), (i : R) * x ^ (i - 1) =
      1 - (n + 1) * x ^ n + n * x ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, Nat.add_sub_cancel]
    push_cast
    ring

/-- The closed form of `∑_{i ≤ n} i ² x ^ (i - 1)`, cleared of its denominator:
`(1 - x) ^ 3 ∑_{i ≤ n} i ² x ^ (i - 1) =
1 + x - (n + 1) ² x ^ n + (2 n ² + 2 n - 1) x ^ (n + 1) - n ² x ^ (n + 2)`. -/
theorem one_sub_pow_three_mul_sum_range_sq_mul_pow_sub_one {R : Type*} [CommRing R] (x : R)
    (n : ℕ) :
    (1 - x) ^ 3 * ∑ i ∈ range (n + 1), (i : R) ^ 2 * x ^ (i - 1) =
      1 + x - (n + 1) ^ 2 * x ^ n + (2 * n ^ 2 + 2 * n - 1) * x ^ (n + 1) -
        n ^ 2 * x ^ (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, Nat.add_sub_cancel]
    push_cast
    ring

/-- For a unit `t` of any semiring, multiplying `t⁻¹ + t⁻² + ⋯ + t⁻ⁿ` by `t ^ n` gives the geometric
sum `1 + t + ⋯ + t ^ (n - 1)`. -/
theorem _root_.Units.pow_mul_sum_inv_pow_succ {R : Type*} [Semiring R] (t : Rˣ) (n : ℕ) :
    (t : R) ^ n * ∑ i ∈ range n, (↑t⁻¹ : R) ^ (i + 1) = ∑ i ∈ range n, (t : R) ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, pow_mul_pow_eq_one (n + 1) t.mul_inv, pow_succ', mul_assoc, ih,
      geom_sum_succ]

/-- The `n`-fold iterate of `z ↦ c • z ^ k` is `z ↦ c ^ (1 + k + ⋯ + k ^ (n - 1)) • z ^ (k ^ n)`. -/
theorem iterate_smul_pow {M N : Type*} [Monoid M] [Monoid N] [MulAction M N] [IsScalarTower M N N]
    [SMulCommClass M N N] (c : M) (k : ℕ) (z : N) (n : ℕ) :
    (fun z : N ↦ c • z ^ k)^[n] z = c ^ (∑ j ∈ range n, k ^ j) • z ^ k ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, smul_pow, geom_sum_succ, pow_succ', pow_mul',
      mul_smul]

/-- If `c` divides `∑ i < l, x ^ i` and `∑ i < m, x ^ i` is a unit, then
`c * (x ^ m - 1) ∣ x ^ l - 1`. -/
theorem mul_pow_sub_one_dvd_pow_sub_one {R : Type*} [CommRing R] {c x : R} {m l : ℕ}
    (hc : c ∣ ∑ i ∈ range l, x ^ i) (hu : IsUnit (∑ i ∈ range m, x ^ i)) :
    c * (x ^ m - 1) ∣ x ^ l - 1 := by
  simpa only [geom_sum_mul] using mul_dvd_mul hc (hu.mul_left_dvd.mpr (dvd_refl (x - 1)))

/-! ### Weighted geometric sums -/

/-- The derivative of the geometric sum, in closed form, in any commutative ring:
`(1 - x) ^ 2 * ∑_{i < n} (i + 1) xⁱ = 1 - (n + 1) xⁿ + n x^{n+1}`. -/
theorem one_sub_sq_mul_sum_succ_mul_pow {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (1 - x) ^ 2 * ∑ i ∈ range n, ((i : R) + 1) * x ^ i =
      1 - (n + 1) * x ^ n + n * x ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

/-- The sum `∑_{i < n} (i + 1)² xⁱ` in closed form, in any commutative ring:
`(1 - x) ^ 3` times it is `1 + x - (n + 1)² xⁿ + (2n² + 2n - 1) x^{n+1} - n² x^{n+2}`. -/
theorem one_sub_pow_three_mul_sum_succ_sq_mul_pow {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (1 - x) ^ 3 * ∑ i ∈ range n, ((i : R) + 1) ^ 2 * x ^ i =
      1 + x - (n + 1) ^ 2 * x ^ n + (2 * n ^ 2 + 2 * n - 1) * x ^ (n + 1) -
        n ^ 2 * x ^ (n + 2) := by
  induction n with
  | zero => rw [range_zero, sum_empty]; push_cast; ring
  | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

end TauCeti
