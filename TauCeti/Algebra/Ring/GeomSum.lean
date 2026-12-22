/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Two-variable geometric sums in a noncommutative semiring

Mathlib's `Commute.geom_sum₂_mul_add` and its relatives evaluate the two-variable geometric sum
`S = ∑_{i < m} x ^ i * y ^ (m - 1 - i)` when `x` and `y` commute. Without that hypothesis `S` still
satisfies a telescoping identity, `x * S + y ^ m = S * y + x ^ m`. In a ring it says that `S`
intertwines `x` and `y` up to the error `x ^ m - y ^ m`, so `S` is an exact intertwiner
`x * S = S * y` as soon as `x ^ m = y ^ m`.

The file also records the second- and third-order expansions of `(1 + x) ^ r` and the
second-order expansion of the geometric sum `∑_{i < r} (1 + x) ^ i` in a noncommutative ring, and
that in a commutative semiring a perturbation `a + e' b` of `a` raises to the same powers as `a`
after multiplying by an `e` with `e e' = 0`.

In a ring without zero divisors and for `x ≠ 1`, the `x`-integer `[n]_x = ∑_{i < n} x ^ i` vanishes
exactly when `x ^ n = 1`, because `[n]_x * (x - 1) = x ^ n - 1`. Hence a product of `x`-integers,
such as the split-semisimplicity product `∏_{d=1}^{n} [d]_x` of a Hecke algebra, is nonzero
exactly when `x ^ d ≠ 1` for each of its indices `d`. In any commutative ring, a product of
factors `1 - x ^ dᵢ` is `(1 - x) ^ #s` times the product of the `x`-integers `[dᵢ]_x`.

## Main results

* `TauCeti.mul_geom_sum₂_add_pow`: `x * S + y ^ m = S * y + x ^ m` in any semiring.
* `TauCeti.sum_range_pow_mul_sub_mul_pow`: `∑_{i < n} x ^ i (x - y) y ^ (n - 1 - i) = x ^ n - y ^ n`
  in any ring.
* `TauCeti.exists_one_add_pow_eq_and_geom_sum_eq`: `(1 + x) ^ r = 1 + r x + x² v` and
  `∑_{i < r} (1 + x) ^ i = r + C(r, 2) x + x² w` for some `v` and `w`.
* `TauCeti.exists_one_add_pow_eq_add_pow_four_mul`: the third-order expansion
  `(1 + x) ^ r = 1 + r x + C(r, 2) x² + C(r, 3) x³ + x⁴ v` for some `v`.
* `TauCeti.mul_add_mul_pow_of_mul_eq_zero`: if `e e' = 0`, then `e (a + e' b) ^ k = e a ^ k`.
* `TauCeti.geom_sum_eq_zero_iff_pow_eq_one`: for `x ≠ 1` without zero divisors,
  `∑_{i < n} x ^ i = 0 ↔ x ^ n = 1`.
* `TauCeti.pow_eq_one_of_geom_sum_eq_zero`: in any ring, `∑_{i < n} x ^ i = 0` implies
  `x ^ n = 1`; in particular a root of `T² + T + 1` is a cube root of unity.
* `TauCeti.sq_add_add_one_eq_zero_of_pow_three_eq_one`: conversely, without zero divisors a cube
  root of unity other than `1` is a root of `T² + T + 1`.
* `TauCeti.sq_add_add_one_eq_zero_iff_eq_or_eq_sq`: in a commutative ring without zero divisors,
  the roots of `T² + T + 1` are a root `ω` and its square `ω²`.
* `TauCeti.prod_geom_sum_ne_zero_iff`: a product of `x`-integers is nonzero exactly when no index
  `d` has `x ^ d = 1`.
* `TauCeti.prod_one_sub_pow`: `∏_{i ∈ s} (1 - x ^ dᵢ) = (1 - x) ^ #s ∏_{i ∈ s} [dᵢ]_x` in any
  commutative ring.
* `TauCeti.geom_sum_range_mul`: `[m n]_x = [m]_x [n]_{x ^ m}` in any semiring.
* `TauCeti.geom_sum_eq_one_add_mul_of_pow_eq_zero`: if `x ^ n = 0`, then `S = 1 + x S` for
  `S = ∑_{i < n} x ^ i`, in any semiring.
* `TauCeti.sq_geom_sum_dvd_geom_sum_range_mul_sub`: `[m]_x ^ 2` divides `[m n]_x - n [m]_x` in
  any commutative ring.
* `TauCeti.geom_sum_dvd_geom_sum_pow_of_coprime`: `[n]_x` divides `[n]_{x ^ c}` for `c` coprime
  to `n`, in any commutative ring.
* `TauCeti.mul_pow_sub_one_dvd_pow_sub_one`: if `c ∣ ∑ i < l, x ^ i` and `∑ i < m, x ^ i` is a
  unit in a commutative ring, then `c * (x ^ m - 1) ∣ x ^ l - 1`.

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

namespace TauCeti

open Finset

/-- Telescoping a two-variable geometric sum in a noncommutative semiring:
`x * S + y ^ m = S * y + x ^ m` for `S = ∑_{i < m} x ^ i * y ^ (m - 1 - i)`. -/
theorem mul_geom_sum₂_add_pow {S : Type*} [Semiring S] (x y : S) (m : ℕ) :
    x * (∑ i ∈ range m, x ^ i * y ^ (m - 1 - i)) + y ^ m =
      (∑ i ∈ range m, x ^ i * y ^ (m - 1 - i)) * y + x ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsum : ∑ i ∈ range (m + 1), x ^ i * y ^ (m + 1 - 1 - i) =
        (∑ i ∈ range m, x ^ i * y ^ (m - 1 - i)) * y + x ^ m := by
      rw [sum_range_succ, sum_mul]
      congr 1
      · refine sum_congr rfl fun i hi ↦ ?_
        have hsub : m + 1 - 1 - i = m - 1 - i + 1 := by
          have := mem_range.mp hi
          omega
        rw [mul_assoc, ← pow_succ, hsub]
      · simp
    rw [hsum]
    calc x * ((∑ i ∈ range m, x ^ i * y ^ (m - 1 - i)) * y + x ^ m) + y ^ (m + 1)
        = (x * (∑ i ∈ range m, x ^ i * y ^ (m - 1 - i)) + y ^ m) * y + x ^ (m + 1) := by
          rw [pow_succ y, pow_succ' x]
          simp only [mul_add, add_mul, mul_assoc, add_comm, add_left_comm]
      _ = ((∑ i ∈ range m, x ^ i * y ^ (m - 1 - i)) * y + x ^ m) * y + x ^ (m + 1) := by rw [ih]

/-- The difference of two powers in a noncommutative ring telescopes:
`∑_{i < n} x ^ i * (x - y) * y ^ (n - 1 - i) = x ^ n - y ^ n`. When `x` and `y` commute this is
Mathlib's `Commute.geom_sum₂_mul`. -/
theorem sum_range_pow_mul_sub_mul_pow {R : Type*} [Ring R] (x y : R) (n : ℕ) :
    ∑ i ∈ range n, x ^ i * (x - y) * y ^ (n - 1 - i) = x ^ n - y ^ n := by
  have hterm : ∀ i ∈ range n, x ^ i * (x - y) * y ^ (n - 1 - i) =
      x ^ (i + 1) * y ^ (n - (i + 1)) - x ^ i * y ^ (n - i) := fun i hi ↦ by
    have hi : n - i = n - (i + 1) + 1 := by
      have := mem_range.mp hi
      omega
    rw [hi, pow_succ' y, pow_succ x, show n - 1 - i = n - (i + 1) by omega]
    simp only [mul_sub, sub_mul, mul_assoc]
  rw [sum_congr rfl hterm, sum_range_sub (fun i ↦ x ^ i * y ^ (n - i))]
  simp

/-- `(1 + x) ^ r = 1 + r x + x² v` and `∑_{i < r} (1 + x) ^ i = r + C(r, 2) x + x² w` for some
`v` and `w`, in any ring. -/
theorem exists_one_add_pow_eq_and_geom_sum_eq {A : Type*} [Ring A] (x : A) (r : ℕ) :
    ∃ v w : A, (1 + x) ^ r = 1 + r * x + x ^ 2 * v ∧
      ∑ i ∈ range r, (1 + x) ^ i = r + (r.choose 2 : ℕ) * x + x ^ 2 * w := by
  induction r with
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | succ r ih =>
    obtain ⟨v, w, hv, hw⟩ := ih
    refine ⟨r + v + v * x, w + v, ?_, ?_⟩
    · rw [pow_succ, hv]
      have h : (r : A) * x * x = x ^ 2 * r := by rw [mul_assoc, ← sq, Nat.cast_comm]
      push_cast
      simp only [mul_add, add_mul, mul_one, one_mul, h, ← mul_assoc]
      rw [sq]
      abel
    · rw [sum_range_succ, hw, hv, Nat.choose_succ_succ', Nat.choose_one_right]
      push_cast
      simp only [mul_add, add_mul]
      abel

/-- The binomial expansion of `(1 + x) ^ r` to third order in a noncommutative semiring:
`(1 + x) ^ r = 1 + r x + C(r, 2) x² + C(r, 3) x³ + x⁴ v` for some `v`. -/
theorem exists_one_add_pow_eq_add_pow_four_mul {A : Type*} [Semiring A] (x : A) (r : ℕ) :
    ∃ v : A, (1 + x) ^ r =
      1 + r * x + (r.choose 2 : ℕ) * x ^ 2 + (r.choose 3 : ℕ) * x ^ 3 + x ^ 4 * v := by
  induction r with
  | zero => exact ⟨0, by simp⟩
  | succ r ih =>
    obtain ⟨v, hv⟩ := ih
    refine ⟨(r.choose 3 : ℕ) + v + v * x, ?_⟩
    rw [pow_succ, hv, Nat.choose_succ_succ', Nat.choose_succ_succ', Nat.choose_one_right]
    have hc : ∀ (c : ℕ) (k : ℕ), (c : A) * x ^ k * x = (c : A) * x ^ (k + 1) := fun c k ↦ by
      rw [mul_assoc, ← pow_succ]
    have h3 : ((r.choose 3 : ℕ) : A) * x ^ 4 = x ^ 4 * (r.choose 3 : ℕ) := Nat.cast_comm _ _
    push_cast
    simp only [mul_add, add_mul, mul_one, one_mul, hc, ← mul_assoc, h3, Nat.reduceAdd]
    rw [show (r : A) * x * x = r * x ^ 2 by rw [mul_assoc, ← sq]]
    abel

/-- If `e e' = 0`, then `e (a + e' b) ^ k = e a ^ k`, as every term of the expansion of
`(a + e' b) ^ k` other than `a ^ k` is a multiple of `e'`. For instance, `ε (a + ε b) ^ k = ε a ^ k`
over the dual numbers. -/
theorem mul_add_mul_pow_of_mul_eq_zero {A : Type*} [CommSemiring A] {e e' : A} (h : e * e' = 0)
    (a b : A) (k : ℕ) : e * (a + e' * b) ^ k = e * a ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc e * (a + e' * b) ^ (k + 1) = e * (a + e' * b) ^ k * (a + e' * b) := by
          rw [pow_succ, mul_assoc]
      _ = e * a ^ (k + 1) + e * e' * (a ^ k * b) := by rw [ih]; ring
      _ = e * a ^ (k + 1) := by rw [h, zero_mul, add_zero]

/-- In a ring without zero divisors and for `x ≠ 1`, the `x`-integer `∑_{i < n} x ^ i` vanishes
exactly when `x ^ n = 1`. -/
theorem geom_sum_eq_zero_iff_pow_eq_one {R : Type*} [Ring R] [NoZeroDivisors R] {x : R}
    (hx : x ≠ 1) (n : ℕ) : ∑ i ∈ range n, x ^ i = 0 ↔ x ^ n = 1 := by
  rw [← sub_eq_zero (a := x ^ n), ← geom_sum_mul, mul_eq_zero, or_iff_left (sub_ne_zero.mpr hx)]

/-- In any ring, if the `x`-integer `∑_{i < n} x ^ i` vanishes then `x ^ n = 1`, because
`(∑_{i < n} x ^ i) (x - 1) = x ^ n - 1`. -/
theorem pow_eq_one_of_geom_sum_eq_zero {R : Type*} [Ring R] {x : R} {n : ℕ}
    (h : ∑ i ∈ range n, x ^ i = 0) : x ^ n = 1 := by
  rw [← sub_eq_zero, ← geom_sum_mul, h, zero_mul]

/-- In any ring, a root `x` of `T² + T + 1` is a cube root of unity. -/
theorem pow_three_eq_one_of_sq_add_add_one_eq_zero {R : Type*} [Ring R] {x : R}
    (h : x ^ 2 + x + 1 = 0) : x ^ 3 = 1 :=
  pow_eq_one_of_geom_sum_eq_zero <| by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, ← h]
    abel

/-- In a ring without zero divisors, a cube root of unity `x ≠ 1` is a root of `T² + T + 1`. -/
theorem sq_add_add_one_eq_zero_of_pow_three_eq_one {R : Type*} [Ring R] [NoZeroDivisors R] {x : R}
    (h : x ^ 3 = 1) (hx : x ≠ 1) : x ^ 2 + x + 1 = 0 := by
  rw [← (geom_sum_eq_zero_iff_pow_eq_one hx 3).mpr h, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one]
  abel

/-- In a commutative ring without zero divisors, the roots of `T² + T + 1` are a root `ω` and its
square, since `T² + T + 1 = (T - ω)(T - ω²)`. -/
theorem sq_add_add_one_eq_zero_iff_eq_or_eq_sq {R : Type*} [CommRing R] [NoZeroDivisors R]
    {ω : R} (hω : ω ^ 2 + ω + 1 = 0) {x : R} : x ^ 2 + x + 1 = 0 ↔ x = ω ∨ x = ω ^ 2 := by
  have h : x ^ 2 + x + 1 = (x - ω) * (x - ω ^ 2) + (x + 1 - ω) * (ω ^ 2 + ω + 1) := by ring
  rw [h, hω, mul_zero, add_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- In a commutative ring without zero divisors and for `x ≠ 1`, a product of `x`-integers
`∏_{d ∈ s} ∑_{i < d} x ^ i` is nonzero exactly when `x ^ d ≠ 1` for every `d ∈ s`. -/
theorem prod_geom_sum_ne_zero_iff {R : Type*} [CommRing R] [NoZeroDivisors R] {x : R}
    (hx : x ≠ 1) (s : Finset ℕ) :
    ∏ d ∈ s, ∑ i ∈ range d, x ^ i ≠ 0 ↔ ∀ d ∈ s, x ^ d ≠ 1 := by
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

/-- The `x`-integer `[m]_x` divides `[n]_{x ^ m} - n`, in any commutative ring. -/
theorem geom_sum_dvd_geom_sum_pow_sub {R : Type*} [CommRing R] (x : R) (m n : ℕ) :
    ∑ i ∈ range m, x ^ i ∣ ∑ j ∈ range n, (x ^ m) ^ j - n := by
  -- `x ^ m ≡ 1` modulo `[m]_x` because `[m]_x * (x - 1) = x ^ m - 1`.
  have h : ∑ j ∈ range n, (x ^ m) ^ j - n = ∑ j ∈ range n, ((x ^ m) ^ j - 1) := by simp
  rw [h]
  exact dvd_sum fun j _ => (Dvd.intro _ (geom_sum_mul x m)).trans (sub_one_dvd_pow_sub_one _ j)

/-- The `x`-integers satisfy `[m n]_x ≡ n [m]_x` modulo `[m]_x ^ 2`, in any commutative ring. -/
theorem sq_geom_sum_dvd_geom_sum_range_mul_sub {R : Type*} [CommRing R] (x : R) (m n : ℕ) :
    (∑ i ∈ range m, x ^ i) ^ 2 ∣ ∑ i ∈ range (m * n), x ^ i - n * ∑ i ∈ range m, x ^ i := by
  rw [geom_sum_range_mul, sq, mul_comm (n : R), ← mul_sub]
  exact mul_dvd_mul_left _ (geom_sum_dvd_geom_sum_pow_sub x m n)

/-- For `c` coprime to `n`, the `x`-integer `[n]_x` divides `[n]_{x ^ c}`, in any commutative ring:
`x ^ n ≡ 1` modulo `[n]_x`, and multiplication by `c` permutes the residues modulo `n`. -/
theorem geom_sum_dvd_geom_sum_pow_of_coprime {R : Type*} [CommRing R] (x : R) {n c : ℕ}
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
    have hi : (x ^ c) ^ i - x ^ (c * i % n) = x ^ (c * i % n) * ((x ^ n) ^ (c * i / n) - 1) := by
      rw [mul_sub, mul_one, ← pow_mul, ← pow_mul, ← pow_add, Nat.mod_add_div]
    rw [hi]
    exact ((Dvd.intro _ (geom_sum_mul x n)).trans (sub_one_dvd_pow_sub_one _ _)).mul_left _
  simpa [hperm] using dvd_add hdiff (dvd_refl (∑ i ∈ range n, x ^ i))

/-- For a unit `t` of any semiring, multiplying `t⁻¹ + t⁻² + ⋯ + t⁻ⁿ` by `t ^ n` gives the geometric
sum `1 + t + ⋯ + t ^ (n - 1)`. -/
theorem _root_.Units.pow_mul_sum_inv_pow_succ {R : Type*} [Semiring R] (t : Rˣ) (n : ℕ) :
    (t : R) ^ n * ∑ i ∈ range n, (↑t⁻¹ : R) ^ (i + 1) = ∑ i ∈ range n, (t : R) ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht : (t : R) ^ (n + 1) * (↑t⁻¹ : R) ^ (n + 1) = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow,
        mul_inv_cancel, Units.val_one]
    rw [sum_range_succ, mul_add, ht, pow_succ', mul_assoc, ih, geom_sum_succ]

/-- If `c` divides `∑ i < l, x ^ i` and `∑ i < m, x ^ i` is a unit, then
`c * (x ^ m - 1) ∣ x ^ l - 1`. -/
theorem mul_pow_sub_one_dvd_pow_sub_one {R : Type*} [CommRing R] {c x : R} {m l : ℕ}
    (hc : c ∣ ∑ i ∈ range l, x ^ i) (hu : IsUnit (∑ i ∈ range m, x ^ i)) :
    c * (x ^ m - 1) ∣ x ^ l - 1 := by
  simpa only [geom_sum_mul] using mul_dvd_mul hc (hu.mul_left_dvd.mpr (dvd_refl (x - 1)))

end TauCeti
