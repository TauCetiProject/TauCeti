/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Lemmas

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Numerator and denominator of a rational multiplier between integers

If `a' = r * a` with `a, a' ∈ ℤ` and `r ∈ ℚ`, then the denominator of `r` divides `a` and the
numerator of `r` divides `a'`. This is Mathlib's `Rat.den_dvd` and `Rat.num_dvd` for the fraction
`a' /. a`, restated for a rational `r` given by the relation it satisfies rather than as an
explicit quotient, so that it applies with no case split on `a = 0` at the point of use. It is
what turns a rational scaling between two integral objects into integer divisibilities, as for
the scaling `(A, B) ↦ (r⁴A, r⁶B)` between two integral short Weierstrass equations.

Also proves the nonnegative specialization `Rat.den_dvd_iff_exists_mul_natCast_eq` and simultaneous
denominator clearing across a `Finset` of nonnegative rationals
(`Finset.exists_nat_mul_eq_natCast`), and a criterion for denominators to divide multiplicities in
a finite tuple (`TauCeti.forall_exists_int_card_mul_eq_iff_forall_den_dvd`).

## Main results

* `Rat.den_dvd_of_intCast_eq_mul_intCast`: `a' = r * a` implies `r.den ∣ a`.
* `Rat.num_dvd_of_intCast_eq_mul_intCast`: `a' = r * a` implies `r.num ∣ a'`.
* `Rat.den_dvd_iff_exists_eq_intCast_div`: for `n ≠ 0`, `r.den ∣ n` exactly when `r = k / n` for
  an integer `k`.
* `Rat.intCast_num_mul_div_den_div`: if `r.den ∣ n ≠ 0`, then `r = (r.num * (n / r.den)) / n`.
* `Rat.natCast_div_den_mul_num`: for `n ≠ 0`, `m = (n / (m / n).den) * (m / n).num`.
* `Rat.natCast_div_den_mul_den`: `(n / (m / n).den) * (m / n).den = n`.
* `Rat.add_eq_div_lcm`: `a + b` as a fraction over `lcm(a.den, b.den)`.
* `Rat.den_mul_den_div_den_add`: `a.den * b.den / (a + b).den` is `gcd(a.den, b.den)` times
  `lcm(a.den, b.den) / (a + b).den`.
* `Rat.den_dvd_iff_exists_mul_intCast_eq`: `r.den ∣ a` exactly when `r * a` is an integer.
* `Rat.exists_mul_factorial_eq_intCast`: `q * n !` is an integer when `q.den ≤ n`.
* `Rat.den_dvd_iff_exists_mul_natCast_eq`: for `0 ≤ r`, `r.den ∣ n` exactly when `r * n` is a
  natural number.
* `Finset.exists_nat_mul_eq_natCast`: nonnegative rational families on a `Finset` clear
  denominators simultaneously.
* `TauCeti.forall_exists_int_card_mul_eq_iff_forall_den_dvd`: in a finite tuple of rationals, the
  product of every entry with its multiplicity is an integer exactly when every denominator divides
  the multiplicity.
-/

public section

namespace Rat

variable {a a' : ℤ}

/-- A rational `r` with `a' = r * a` for integers `a ≠ 0` and `a'` is the fraction `a' /. a`. -/
private theorem eq_divInt_of_intCast_eq_mul_intCast {r : ℚ} (h : (a' : ℚ) = r * a) (ha : a ≠ 0) :
    r = divInt a' a := by
  rw [divInt_eq_div, eq_div_iff (Int.cast_ne_zero.mpr ha)]
  exact h.symm

/-- **The denominator of a rational multiplier between integers divides the multiplicand**: if
`a' = r * a` with `a, a'` integers, then `r.den ∣ a`. -/
theorem den_dvd_of_intCast_eq_mul_intCast (r : ℚ) (h : (a' : ℚ) = r * a) : (r.den : ℤ) ∣ a := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact dvd_zero _
  · rw [eq_divInt_of_intCast_eq_mul_intCast h ha]
    exact den_dvd a' a

/-- **The numerator of a rational multiplier between integers divides the result**: if
`a' = r * a` with `a, a'` integers, then `r.num ∣ a'`. -/
theorem num_dvd_of_intCast_eq_mul_intCast (r : ℚ) (h : (a' : ℚ) = r * a) : r.num ∣ a' := by
  rcases eq_or_ne a 0 with rfl | ha
  · have : a' = 0 := by simpa using h
    simp [this]
  · rw [eq_divInt_of_intCast_eq_mul_intCast h ha]
    exact num_dvd a' ha

/-- For `n ≠ 0`, the denominator of `r` divides `n` exactly when `r` is an integer multiple of
`1 / n`. -/
theorem den_dvd_iff_exists_eq_intCast_div {r : ℚ} {n : ℕ} (hn : n ≠ 0) :
    r.den ∣ n ↔ ∃ k : ℤ, r = k / n := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨r.num * c, ?_⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  · have hc0 : (c : ℚ) ≠ 0 := by
      rintro h
      exact hn (by simpa [hc] using h)
    rw [hc, Int.cast_mul, Nat.cast_mul, Int.cast_natCast, mul_div_mul_right _ _ hc0,
      num_div_den]
  · have h : ((k : ℤ) : ℚ) = r * (n : ℤ) := by
      rw [hk, Int.cast_natCast, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]
    exact Int.natCast_dvd_natCast.mp (den_dvd_of_intCast_eq_mul_intCast r h)

/-- If `r.den ∣ n` with `n ≠ 0`, then `r = (r.num * (n / r.den)) / n`: the fraction `r` written
over the denominator `n`. -/
theorem intCast_num_mul_div_den_div {r : ℚ} {n : ℕ} (h : r.den ∣ n) (hn : n ≠ 0) :
    ((r.num * (n / r.den : ℕ) : ℤ) : ℚ) / n = r := by
  obtain ⟨c, rfl⟩ := h
  have hc : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul hn)
  rw [Nat.mul_div_cancel_left c r.den_pos]
  push_cast
  rw [mul_div_mul_right _ _ hc, num_div_den]

/-- For `n ≠ 0`, the integer `m` is `n / (m / n).den` times the numerator of `m / n`. -/
theorem natCast_div_den_mul_num (m : ℤ) {n : ℕ} (hn : n ≠ 0) :
    ((n / ((m : ℚ) / n).den : ℕ) : ℤ) * ((m : ℚ) / n).num = m := by
  obtain ⟨c, hm, hn'⟩ := exists_eq_mul_div_num_and_eq_mul_div_den m (d := n) (by exact_mod_cast hn)
  rw [Int.cast_natCast] at hm hn'
  rw [Int.natCast_div, hn', Int.mul_ediv_cancel _ (by exact_mod_cast den_ne_zero _), ← hm]

/-- The denominator of `m / n` divides `n`: `n` is `n / (m / n).den` times it. -/
theorem natCast_div_den_mul_den (m : ℤ) (n : ℕ) :
    n / ((m : ℚ) / n).den * ((m : ℚ) / n).den = n :=
  Nat.div_mul_cancel <| by
    obtain rfl | hn := eq_or_ne n 0
    · exact dvd_zero _
    · exact (den_dvd_iff_exists_eq_intCast_div hn).2 ⟨m, rfl⟩

/-- **A rational multiple of an integer is an integer exactly when the denominator divides it**:
`r.den ∣ a` if and only if `r * a` is an integer. -/
theorem den_dvd_iff_exists_mul_intCast_eq (r : ℚ) (a : ℤ) :
    (r.den : ℤ) ∣ a ↔ ∃ z : ℤ, r * a = z := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨r.num * c, ?_⟩, fun ⟨z, hz⟩ ↦ den_dvd_of_intCast_eq_mul_intCast r hz.symm⟩
  rw [hc, Int.cast_mul, Int.cast_natCast, ← mul_assoc, mul_den_eq_num, Int.cast_mul]

/-- A rational `q` becomes an integer after multiplication by `n !` as soon as `q.den ≤ n`: the
factorial case of `Rat.den_dvd_iff_exists_mul_intCast_eq`. -/
theorem exists_mul_factorial_eq_intCast (q : ℚ) {n : ℕ} (hn : q.den ≤ n) :
    ∃ a : ℤ, q * n.factorial = a := by
  simpa only [Int.cast_natCast] using (den_dvd_iff_exists_mul_intCast_eq q (n.factorial : ℕ)).1
    (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial q.den_pos hn))

/-- **A nonnegative rational multiple of a natural number is a natural number exactly when the
denominator divides it**: for `0 ≤ r`, `r.den ∣ n` if and only if `r * n` is a natural number. -/
theorem den_dvd_iff_exists_mul_natCast_eq {r : ℚ} (hr : 0 ≤ r) (n : ℕ) :
    r.den ∣ n ↔ ∃ k : ℕ, r * n = k := by
  rw [← Int.natCast_dvd_natCast, den_dvd_iff_exists_mul_intCast_eq r (n : ℤ)]
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨z.toNat, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, by exact_mod_cast hk⟩⟩
  have hz0 : 0 ≤ z := by
    have hq : (0 : ℚ) ≤ (z : ℚ) := by
      rw [← hz]
      exact mul_nonneg hr (by exact_mod_cast Nat.zero_le n)
    exact_mod_cast hq
  rw [← Int.cast_natCast (R := ℚ) z.toNat, Int.toNat_of_nonneg hz0]
  exact_mod_cast hz

/-- For `p > 0`, the rational number `-(pᵗ - 1) / ((p - 1) pᵗ)` has a denominator divisible by
`pᵗ`, since `pᵗ - 1` is prime to `pᵗ`. For `p = 1` the number is `0`. -/
theorem pow_dvd_den_neg_pow_sub_one_div {p : ℕ} (hp : 0 < p) (t : ℕ) :
    p ^ t ∣ (-(((p : ℚ) ^ t - 1) / ((p - 1) * p ^ t))).den := by
  rcases (by omega : p = 1 ∨ 1 < p) with rfl | hp1
  · simp
  generalize hq : -(((p : ℚ) ^ t - 1) / ((p - 1) * p ^ t)) = q
  have hD : ((p : ℚ) - 1) * p ^ t ≠ 0 := by
    have : (1 : ℚ) < p := by exact_mod_cast hp1
    positivity
  have hqD : q * (((p : ℚ) - 1) * p ^ t) = -((p : ℚ) ^ t - 1) := by
    rw [← hq, neg_mul, div_mul_cancel₀ _ hD]
  have h : ((p : ℚ) ^ t - 1) * q.den = -q.num * (((p : ℚ) - 1) * p ^ t) := by
    linear_combination (-(((p : ℚ) - 1) * p ^ t)) * Rat.mul_den_eq_num q + (q.den : ℚ) * hqD
  have hZ : ((p : ℤ) ^ t - 1) * q.den = -q.num * (((p : ℤ) - 1) * p ^ t) := by
    exact_mod_cast h
  have hdvd : (p : ℤ) ^ t ∣ ((p : ℤ) ^ t - 1) * q.den := ⟨-q.num * ((p : ℤ) - 1), by rw [hZ]; ring⟩
  have hcop : IsCoprime ((p : ℤ) ^ t) ((p : ℤ) ^ t - 1) := ⟨1, -1, by ring⟩
  exact_mod_cast hcop.dvd_of_dvd_mul_left hdvd

/-- The sum of two rationals as a fraction over the least common multiple of their denominators,
with numerator `a.num * (lcm / a.den) + b.num * (lcm / b.den)`. -/
theorem add_eq_div_lcm (a b : ℚ) :
    a + b = ((a.num * (a.den.lcm b.den / a.den : ℕ) +
      b.num * (a.den.lcm b.den / b.den : ℕ) : ℤ) : ℚ) / (a.den.lcm b.den : ℕ) := by
  have hlcm : a.den.lcm b.den ≠ 0 := Nat.lcm_ne_zero a.den_ne_zero b.den_ne_zero
  rw [Int.cast_add, add_div, Rat.intCast_num_mul_div_den_div (Nat.dvd_lcm_left _ _) hlcm,
    Rat.intCast_num_mul_div_den_div (Nat.dvd_lcm_right _ _) hlcm]

/-- The quotient of `a.den * b.den` by the denominator of `a + b` is the greatest common divisor of
`a.den` and `b.den` times the quotient of their least common multiple by that denominator. -/
theorem den_mul_den_div_den_add (a b : ℚ) :
    a.den * b.den / (a + b).den = a.den.gcd b.den * (a.den.lcm b.den / (a + b).den) := by
  rw [← Nat.gcd_mul_lcm a.den b.den, Nat.mul_div_assoc _ (Rat.add_den_dvd_lcm a b)]

end Rat

namespace Finset

/-- Any finite subset of a nonnegative rational family `x : ι → ℚ` clears denominators
simultaneously to natural numbers. -/
theorem exists_nat_mul_eq_natCast {ι : Type*} (s : Finset ι) {x : ι → ℚ}
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∃ (D : ℕ) (k : ι → ℕ), 0 < D ∧ ∀ i ∈ s, (D : ℚ) * x i = (k i : ℚ) := by
  classical
  let D : ℕ := ∏ i ∈ s, (x i).den
  have hD : 0 < D := Finset.prod_pos fun i _ ↦ (x i).pos
  have hex : ∀ i : s, ∃ m : ℕ, x i.val * D = m := fun i ↦
    (Rat.den_dvd_iff_exists_mul_natCast_eq (hx i.val i.property) D).mp
      (Finset.dvd_prod_of_mem _ i.property)
  choose k hk using hex
  refine ⟨D, fun i ↦ if hi : i ∈ s then k ⟨i, hi⟩ else 0, hD, fun i hi ↦ ?_⟩
  simp only [hi, ↓reduceDIte]
  rw [mul_comm, hk ⟨i, hi⟩]

end Finset

namespace TauCeti

open Finset

/-- In a finite tuple `s` of rationals, every entry `λ`, occurring with multiplicity `m`, satisfies
`m λ ∈ ℤ` exactly when the denominator of every rational number divides its multiplicity in `s`. -/
theorem forall_exists_int_card_mul_eq_iff_forall_den_dvd {ι : Type*} [Fintype ι] {s : ι → ℚ} :
    (∀ i, ∃ z : ℤ, (#{j | s j = s i} : ℚ) * s i = z) ↔ ∀ q : ℚ, q.den ∣ #{i | s i = q} := by
  have key (q : ℚ) : q.den ∣ #{i | s i = q} ↔ ∃ z : ℤ, (#{i | s i = q} : ℚ) * q = z := by
    rw [← Int.natCast_dvd_natCast, Rat.den_dvd_iff_exists_mul_intCast_eq]
    simp [mul_comm]
  refine ⟨fun h q ↦ ?_, fun h i ↦ (key _).1 (h _)⟩
  by_cases hq : ∃ i, s i = q
  · obtain ⟨i, rfl⟩ := hq
    exact (key _).2 (h i)
  · simp [filter_false_of_mem fun i _ hi ↦ hq ⟨i, hi⟩]

end TauCeti

end
