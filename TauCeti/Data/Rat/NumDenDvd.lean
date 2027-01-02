/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Lemmas

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.LinearCombination

/-!
# Numerator and denominator of a rational multiplier between integers

If `a' = r * a` with `a, a' ∈ ℤ` and `r ∈ ℚ`, then the denominator of `r` divides `a` and the
numerator of `r` divides `a'`. This is Mathlib's `Rat.den_dvd` and `Rat.num_dvd` for the fraction
`a' /. a`, restated for a rational `r` given by the relation it satisfies rather than as an
explicit quotient, so that it applies with no case split on `a = 0` at the point of use. It is
what turns a rational scaling between two integral objects into integer divisibilities, as for
the scaling `(A, B) ↦ (r⁴A, r⁶B)` between two integral short Weierstrass equations.

Also proves the nonnegative specialization `Rat.den_dvd_iff_exists_mul_natCast_eq`, a coprime
lower bound on the denominator of an integer quotient (`Rat.dvd_den_div_of_coprime`), simultaneous
denominator clearing across a `Finset` of nonnegative rationals
(`Finset.exists_nat_mul_eq_natCast`), and a criterion for denominators to divide multiplicities on
a `Finset` (`Finset.forall_exists_int_card_mul_eq_iff_forall_den_dvd`).

## Main results

* `Rat.den_dvd_of_intCast_eq_mul_intCast`: `a' = r * a` implies `r.den ∣ a`.
* `Rat.num_dvd_of_intCast_eq_mul_intCast`: `a' = r * a` implies `r.num ∣ a'`.
* `Rat.den_dvd_iff_exists_mul_intCast_eq`: `r.den ∣ a` exactly when `r * a` is an integer.
* `Rat.den_dvd_iff_exists_eq_intCast_div`: for `n ≠ 0`, `r.den ∣ n` exactly when `r = k / n` for
  an integer `k`.
* `Rat.exists_mul_factorial_eq_intCast`: `q * n !` is an integer when `q.den ≤ n`.
* `Rat.den_dvd_iff_exists_mul_natCast_eq`: for `0 ≤ r`, `r.den ∣ n` exactly when `r * n` is a
  natural number.
* `Rat.intCast_num_mul_div_den_div`: if `r.den ∣ n ≠ 0`, then `r = (r.num * (n / r.den)) / n`.
* `Rat.natCast_div_den_mul_num`: for `n ≠ 0`, `m = (n / (m / n).den) * (m / n).num`.
* `Rat.natCast_div_den_mul_den`: `(n / (m / n).den) * (m / n).den = n`.
* `Rat.dvd_den_div_of_coprime`: if `d ∣ b ≠ 0` and `a` is coprime to `d`, then
  `d ∣ ((a : ℚ) / b).den`.
* `Rat.den_natCast_mul_dvd_choose`: if `q.den ∣ n`, then `(k * q).den ∣ n.choose k`.
* `Rat.add_eq_div_lcm`: `a + b` as a fraction over `lcm(a.den, b.den)`.
* `Rat.den_mul_den_div_den_add`: `a.den * b.den / (a + b).den` is `gcd(a.den, b.den)` times
  `lcm(a.den, b.den) / (a + b).den`.
* `Finset.exists_nat_mul_eq_natCast`: nonnegative rational families on a `Finset` clear
  denominators simultaneously.
* `Finset.forall_exists_int_card_mul_eq_iff_forall_den_dvd`: on a `Finset`, the product of every
  value with its multiplicity is an integer exactly when every denominator divides the
  multiplicity.
-/

public section

namespace Rat

/-! ### Multiplicative relations between integers -/

/-- **The denominator of a rational multiplier between integers divides the multiplicand**: if
`a' = r * a` with `a, a'` integers, then `r.den ∣ a`. -/
theorem den_dvd_of_intCast_eq_mul_intCast {a a' : ℤ} (r : ℚ) (h : (a' : ℚ) = r * a) :
    (r.den : ℤ) ∣ a := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact dvd_zero _
  · have hr : r = divInt a' a := by
      rw [divInt_eq_div, eq_div_iff (Int.cast_ne_zero.mpr ha), h]
    exact hr ▸ den_dvd a' a

/-- **The numerator of a rational multiplier between integers divides the result**: if
`a' = r * a` with `a, a'` integers, then `r.num ∣ a'`. -/
theorem num_dvd_of_intCast_eq_mul_intCast {a a' : ℤ} (r : ℚ) (h : (a' : ℚ) = r * a) :
    r.num ∣ a' := by
  rcases eq_or_ne a 0 with rfl | ha
  · have : a' = 0 := by simpa using h
    simp [this]
  · have hr : r = divInt a' a := by
      rw [divInt_eq_div, eq_div_iff (Int.cast_ne_zero.mpr ha), h]
    exact hr ▸ num_dvd a' ha

/-- **A rational multiple of an integer is an integer exactly when the denominator divides it**:
`r.den ∣ a` if and only if `r * a` is an integer. -/
theorem den_dvd_iff_exists_mul_intCast_eq (r : ℚ) (a : ℤ) :
    (r.den : ℤ) ∣ a ↔ ∃ z : ℤ, r * a = z := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨r.num * c, ?_⟩, fun ⟨z, hz⟩ ↦ den_dvd_of_intCast_eq_mul_intCast r hz.symm⟩
  rw [hc, Int.cast_mul, Int.cast_natCast, ← mul_assoc, mul_den_eq_num, Int.cast_mul]

/-- For `n ≠ 0`, the denominator of `r` divides `n` exactly when `r` is an integer multiple of
`1 / n`. -/
theorem den_dvd_iff_exists_eq_intCast_div {r : ℚ} {n : ℕ} (hn : n ≠ 0) :
    r.den ∣ n ↔ ∃ k : ℤ, r = k / n := by
  rw [← Int.natCast_dvd_natCast, den_dvd_iff_exists_mul_intCast_eq]
  simp [eq_div_iff (Nat.cast_ne_zero (R := ℚ).mpr hn)]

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
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨r.num.toNat * c, ?_⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  · have hnum : (r.num.toNat : ℚ) = r.num := by
      exact_mod_cast Int.toNat_of_nonneg (num_nonneg.mpr hr)
    rw [hc, Nat.cast_mul, ← mul_assoc, mul_den_eq_num, Nat.cast_mul, hnum]
  · exact Int.natCast_dvd_natCast.mp <|
      (den_dvd_iff_exists_mul_intCast_eq r n).mpr ⟨k, by exact_mod_cast hk⟩

/-! ### Representation over a common denominator -/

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
  Nat.div_mul_cancel <| Int.natCast_dvd_natCast.mp <| by
    simpa only [divInt_eq_div, Int.cast_natCast] using den_dvd m n

/-- If `d` divides `b ≠ 0` and is coprime to `a`, then `d` divides the denominator of `a / b`. -/
theorem dvd_den_div_of_coprime {a b : ℤ} {d : ℕ} (hb : b ≠ 0) (hd : (d : ℤ) ∣ b)
    (hcop : a.natAbs.Coprime d) : d ∣ ((a : ℚ) / b).den := by
  obtain ⟨c, ha, hb'⟩ := exists_eq_mul_div_num_and_eq_mul_div_den a hb
  have hd' : d ∣ c.natAbs * ((a : ℚ) / b).den := by
    rw [← Int.natAbs_natCast ((a : ℚ) / b).den, ← Int.natAbs_mul, ← hb']
    exact Int.natCast_dvd.mp hd
  have hcop' : d.Coprime c.natAbs := by
    rw [ha, Int.natAbs_mul] at hcop
    exact hcop.symm.coprime_mul_right_right
  exact hcop'.dvd_of_dvd_mul_left hd'

/-! ### Sums and denominators -/

/-- If the denominator of `q` divides `n`, then the denominator of `k * q` divides the binomial
coefficient `n.choose k`. Indeed `k * n.choose k = n * (n - 1).choose (k - 1)`, and `n * q` is an
integer. -/
theorem den_natCast_mul_dvd_choose {q : ℚ} {n : ℕ} (hq : q.den ∣ n) (k : ℕ) :
    (k * q).den ∣ n.choose k := by
  obtain _ | k := k
  · simp
  obtain _ | n := n
  · simp
  obtain ⟨z, hz⟩ := (den_dvd_iff_exists_mul_intCast_eq q _).1 (Int.natCast_dvd_natCast.2 hq)
  refine Int.natCast_dvd_natCast.1 ((den_dvd_iff_exists_mul_intCast_eq _ _).2
    ⟨z * n.choose k, ?_⟩)
  have hc : ((n + 1 : ℕ) : ℚ) * n.choose k = (n + 1).choose (k + 1) * (k + 1 : ℕ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  push_cast at hz hc ⊢
  linear_combination (n.choose k : ℚ) * hz - q * hc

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
  choose! k hk using fun i (hi : i ∈ s) ↦
    (Rat.den_dvd_iff_exists_mul_natCast_eq (hx i hi) (∏ j ∈ s, (x j).den)).mp
      (Finset.dvd_prod_of_mem _ hi)
  exact ⟨_, k, Finset.prod_pos fun i _ ↦ (x i).den_pos, fun i hi ↦ by rw [mul_comm, hk i hi]⟩

/-- On a finite set `t`, every value `s i` satisfies `m * s i ∈ ℤ` (where `m` is its multiplicity
in `t`) if and only if the denominator of every rational divides its multiplicity in `t`. -/
theorem forall_exists_int_card_mul_eq_iff_forall_den_dvd {ι : Type*} (t : Finset ι) {s : ι → ℚ} :
    (∀ i ∈ t, ∃ z : ℤ, (#{j ∈ t | s j = s i} : ℚ) * s i = z) ↔
      ∀ q : ℚ, q.den ∣ #{i ∈ t | s i = q} := by
  have key (q : ℚ) :
      q.den ∣ #{i ∈ t | s i = q} ↔ ∃ z : ℤ, (#{i ∈ t | s i = q} : ℚ) * q = z := by
    rw [← Int.natCast_dvd_natCast, Rat.den_dvd_iff_exists_mul_intCast_eq]
    simp [mul_comm]
  refine ⟨fun h q ↦ ?_, fun h i _ ↦ (key _).1 (h _)⟩
  by_cases hq : ∃ i ∈ t, s i = q
  · obtain ⟨i, hi, rfl⟩ := hq
    exact (key _).2 (h i hi)
  · simp [filter_false_of_mem fun i hi hsi ↦ hq ⟨i, hi, hsi⟩]

end Finset

end
