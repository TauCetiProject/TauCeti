/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Rat.Lemmas
public import TauCeti.Data.Real.Dyadic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import TauCeti.Data.Rat.NumDenDvd

/-!
# Dyadic rationals and their heights

A rational number `x` is dyadic, in the sense of `Real.IsDyadic` applied to its image in `ℝ`,
exactly when its denominator is a power of `2` (`Rat.isDyadic_cast_iff_exists_den_eq`). A dyadic
rational `x` has height at most a real number `h` when both its denominator and its absolute value
are at most `2 ^ h`, so a bounded height bounds both the `2`-adic and the archimedean size of `x`.
Heights measure the cost of describing the entries of a matrix or tensor with dyadic entries.

Heights add under products, so the entries of a Kronecker power of a matrix of height `h` have
height at most `n * h`, and the height of a sum is at most the larger height plus `1`.

## Main definitions

* `Rat.IsDyadicOfHeight x h`: `x` is dyadic, and its denominator and absolute value are at most
  `2 ^ h`.

## Main results

* `Rat.isDyadic_cast_iff_exists_den_eq`: a rational number is dyadic exactly when its denominator
  is a power of `2`.
* `Rat.odd_den_sum`: a finite sum of rational numbers with odd denominators has an odd
  denominator.
* `Rat.den_eq_one_of_isDyadic_cast_of_odd_den`: a dyadic rational number with an odd denominator
  is an integer.
* `Rat.isDyadic_cast_iff_exists_isDyadicOfHeight`: a rational number is dyadic exactly when it has
  some height.
* `Rat.IsDyadicOfHeight.mul`, `Rat.IsDyadicOfHeight.prod`, `Rat.IsDyadicOfHeight.pow`: heights add
  under products.
* `Rat.IsDyadicOfHeight.add`, `Rat.IsDyadicOfHeight.sub`: the height of a sum or difference is at
  most the larger height plus `1`.
-/

public section

namespace Rat

/-- A rational number is dyadic of height at most `h` when it is dyadic and both its denominator
and its absolute value are at most `2 ^ h`. -/
def IsDyadicOfHeight (x : ℚ) (h : ℝ) : Prop :=
  (x : ℝ).IsDyadic ∧ (x.den : ℝ) ≤ 2 ^ h ∧ |(x : ℝ)| ≤ 2 ^ h

variable {x y : ℚ} {a b : ℝ}

/-! ### Dyadic rationals -/

/-- A rational number is dyadic exactly when its denominator divides a power of `2`. -/
theorem isDyadic_cast_iff_exists_den_dvd : (x : ℝ).IsDyadic ↔ ∃ k : ℕ, x.den ∣ 2 ^ k := by
  simp_rw [Real.isDyadic_iff, den_dvd_iff_exists_eq_intCast_div (pow_ne_zero _ two_ne_zero)]
  rw [exists_comm]
  norm_cast

/-- A rational number is dyadic exactly when its denominator is a power of `2`. -/
theorem isDyadic_cast_iff_exists_den_eq : (x : ℝ).IsDyadic ↔ ∃ k : ℕ, x.den = 2 ^ k := by
  rw [isDyadic_cast_iff_exists_den_dvd]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨k, hk.dvd⟩⟩
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hk
  exact ⟨j, hj⟩

/-- A finite sum of rational numbers with odd denominators has an odd denominator. -/
theorem odd_den_sum {ι : Type*} (s : Finset ι) {f : ι → ℚ} (h : ∀ i ∈ s, Odd (f i).den) :
    Odd (∑ i ∈ s, f i).den :=
  Finset.sum_induction _ (fun r : ℚ ↦ Odd r.den)
    (fun r t hr ht ↦ (hr.mul ht).of_dvd_nat (add_den_dvd r t)) (by simp) h

/-- A dyadic rational number with an odd denominator is an integer. -/
theorem den_eq_one_of_isDyadic_cast_of_odd_den (hx : (x : ℝ).IsDyadic) (hodd : Odd x.den) :
    x.den = 1 := by
  obtain ⟨k, hk⟩ := isDyadic_cast_iff_exists_den_dvd.1 hx
  exact ((Nat.coprime_two_right.2 hodd).pow_right k).eq_one_of_dvd hk

/-! ### Heights -/

/-- The defining property of heights: `x` is dyadic, and its denominator and absolute value are at
most `2 ^ a`. -/
theorem isDyadicOfHeight_iff :
    x.IsDyadicOfHeight a ↔ (x : ℝ).IsDyadic ∧ (x.den : ℝ) ≤ 2 ^ a ∧ |(x : ℝ)| ≤ 2 ^ a :=
  Iff.rfl

theorem IsDyadicOfHeight.isDyadic (hx : x.IsDyadicOfHeight a) : (x : ℝ).IsDyadic :=
  hx.1

theorem IsDyadicOfHeight.den_le (hx : x.IsDyadicOfHeight a) : (x.den : ℝ) ≤ 2 ^ a :=
  hx.2.1

theorem IsDyadicOfHeight.abs_le (hx : x.IsDyadicOfHeight a) : |(x : ℝ)| ≤ 2 ^ a :=
  hx.2.2

/-- Heights are nonnegative, since denominators are at least `1`. -/
theorem IsDyadicOfHeight.nonneg (hx : x.IsDyadicOfHeight a) : 0 ≤ a := by
  by_contra! ha
  have : (1 : ℝ) ≤ 2 ^ a := (Nat.one_le_cast.2 x.den_pos).trans hx.den_le
  exact this.not_gt (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two ha)

/-- A larger height bound is still a height bound. -/
theorem IsDyadicOfHeight.mono (hx : x.IsDyadicOfHeight a) (hab : a ≤ b) :
    x.IsDyadicOfHeight b :=
  have h2 : (2 : ℝ) ^ a ≤ 2 ^ b := Real.rpow_le_rpow_of_exponent_le one_le_two hab
  ⟨hx.isDyadic, hx.den_le.trans h2, hx.abs_le.trans h2⟩

/-- A rational number is dyadic exactly when it has some height. -/
theorem isDyadic_cast_iff_exists_isDyadicOfHeight :
    (x : ℝ).IsDyadic ↔ ∃ h : ℝ, x.IsDyadicOfHeight h := by
  refine ⟨fun hx ↦ ?_, fun ⟨h, hx⟩ ↦ hx.isDyadic⟩
  refine ⟨Real.logb 2 (max x.den |(x : ℝ)|), hx, ?_, ?_⟩ <;>
    rw [Real.rpow_logb two_pos (by norm_num)
      (lt_max_of_lt_left (Nat.cast_pos.2 x.den_pos))]
  exacts [le_max_left _ _, le_max_right _ _]

/-- An integer of absolute value at most `2 ^ a` has height `a`, for `a ≥ 0`. -/
theorem isDyadicOfHeight_intCast {n : ℤ} (hn : |(n : ℝ)| ≤ 2 ^ a) (ha : 0 ≤ a) :
    (n : ℚ).IsDyadicOfHeight a :=
  ⟨by simp, by simpa using Real.one_le_rpow one_le_two ha, by simpa using hn⟩

/-- `0` has every nonnegative height. -/
theorem isDyadicOfHeight_zero (ha : 0 ≤ a) : (0 : ℚ).IsDyadicOfHeight a := by
  simpa using isDyadicOfHeight_intCast (n := 0) (by rw [Int.cast_zero, abs_zero]; positivity) ha

/-- `1` has every nonnegative height. -/
theorem isDyadicOfHeight_one (ha : 0 ≤ a) : (1 : ℚ).IsDyadicOfHeight a := by
  simpa using isDyadicOfHeight_intCast (n := 1) (by simpa using Real.one_le_rpow one_le_two ha) ha

/-- Negation preserves heights. -/
theorem IsDyadicOfHeight.neg (hx : x.IsDyadicOfHeight a) : (-x).IsDyadicOfHeight a :=
  ⟨by simpa using hx.isDyadic.neg, by simpa using hx.den_le, by simpa using hx.abs_le⟩

@[simp]
theorem isDyadicOfHeight_neg : (-x).IsDyadicOfHeight a ↔ x.IsDyadicOfHeight a :=
  ⟨fun h ↦ by simpa using h.neg, .neg⟩

/-- Heights add under products. -/
theorem IsDyadicOfHeight.mul (hx : x.IsDyadicOfHeight a) (hy : y.IsDyadicOfHeight b) :
    (x * y).IsDyadicOfHeight (a + b) := by
  refine ⟨by simpa using hx.isDyadic.mul hy.isDyadic, ?_, ?_⟩ <;> rw [Real.rpow_add two_pos]
  · have hden : (x * y).den ≤ x.den * y.den :=
      Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) (mul_den_dvd x y)
    calc ((x * y).den : ℝ) ≤ x.den * y.den := by exact_mod_cast hden
      _ ≤ 2 ^ a * 2 ^ b := mul_le_mul hx.den_le hy.den_le (by positivity) (by positivity)
  · rw [cast_mul, abs_mul]
    exact mul_le_mul hx.abs_le hy.abs_le (abs_nonneg _) (by positivity)

/-- The height of a finite product is at most the sum of the heights of its factors. -/
theorem IsDyadicOfHeight.prod {ι : Type*} {s : Finset ι} {f : ι → ℚ} {h : ι → ℝ}
    (hf : ∀ i ∈ s, (f i).IsDyadicOfHeight (h i)) :
    (∏ i ∈ s, f i).IsDyadicOfHeight (∑ i ∈ s, h i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact isDyadicOfHeight_one le_rfl
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- The `n`-th power of a dyadic rational of height `a` has height `n * a`. -/
theorem IsDyadicOfHeight.pow (hx : x.IsDyadicOfHeight a) (n : ℕ) :
    (x ^ n).IsDyadicOfHeight (n * a) := by
  simpa using IsDyadicOfHeight.prod (s := Finset.range n) fun _ _ ↦ hx

/-- The height of a sum is at most the larger height plus `1`. -/
theorem IsDyadicOfHeight.add (hx : x.IsDyadicOfHeight a) (hy : y.IsDyadicOfHeight b) :
    (x + y).IsDyadicOfHeight (max a b + 1) := by
  replace hx := hx.mono (le_max_left a b)
  replace hy := hy.mono (le_max_right a b)
  obtain ⟨k, hk⟩ := isDyadic_cast_iff_exists_den_eq.1 hx.isDyadic
  obtain ⟨l, hl⟩ := isDyadic_cast_iff_exists_den_eq.1 hy.isDyadic
  -- Of two powers of `2` one divides the other, so the denominator of `x + y` divides the larger
  -- of the two denominators.
  have hdvd : x.den ∣ y.den ∨ y.den ∣ x.den := by
    rw [hk, hl]
    exact (le_total k l).imp (Nat.pow_dvd_pow 2) (Nat.pow_dvd_pow 2)
  have hden : ((x + y).den : ℝ) ≤ 2 ^ max a b := by
    rcases hdvd with h | h
    · exact (Nat.cast_le.2 (Nat.le_of_dvd y.den_pos
        ((add_den_dvd_lcm x y).trans (Nat.lcm_dvd h dvd_rfl)))).trans hy.den_le
    · exact (Nat.cast_le.2 (Nat.le_of_dvd x.den_pos
        ((add_den_dvd_lcm x y).trans (Nat.lcm_dvd dvd_rfl h)))).trans hx.den_le
  refine ⟨by simpa using hx.isDyadic.add hy.isDyadic, ?_, ?_⟩
  · exact hden.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
  · rw [cast_add, Real.rpow_add_one two_ne_zero]
    linarith [abs_add_le (x : ℝ) y, hx.abs_le, hy.abs_le]

/-- The height of a difference is at most the larger height plus `1`. -/
theorem IsDyadicOfHeight.sub (hx : x.IsDyadicOfHeight a) (hy : y.IsDyadicOfHeight b) :
    (x - y).IsDyadicOfHeight (max a b + 1) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

end Rat
