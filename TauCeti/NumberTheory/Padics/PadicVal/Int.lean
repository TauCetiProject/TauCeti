/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Int.Basic

/-!
# Integer valuations

The `p`-adic valuation of integers satisfies the ultrametric inequality
`min (v_p a) (v_p b) ≤ v_p (a + b)` (`padicValInt.min_le_padicValInt_add`), and multiplying by an
integer prime to `p` does not change the valuation at `p`. When a finite product is a perfect
power and a prime divides only one factor, the exponent divides the valuation of that factor.
-/

public section

/-- The minimum of the `p`-adic valuations of two integers is at most the valuation of their
sum. This is the integer version of `padicValRat.min_le_padicValRat_add`. -/
theorem padicValInt.min_le_padicValInt_add {p : ℕ} [Fact p.Prime] {a b : ℤ} (hab : a + b ≠ 0) :
    min (padicValInt p a) (padicValInt p b) ≤ padicValInt p (a + b) := by
  have h := padicValRat.min_le_padicValRat_add (p := p) (q := a) (r := b) (by exact_mod_cast hab)
  rwa [← Int.cast_add, padicValRat.of_int, padicValRat.of_int, padicValRat.of_int,
    ← Nat.cast_min, Nat.cast_le] at h

/-- Multiplying by an integer prime to `p` does not change the valuation at `p`. -/
theorem padicValInt.mul_of_not_dvd_left {p : ℕ} [Fact p.Prime] {a b : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    padicValInt p (a * b) = padicValInt p b := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have ha0 : a ≠ 0 := by rintro rfl; exact ha (dvd_zero _)
    rw [padicValInt.mul ha0 hb, padicValInt.eq_zero_of_not_dvd ha, zero_add]

/-- If only the factor at `i` can contribute to the valuation at a prime, that factor's
valuation is divisible by the exponent of the perfect-power product. -/
theorem Finset.dvd_padicValInt_of_prod_eq_pow {ι : Type*} {s : Finset ι} {i : ι}
    {f : ι → ℤ} {y : ℤ} {ℓ q : ℕ} (hi : i ∈ s) (hp : q.Prime)
    (hprod : ∏ j ∈ s, f j = y ^ ℓ)
    (huniq : (q : ℤ) ∣ f i → ∀ j ∈ s, (q : ℤ) ∣ f j → j = i) :
    ℓ ∣ padicValInt q (f i) := by
  classical
  by_cases hqi : (q : ℤ) ∣ f i
  · have hp' : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hval := congrArg (emultiplicity (q : ℤ)) hprod
    rw [Finset.emultiplicity_prod hp', Finset.sum_eq_single_of_mem i hi] at hval
    · have hmul := multiplicity_eq_of_emultiplicity_eq hval
      rw [padicValInt.of_ne_one_ne_zero, hmul, multiplicity_pow hp']
      exact dvd_mul_right ..
    · exact fun j hj hji ↦ emultiplicity_eq_zero.mpr fun hqj ↦ hji (huniq hqi j hj hqj)
  · rw [padicValInt.eq_zero_of_not_dvd hqi]
    exact dvd_zero _
