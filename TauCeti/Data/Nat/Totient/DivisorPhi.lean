/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ArithmeticFunction.JordanTotient

/-!
# The divisor sum `Φ(n) = ∑_{d ∣ n} φ(d) / d`

For `n ≥ 1`, `Nat.divisorPhi n` is the rational number `∑_{d ∣ n} φ(d) / d`, the sum running over
the positive divisors of `n`; with Mathlib's convention that `0` has no divisors, `Φ(0) = 0`.

In a cyclic group of order `n` there are `φ(d)` elements of order `d` for each `d ∣ n`, so `Φ(n)`
is the sum of the inverse orders of the elements of a cyclic group of order `n`
(`IsCyclic.sum_inv_orderOf`). This is how `Φ` enters the count of the orbits of a rotation on the
nonzero points of a Markoff surface over a finite field: a conic slice on which the rotation acts
through an element of order `d` splits into orbits of size `d`.

## Main definitions

* `Nat.divisorPhi n`: the rational number `∑_{d ∣ n} φ(d) / d`.

## Main results

* `Nat.divisorPhi_zero`, `Nat.divisorPhi_one`: `Φ(0) = 0` and `Φ(1) = 1`.
* `Nat.divisorPhi_prime`: `Φ(ℓ) = 2 - 1 / ℓ` for a prime `ℓ`.
* `Nat.sum_Ioc_gcd_eq_sum_divisors`, `Nat.sum_Ioc_gcd_eq_mul_divisorPhi`: Pillai's identity
  `∑_{a=1}^{n} gcd(a, n) = ∑_{d ∣ n} φ(d) (n / d) = n Φ(n)`.
* `Nat.divisorPhi_le_card_divisors`: `Φ(n)` is at most the number of divisors of `n`.
* `Nat.sum_Ico_gcd_div_le_card_divisors_sub_one`: `∑_{1 ≤ a < n} gcd(a, n) / n ≤ τ(n) - 1` for
  `n ≥ 1`, with `τ(n)` the number of divisors of `n`.

## References

* W. Y. Chen, *Nonabelian level structures, Nielsen equivalence, and Markoff triples*,
  Ann. of Math. 199 (2024), 301–443, Definition 5.3.4.
-/

public section

namespace Nat

/-- The divisor sum `Φ(n) = ∑_{d ∣ n} φ(d) / d`, as a rational number. It is `0` at `n = 0`,
which has no positive divisors in Mathlib's convention. -/
def divisorPhi (n : ℕ) : ℚ :=
  ∑ d ∈ n.divisors, (φ d : ℚ) / d

/-- `Φ(n)` is the sum of `φ(d) / d` over the positive divisors `d` of `n`. -/
theorem divisorPhi_def (n : ℕ) : divisorPhi n = ∑ d ∈ n.divisors, (φ d : ℚ) / d := (rfl)

/-- `Φ(0) = 0`: the empty divisor sum. -/
@[simp]
theorem divisorPhi_zero : divisorPhi 0 = 0 := by
  simp [divisorPhi_def]

/-- `Φ(1) = 1`. -/
@[simp]
theorem divisorPhi_one : divisorPhi 1 = 1 := by
  simp [divisorPhi_def]

/-- For a prime `ℓ`, `Φ(ℓ) = 1 + (ℓ - 1) / ℓ = 2 - 1 / ℓ`. -/
theorem divisorPhi_prime {ℓ : ℕ} (hℓ : ℓ.Prime) : divisorPhi ℓ = 2 - 1 / ℓ := by
  have hℓ0 : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  rw [divisorPhi_def, hℓ.divisors, Finset.sum_pair (Ne.symm hℓ.one_lt.ne'), totient_one,
    totient_prime hℓ, cast_sub hℓ.one_le]
  push_cast
  field_simp
  ring

/-- **Pillai's identity.** `∑_{a=1}^{n} gcd(a, n) = ∑_{d ∣ n} φ(d) (n / d)`: writing
`gcd(a, n) = ∑_{d ∣ gcd(a, n)} φ(d)`, each divisor `d` of `n` divides `n / d` of the `a ≤ n`. -/
theorem sum_Ioc_gcd_eq_sum_divisors (n : ℕ) :
    ∑ a ∈ Finset.Ioc 0 n, gcd a n = ∑ d ∈ n.divisors, φ d * (n / d) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  calc ∑ a ∈ Finset.Ioc 0 n, gcd a n
      = ∑ a ∈ Finset.Ioc 0 n, ∑ d ∈ n.divisors with d ∣ a, φ d := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have h := ArithmeticFunction.gcd_pow_eq_sum_jordanTotient 1 a hn
        simp only [pow_one, ArithmeticFunction.jordanTotient_one_apply] at h
        exact_mod_cast h
    _ = ∑ d ∈ n.divisors, ∑ a ∈ Finset.Ioc 0 n with d ∣ a, φ d := by
        simp only [Finset.sum_filter]
        exact Finset.sum_comm
    _ = ∑ d ∈ n.divisors, φ d * (n / d) := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Finset.sum_const, Ioc_filter_dvd_card_eq_div, smul_eq_mul, Nat.mul_comm]

/-- **Pillai's identity**, with `Φ`: `∑_{a=1}^{n} gcd(a, n) = n Φ(n)`. -/
theorem sum_Ioc_gcd_eq_mul_divisorPhi (n : ℕ) :
    ∑ a ∈ Finset.Ioc 0 n, (gcd a n : ℚ) = n * divisorPhi n := by
  rw [← Nat.cast_sum, sum_Ioc_gcd_eq_sum_divisors, Nat.cast_sum, divisorPhi_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (pos_of_mem_divisors hd).ne'
  rw [Nat.cast_mul, Nat.cast_div (dvd_of_mem_divisors hd) hd0]
  field_simp

/-- `Φ(n) ≤ τ(n)`, the number of divisors of `n`, since `φ(d) ≤ d`. -/
theorem divisorPhi_le_card_divisors (n : ℕ) : divisorPhi n ≤ n.divisors.card := by
  rw [divisorPhi_def, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  exact Finset.sum_le_sum fun d _ ↦
    div_le_one_of_le₀ (by exact_mod_cast totient_le d) (Nat.cast_nonneg d)

/-- For `n ≥ 1`, `∑_{1 ≤ a < n} gcd(a, n) / n ≤ τ(n) - 1`, where `τ(n)` is the number of divisors
of `n`: by Pillai's identity the sum over `1 ≤ a ≤ n` is `Φ(n) ≤ τ(n)`, and the term `a = n`
is `1`. -/
theorem sum_Ico_gcd_div_le_card_divisors_sub_one {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} (hn : 1 ≤ n) :
    ∑ a ∈ Finset.Ico 1 n, (gcd a n : K) / n ≤ n.divisors.card - 1 := by
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hsum : ∑ a ∈ Finset.Ico 1 n, (gcd a n : ℚ) / n + 1 = divisorPhi n := by
    have h := sum_Ioc_gcd_eq_mul_divisorPhi n
    rw [← Finset.Icc_add_one_left_eq_Ioc, zero_add, ← Finset.sum_Ico_add_eq_sum_Icc hn,
      gcd_self] at h
    rw [← Finset.sum_div, div_add_one hn0, h, mul_div_cancel_left₀ _ hn0]
  have hle : ∑ a ∈ Finset.Ico 1 n, (gcd a n : ℚ) / n ≤ n.divisors.card - 1 := by
    linarith [divisorPhi_le_card_divisors n]
  have h := (Rat.cast_le (K := K)).2 hle
  push_cast at h
  exact h

end Nat
