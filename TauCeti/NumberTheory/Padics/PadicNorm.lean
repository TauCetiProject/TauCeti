/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Ostrowski

/-!
# The `p`-adic norm of rational numbers

The norms of the reduced numerator and denominator are the truncated norm and
the reciprocal local height respectively. These formulas translate conditions on
a reduced fraction into separate conditions on its numerator and denominator.

For a product of distinct primes with integer exponents, the norm at `p` reads off
only the exponent at `p`, even when the product has a denominator.
-/

public section

/-- An absolute value lies over the p-adic absolute value exactly when its restriction
to rational numbers agrees with the p-adic norm. -/
theorem AbsoluteValue.liesOver_padic_iff {K : Type*} [DivisionRing K] [Algebra ℚ K]
    (w : AbsoluteValue K ℝ) (p : ℕ) [Fact p.Prime] :
    w.LiesOver (Rat.AbsoluteValue.padic p) ↔ ∀ x : ℚ, w x = padicNorm p x := by
  simp [AbsoluteValue.liesOver_iff, AbsoluteValue.ext_iff]

namespace padicNorm

variable {p : ℕ} [hp : Fact p.Prime]

/-- A prime cannot divide both terms of a reduced fraction, so at least one of their
p-adic norms is `1`. -/
theorem num_eq_one_or_den_eq_one (x : ℚ) :
    padicNorm p x.num = 1 ∨ padicNorm p x.den = 1 := by
  rw [int_eq_one_iff, nat_eq_one_iff, Int.natCast_dvd]
  exact or_iff_not_imp_left.mpr fun h hden ↦ hp.out.not_dvd_one
    (x.reduced.gcd_eq_one ▸ Nat.dvd_gcd (not_not.mp h) hden)

/-- The p-adic norm of the reduced denominator is the reciprocal local height. -/
theorem den_eq_inv_max_one (x : ℚ) :
    padicNorm p x.den = (max 1 (padicNorm p x))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [mul_max_of_nonneg _ _ (padicNorm.nonneg _), mul_one, ← padicNorm.mul, mul_comm,
    Rat.mul_den_eq_num]
  rcases num_eq_one_or_den_eq_one (p := p) x with h | h
  · rw [h, max_eq_right (of_nat _)]
  · rw [h, max_eq_left (padicNorm.of_int _)]

/-- The p-adic norm of the reduced numerator is the distance to zero truncated at one. -/
theorem num_eq_min_one (x : ℚ) :
    padicNorm p x.num = min 1 (padicNorm p x) := by
  rw [← Rat.mul_den_eq_num, padicNorm.mul, den_eq_inv_max_one, ← div_eq_mul_inv,
    div_eq_iff (by positivity), min_mul_max, one_mul]

end padicNorm

namespace Nat.Primes

/-- The `p`-adic norm of a finite product of prime powers is `p` raised to the negative
of its exponent in the product, and is `1` if `p` is not among the factors. -/
theorem padicNorm_prod_prime_zpow (p : Nat.Primes) (S : Finset Nat.Primes) (e : Nat.Primes → ℤ) :
    padicNorm (p : ℕ) (∏ q ∈ S, (q.val : ℚ) ^ e q) =
      if p ∈ S then (p.val : ℚ) ^ (-e p) else 1 := by
  let : Fact (p : ℕ).Prime := ⟨p.property⟩
  let v := IsAbsoluteValue.toAbsoluteValue (padicNorm (p : ℕ))
  have hv_apply (x : ℚ) : v x = padicNorm (p : ℕ) x :=
    IsAbsoluteValue.toAbsoluteValue_apply _ x
  calc
    _ = v (∏ q ∈ S, (q.val : ℚ) ^ e q) := (hv_apply _).symm
    _ = ∏ q ∈ S, v (q.val : ℚ) ^ e q := by simp only [map_prod, map_zpow₀]
    _ = _ := by
      have hoff (q : Nat.Primes) (hq : q ≠ p) : v (q.val : ℚ) ^ e q = 1 := by
        let : Fact (q : ℕ).Prime := ⟨q.property⟩
        suffices v (q.val : ℚ) = 1 by rw [this, one_zpow]
        rw [hv_apply]
        exact padicNorm.padicNorm_of_prime_of_ne
          (fun h ↦ hq ((Nat.Primes.coe_nat_inj p q).mp h).symm)
      by_cases hp : p ∈ S
      · rw [ite_eq_left hp, Finset.prod_eq_single_of_mem p hp (fun q _ hq ↦ hoff q hq)]
        rw [hv_apply, padicNorm.padicNorm_p_of_prime, inv_zpow, zpow_neg]
      · rw [ite_eq_right hp, Finset.prod_eq_one fun q hq ↦ hoff q (ne_of_mem_of_not_mem hq hp)]

end Nat.Primes
