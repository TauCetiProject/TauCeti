/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# The `p`-adic norm of rational numbers

The norms of the reduced numerator and denominator are the truncated norm and
the reciprocal local height respectively. These formulas translate conditions on
a reduced fraction into separate conditions on its numerator and denominator. In particular,
a rational number has norm at least `1` exactly when `p` does not divide its reduced numerator
(`padicNorm.one_le_iff_not_dvd_num`). In that case its quotient by any nonzero natural number
also has norm at least `1` (`Padic.one_le_norm_div_natCast`).

For a product of distinct primes with integer exponents, the norm at `p` reads off
only the exponent at `p`, even when the product has a denominator. Hence the `p`-adic valuation of
such a product is that exponent (`padicValRat.prod_zpow_of_prime`), and if the product is an `n`-th
power then `n` divides every exponent (`Rat.dvd_of_pow_eq_prod_zpow`).

`Rat.min_one_norm_sub_le` compares the truncated distance to a `p`-adic target with the
distance after clearing the rational denominator.

The `p`-part of `lcm(1, …, k)` is the largest power of `p` that is at most `k`, so
`‖lcm(1, …, k)‖ ≥ k⁻¹` in `ℚ_[p]` (`Padic.inv_natCast_le_norm_lcmUpto`). This bounds the
`p`-adic size of numbers whose denominators divide a power of `lcm(1, …, k)`, such as the divided
derivatives of binomial polynomials.
-/

public section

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

/-- A rational number has p-adic norm at least `1` if and only if `p` does not divide its reduced
numerator. -/
theorem one_le_iff_not_dvd_num (x : ℚ) : 1 ≤ padicNorm p x ↔ ¬(p : ℤ) ∣ x.num := by
  rw [← int_eq_one_iff, num_eq_min_one, min_eq_left_iff]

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

namespace Rat

/-- The truncated `p`-adic distance from a rational number `x` to `γ` is at most
`max 1 ‖γ‖ ‖x.den‖ ‖x - γ‖`, that is, `max 1 ‖γ‖ ‖x.num - x.den γ‖`. -/
theorem min_one_norm_sub_le {p : ℕ} [Fact p.Prime] (x : ℚ) (γ : ℚ_[p]) :
    min 1 ‖(x : ℚ_[p]) - γ‖ ≤ max 1 ‖γ‖ * (‖(x.den : ℚ_[p])‖ * ‖(x : ℚ_[p]) - γ‖) := by
  set D := ‖(x.den : ℚ_[p])‖
  set E := ‖(x : ℚ_[p]) - γ‖
  set M := max 1 ‖γ‖
  by_cases hMD : 1 ≤ M * D
  · calc min 1 E ≤ E := min_le_right _ _
      _ ≤ M * D * E := le_mul_of_one_le_left (norm_nonneg _) hMD
      _ = M * (D * E) := mul_assoc _ _ _
  -- Otherwise `D < 1`, so the numerator is a unit and `x.num - x.den γ` has norm at least `1`.
  rw [not_le] at hMD
  have hM : 1 ≤ M := le_max_left _ _
  have hD1 : D < 1 := lt_of_le_of_lt (le_mul_of_one_le_left (norm_nonneg _) hM) hMD
  have hnum : ‖(x.num : ℚ_[p])‖ = 1 := by
    have hd : D = padicNorm p x.den := by
      simpa only [Rat.cast_natCast] using Padic.eq_padicNorm (p := p) (x.den : ℚ)
    rcases padicNorm.num_eq_one_or_den_eq_one (p := p) x with h | h
    · simpa [h] using Padic.eq_padicNorm (p := p) (x.num : ℚ)
    · exact absurd (by rw [hd, h, Rat.cast_one]) hD1.ne
  have hdγ : ‖(x.den : ℚ_[p]) * γ‖ < 1 := by
    rw [norm_mul, mul_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) hMD
  have hDE : 1 ≤ D * E := by
    have h := Padic.nonarchimedean ((x.num : ℚ_[p]) - (x.den : ℚ_[p]) * γ)
      ((x.den : ℚ_[p]) * γ)
    have hx : (x : ℚ_[p]) * x.den = x.num := by exact_mod_cast x.mul_den_eq_num
    rw [sub_add_cancel, hnum, ← hx, mul_comm (x : ℚ_[p]), ← mul_sub, norm_mul] at h
    exact (le_max_iff.mp h).resolve_right hdγ.not_ge
  calc min 1 E ≤ 1 := min_le_left _ _
    _ ≤ M * (D * E) := one_le_mul_of_one_le_of_one_le hM hDE

end Rat

namespace Padic

variable {p : ℕ} [Fact p.Prime]

/-- If `p` does not divide the reduced numerator of `x : ℚ`, then dividing `x` by a nonzero natural
number `n` gives a number of `p`-adic norm at least `1`: `‖x‖ ≥ 1` and `‖n‖ ≤ 1`. -/
theorem one_le_norm_div_natCast {x : ℚ} (hx : ¬(p : ℤ) ∣ x.num) {n : ℕ} (hn : n ≠ 0) :
    1 ≤ ‖((x / n : ℚ) : ℚ_[p])‖ := by
  have hn0 : 0 < padicNorm p n :=
    (padicNorm.nonneg _).lt_of_ne' (padicNorm.ne_zero (Nat.cast_ne_zero.2 hn))
  rw [Padic.eq_padicNorm, padicNorm.div]
  exact_mod_cast (one_le_div₀ hn0).2
    ((padicNorm.of_nat n).trans ((padicNorm.one_le_iff_not_dvd_num x).2 hx))

/-- The `p`-adic norm of `lcm(1, …, k)` is the reciprocal of its `p`-part,
`p ^ ⌊log_p k⌋`. This also holds for `k = 0`, when `Nat.lcmUpto 0 = 1`. -/
theorem norm_lcmUpto (k : ℕ) :
    ‖(Nat.lcmUpto k : ℚ_[p])‖ = ((p : ℝ) ^ Nat.log p k)⁻¹ := by
  have hp : p.Prime := Fact.out
  have hn := Nat.lcmUpto_ne_zero k
  have hcompl : ‖((Nat.lcmUpto k / p ^ (Nat.lcmUpto k).factorization p : ℕ) : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.2 (Nat.coprime_ordCompl hp hn)
  rw [← Nat.ordProj_mul_ordCompl_eq_self (Nat.lcmUpto k) p, Nat.cast_mul, norm_mul, hcompl,
    mul_one, Nat.factorization_lcmUpto k hp, Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow]

/-- The `p`-part of `lcm(1, …, k)` is `p ^ ⌊log_p k⌋ ≤ k`, so its `p`-adic norm is at least
`k⁻¹`. For `k = 0` both sides are trivial: `0⁻¹ = 0` and `lcm(1, …, 0) = 1`. -/
theorem inv_natCast_le_norm_lcmUpto (k : ℕ) : (k : ℝ)⁻¹ ≤ ‖(Nat.lcmUpto k : ℚ_[p])‖ := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have hp : p.Prime := Fact.out
  rw [norm_lcmUpto]
  exact inv_anti₀ (pow_pos (Nat.cast_pos.2 hp.pos) _) (by exact_mod_cast Nat.pow_log_le_self p hk)

end Padic

/-- The `p`-adic valuation of a monomial `∏ q ∈ T, q ^ e q` in distinct primes is `e p` if `p`
occurs among them, and zero otherwise. -/
theorem padicValRat.prod_zpow_of_prime {p : ℕ} [hp : Fact p.Prime] {T : Finset ℕ}
    (hT : ∀ q ∈ T, q.Prime) (e : ℕ → ℤ) :
    padicValRat p (∏ q ∈ T, (q : ℚ) ^ e q) = if p ∈ T then e p else 0 := by
  -- The type changes from `Finset (Subtype Nat.Prime)` to `Finset Nat.Primes`, by definition.
  let S : Finset Nat.Primes := T.subtype Nat.Prime
  have hmem (q : Nat.Primes) : q ∈ S ↔ (q : ℕ) ∈ T := Finset.mem_subtype
  have hprod : ∏ q ∈ S, ((q : ℕ) : ℚ) ^ e q = ∏ q ∈ T, (q : ℚ) ^ e q :=
    Finset.prod_subtype_of_mem (fun q : ℕ ↦ (q : ℚ) ^ e q) hT
  have h := (congrArg (padicNorm p) hprod).symm.trans
    (Nat.Primes.padicNorm_prod_prime_zpow ⟨p, hp.out⟩ S fun q ↦ e q)
  have hne : ∏ q ∈ T, (q : ℚ) ^ e q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq ↦
    zpow_ne_zero _ (Nat.cast_ne_zero.mpr (hT q hq).ne_zero)
  have h1 : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
  rw [padicNorm.eq_zpow_of_ne_zero hne] at h
  by_cases hm : p ∈ T
  · rw [ite_eq_left hm]
    exact neg_injective (zpow_right_injective₀ (by positivity) h1.ne'
      (h.trans (ite_eq_left ((hmem ⟨p, hp.out⟩).mpr hm))))
  · rw [ite_eq_right hm]
    exact neg_eq_zero.mp (zpow_right_injective₀ (by positivity) h1.ne'
      ((h.trans (ite_eq_right (mt (hmem ⟨p, hp.out⟩).mp hm))).trans (zpow_zero _).symm))

/-- If a monomial `∏ q ∈ S, q ^ e q` in distinct primes is the `n`-th power of a rational number,
then `n` divides every exponent. -/
theorem Rat.dvd_of_pow_eq_prod_zpow {n : ℕ} {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (e : ℕ → ℤ)
    {b : ℚ} (h : b ^ n = ∏ q ∈ S, (q : ℚ) ^ e q) {p : ℕ} (hp : p ∈ S) : (n : ℤ) ∣ e p := by
  have : Fact p.Prime := ⟨hS p hp⟩
  have hv := congrArg (padicValRat p) h
  rw [padicValRat.pow, padicValRat.prod_zpow_of_prime hS, ite_eq_left hp] at hv
  exact ⟨padicValRat p b, hv.symm⟩
