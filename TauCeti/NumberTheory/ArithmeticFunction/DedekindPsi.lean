/-
Copyright (c) 2026 The Tau Ceti contributors, Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticFunction.JordanTotient
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Tactic.FieldSimp
import TauCeti.Data.Nat.Totient

/-!
# The Dedekind ψ function

The Dedekind ψ function `ψ = μ² * id`, so `ψ n = ∑_{d ∣ n} μ d ^ 2 * (n / d)`, has the Euler
product `ψ n = n * ∏_{p ∣ n} (1 + p⁻¹)`, and it is the factor of Jordan's totient function `J₂`
complementary to Euler's totient function: `ψ n * φ n = J₂ n`.

## Main definitions and results

* `ArithmeticFunction.dedekindPsi`: the Dedekind ψ function `ψ = μ² * id`, with integer values.
* `ArithmeticFunction.dedekindPsi_eq_prod`: the Euler product `ψ n = n * ∏_{p ∣ n} (1 + p⁻¹)`.
* `ArithmeticFunction.dedekindPsi_apply_prime_pow`: `ψ (p ^ k) = p ^ (k - 1) * (p + 1)`.
* `ArithmeticFunction.dedekindPsi_mul_totient`: `ψ n * φ n = J₂ n`.
* `ArithmeticFunction.dedekindPsi_eq_sum_gcd_totient`: a divisor sum weighted by the totient of
  the gcd of each factor pair.

## Provenance

The gcd–totient divisor sum adapts the arithmetic identity in Xiangmiao Yin’s
[count of Cox representatives](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/CoxMatrices/Cardinality.lean#L1-L257).

## References

* L. E. Dickson, *History of the theory of numbers*, Vol. I, Chapter V.
-/

public section

open Finset

namespace ArithmeticFunction

open scoped ArithmeticFunction.Moebius

/-- The Dedekind ψ function `ψ = μ² * id`, so that `ψ n = ∑_{d ∣ n} μ d ^ 2 * (n / d)`
(`dedekindPsi_apply`) and `ψ n = n * ∏_{p ∣ n} (1 + p⁻¹)` for `n ≠ 0` (`dedekindPsi_eq_prod`).
For `N ≠ 0`, `ψ N` is the index of the congruence subgroup `Γ₀(N)` in `SL₂(ℤ)`, compare
`CongruenceSubgroup.Gamma0_index_mul_prod_primeFactors`. -/
def dedekindPsi : ArithmeticFunction ℤ :=
  pmul μ μ * (ArithmeticFunction.id : ArithmeticFunction ℤ)

theorem dedekindPsi_def :
    dedekindPsi = pmul μ μ * (ArithmeticFunction.id : ArithmeticFunction ℤ) := (rfl)

theorem dedekindPsi_apply (n : ℕ) :
    dedekindPsi n = ∑ d ∈ n.divisors, μ d ^ 2 * ((n / d : ℕ) : ℤ) := by
  rw [dedekindPsi_def, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal
      (fun a b ↦ pmul μ μ a * (ArithmeticFunction.id : ArithmeticFunction ℤ) b)]
  simp [pmul_apply, natCoe_apply, sq]

/-- `ψ` is multiplicative. -/
@[arith_mult]
theorem isMultiplicative_dedekindPsi : dedekindPsi.IsMultiplicative :=
  (isMultiplicative_moebius.pmul isMultiplicative_moebius).mul isMultiplicative_id.natCast

/-- `ψ 1 = 1`. -/
@[simp]
theorem dedekindPsi_apply_one : dedekindPsi 1 = 1 :=
  isMultiplicative_dedekindPsi.map_one

/-- The Euler product of the Dedekind ψ function: `ψ n = n * ∏_{p ∣ n} (1 + p⁻¹)` for
`n ≠ 0`. -/
theorem dedekindPsi_eq_prod {R : Type*} [Field R] [CharZero R] {n : ℕ} (hn : n ≠ 0) :
    (dedekindPsi n : R) = n * ∏ p ∈ n.primeFactors, (1 + (p : R)⁻¹) := by
  -- the multiplicative function `d ↦ μ d * d⁻¹`, made zero at `0`
  let f : ArithmeticFunction R := ⟨fun d ↦ if d = 0 then 0 else μ d * (d : R)⁻¹, by simp⟩
  have hf : f.IsMultiplicative := by
    refine IsMultiplicative.iff_ne_zero.2 ⟨by simp [f], fun {m d} hm hd hmd ↦ ?_⟩
    simp only [f, coe_mk, mul_ne_zero hm hd, hm, hd, ite_false,
      isMultiplicative_moebius.map_mul_of_coprime hmd]
    push_cast
    ring
  have hprod : ∏ p ∈ n.primeFactors, (1 + (p : R)⁻¹) = ∏ p ∈ n.primeFactors, (1 - f p) :=
    Finset.prod_congr rfl fun p hp ↦ by
      have hp := Nat.prime_of_mem_primeFactors hp
      simp [f, hp.ne_zero, moebius_apply_prime hp]
  rw [hprod, hf.prodPrimeFactors_one_sub f hn, dedekindPsi_apply, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  have hdR : (d : R) ≠ 0 := Nat.cast_ne_zero.2 hd0
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, coe_mk, f, hd0, ite_false,
    Nat.cast_div (Nat.dvd_of_mem_divisors hd) hdR]
  field_simp

/-- At a prime power, `ψ (p ^ k) = p ^ (k - 1) * (p + 1)` for `k ≠ 0`. -/
theorem dedekindPsi_apply_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    dedekindPsi (p ^ k) = (p : ℤ) ^ (k - 1) * (p + 1) := by
  have h := dedekindPsi_eq_prod (R := ℚ) (pow_ne_zero k hp.ne_zero)
  rw [Nat.primeFactors_prime_pow hk hp, Finset.prod_singleton] at h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (Nat.pos_of_ne_zero hk)
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  refine Int.cast_injective (α := ℚ) (h.trans ?_)
  push_cast
  field_simp
  ring

/-- At a prime `p`, `ψ p = p + 1`. -/
@[simp]
theorem dedekindPsi_apply_prime {p : ℕ} (hp : p.Prime) : dedekindPsi p = p + 1 := by
  simpa using dedekindPsi_apply_prime_pow hp one_ne_zero

/-- `ψ` and Euler's totient function multiply to `J₂`: `ψ n * φ n = J₂ n`. -/
theorem dedekindPsi_mul_totient (n : ℕ) : dedekindPsi n * n.totient = jordanTotient 2 n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  refine Int.cast_injective (α := ℚ) ?_
  push_cast
  rw [dedekindPsi_eq_prod hn, Nat.totient_eq_mul_prod_factors, jordanTotient_eq_prod 2 hn,
    mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← sq]
  congr 1
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  ring

/-- The Dedekind ψ function is positive away from `0`. -/
theorem dedekindPsi_pos {n : ℕ} (hn : n ≠ 0) : 0 < dedekindPsi n := by
  have h := dedekindPsi_eq_prod (R := ℚ) hn
  have hpos : (0 : ℚ) < n * ∏ p ∈ n.primeFactors, (1 + (p : ℚ)⁻¹) :=
    mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))
      (Finset.prod_pos fun p _ ↦ add_pos_of_pos_of_nonneg one_pos (inv_nonneg.2 p.cast_nonneg))
  exact_mod_cast h ▸ hpos

private def gcdTotientTerm (n d : ℕ) : ℕ :=
  (d / Nat.gcd (n / d) d) * (Nat.gcd (n / d) d).totient

private theorem gcdTotientTerm_mul_of_coprime {m n d e : ℕ}
    (hmn : m.Coprime n) (hd : d ∣ m) (he : e ∣ n) :
    gcdTotientTerm (m * n) (d * e) =
      gcdTotientTerm m d * gcdTotientTerm n e := by
  have hMd : m / d ∣ m := ⟨d, (Nat.div_mul_cancel hd).symm⟩
  have hNe : n / e ∣ n := ⟨e, (Nat.div_mul_cancel he).symm⟩
  have hde : d.Coprime e :=
    (hmn.coprime_dvd_left hd).coprime_dvd_right he
  have hNd : (n / e).Coprime d :=
    ((hmn.coprime_dvd_left hd).coprime_dvd_right hNe).symm
  have hMe : (m / d).Coprime e :=
    (hmn.coprime_dvd_left hMd).coprime_dvd_right he
  have hgcd : Nat.gcd (m / d * (n / e)) (d * e) =
      Nat.gcd (m / d) d * Nat.gcd (n / e) e := by
    rw [hde.gcd_mul, hNd.gcd_mul_right_cancel, hMe.gcd_mul_left_cancel]
  have hgg : (Nat.gcd (m / d) d).Coprime (Nat.gcd (n / e) e) :=
    (hmn.coprime_dvd_left ((Nat.gcd_dvd_right _ _).trans hd)).coprime_dvd_right
      ((Nat.gcd_dvd_right _ _).trans he)
  unfold gcdTotientTerm
  rw [← Nat.div_mul_div_comm hd he, hgcd,
    ← Nat.div_mul_div_comm (Nat.gcd_dvd_right (m / d) d)
      (Nat.gcd_dvd_right (n / e) e), Nat.totient_mul hgg]
  ring

private theorem sum_gcdTotientTerm_mul {m n : ℕ} (hmn : m.Coprime n) :
    (∑ d ∈ (m * n).divisors, gcdTotientTerm (m * n) d) =
      (∑ d ∈ m.divisors, gcdTotientTerm m d) * ∑ e ∈ n.divisors, gcdTotientTerm n e := by
  classical
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image hmn.mul_injOn_divisors,
    Finset.sum_product, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ Finset.sum_congr rfl fun e he ↦ ?_
  exact gcdTotientTerm_mul_of_coprime hmn (Nat.dvd_of_mem_divisors hd) (Nat.dvd_of_mem_divisors he)

private theorem gcdTotientTerm_pow (p i j : ℕ) :
    gcdTotientTerm (p ^ (i + (j + 1))) (p ^ i) = (p ^ i).totient := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · cases i <;> simp [gcdTotientTerm]
  rw [gcdTotientTerm, Nat.pow_div (Nat.le_add_right i (j + 1)) hp, Nat.add_sub_cancel_left]
  by_cases h : j + 1 ≤ i
  · rw [Nat.gcd_eq_left_iff_dvd.mpr (Nat.pow_dvd_pow p h), Nat.pow_div h hp,
      Nat.totient_pow_succ, ← mul_assoc, ← pow_add]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [Nat.totient_pow_succ]
    congr 2
    omega
  · rw [Nat.gcd_eq_right_iff_dvd.mpr (Nat.pow_dvd_pow p (by omega)),
      Nat.div_self (pow_pos hp _), one_mul]

private theorem gcdTotientTerm_self (n : ℕ) : gcdTotientTerm n n = n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [gcdTotientTerm]
  · simp [gcdTotientTerm, Nat.div_self (Nat.pos_of_ne_zero hn)]

private theorem sum_gcdTotientTerm_prime_pow {p e : ℕ}
    (hp : p.Prime) (he : 0 < e) :
    (∑ d ∈ (p ^ e).divisors, gcdTotientTerm (p ^ e) d) = p ^ e + p ^ (e - 1) := by
  rw [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ]
  have hsum :
      (∑ i ∈ Finset.range e, gcdTotientTerm (p ^ e) (p ^ i)) =
        p ^ (e - 1) := by
    calc
      _ = ∑ i ∈ Finset.range e, (p ^ i).totient := by
        apply Finset.sum_congr rfl
        intro i hi
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.mp hi)
        rw [hj, Nat.add_assoc, gcdTotientTerm_pow]
      _ = ∑ d ∈ (p ^ (e - 1)).divisors, d.totient := by
        rw [Nat.sum_divisors_prime_pow hp]
        congr 2
        omega
      _ = p ^ (e - 1) := Nat.sum_totient _
  rw [hsum, gcdTotientTerm_self, add_comm]

/-- Dedekind's ψ is the divisor sum of the totient of each factor-pair gcd, weighted by
the quotient of the divisor by that gcd. -/
theorem dedekindPsi_eq_sum_gcd_totient (n : ℕ) :
    dedekindPsi n =
      ((∑ d ∈ n.divisors, d / Nat.gcd (n / d) d * (Nat.gcd (n / d) d).totient : ℕ) : ℤ) := by
  suffices h : dedekindPsi n = ((∑ d ∈ n.divisors, gcdTotientTerm n d : ℕ) : ℤ) by
    simpa only [gcdTotientTerm] using h
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    rw [sum_gcdTotientTerm_prime_pow hp hk, dedekindPsi_apply_prime_pow hp hk.ne']
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simp [pow_succ, mul_add]
  | zero => simp
  | one => simp [gcdTotientTerm]
  | coprime a b _ _ hab ha hb =>
    rw [sum_gcdTotientTerm_mul hab, Nat.cast_mul,
      isMultiplicative_dedekindPsi.map_mul_of_coprime hab, ha, hb]

end ArithmeticFunction
