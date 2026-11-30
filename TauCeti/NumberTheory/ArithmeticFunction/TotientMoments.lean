/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.NumberTheory.SumPrimeReciprocals
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds
import TauCeti.NumberTheory.ArithmeticFunction.JordanTotient
import TauCeti.NumberTheory.ArithmeticFunction.Misc
import TauCeti.NumberTheory.ArithmeticFunction.Moebius
import TauCeti.NumberTheory.EulerProduct.Squarefree

/-!
# Divisor moments over reciprocal totients

For every fixed `j ≥ 0` there is a constant `C_j > 0` such that, for every real `Q ≥ 1`, the sum
`∑_{1 ≤ q ≤ Q} τ(q) ^ j / φ(q)` of the `j`-th power of the number-of-divisors function against
the reciprocal of Euler's totient is at most `C_j (1 + log Q) ^ (2 ^ j)`. Since every term is
nonnegative, the same bound, with the same constant, holds for the sum restricted to the `q`
coprime to any fixed `s`. Sieve estimates use this to bound sums over moduli `q` weighted by
powers of `τ(q)`, such as the remainder terms summed over the moduli of a sieve, uniformly in a
coprimality restriction on `q`.

The proof has two parts.

* The sum `∑_{l ≤ N} τ(l) ^ j / l` is at most `H_N ^ (2 ^ j)`, with `H_N` the harmonic number
  (`ArithmeticFunction.sum_Ioc_card_divisors_pow_div_le_harmonic_pow`, in
  `TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds`).
* Writing `q / φ(q) = ∑_{d ∈ q.divisors} μ(d)² / φ(d)`
  (`Nat.div_totient_eq_sum_divisors_moebius_sq_div_totient`) and `q = d l`, the weighted
  convolution identity `ArithmeticFunction.sum_Ioc_mul_smul_eq_sum_sum` reindexes the sum over `q`
  as a double sum over `d` and `l`. Since `τ(d l) ^ j / (d l) ≤ (τ(d) ^ j / d) (τ(l) ^ j / l)`
  (`Nat.card_divisors_pow_div_mul_le`), the sum against `1 / φ(q)` is at most
  `K_j ∑_{l ≤ N} τ(l) ^ j / l` with `K_j = ∑_d μ(d)² τ(d) ^ j / (d φ(d))`.

The series `K_j` converges: its terms are nonnegative, multiplicative, zero at the prime powers
`p ^ k` with `k ≥ 2`, and equal to `2 ^ j / (p (p - 1)) ≤ 2 ^ (j + 1) / p ^ 2` at a prime `p`, so
`TauCeti.summable_of_summable_primes_of_squarefree` reduces the convergence to that of
`∑_p 1 / p ^ 2`.

## Main results

* `TauCeti.summable_moebius_sq_mul_card_divisors_pow_div_mul_totient`: the series `K_j` converges.
* `TauCeti.sum_Ioc_card_divisors_pow_div_totient_le_tsum_mul_sum`:
  `∑_{q ≤ N} τ(q) ^ j / φ(q) ≤ K_j ∑_{l ≤ N} τ(l) ^ j / l`.
* `TauCeti.sum_Ioc_card_divisors_pow_div_totient_le`:
  `∑_{q ≤ N} τ(q) ^ j / φ(q) ≤ K_j H_N ^ (2 ^ j)`.
* `TauCeti.exists_sum_Ioc_filter_coprime_card_divisors_pow_div_totient_le_mul_one_add_log_pow`:
  the bound `C (1 + log Q) ^ (2 ^ j)` with a real cutoff `Q ≥ 1`, for the sum over all `q ≤ Q` and
  for the sum over the `q ≤ Q` coprime to `s`, with one constant `C`.

## References

* K. S. Kedlaya, *Notes on analytic number theory*, Chapter 18, §18.1: the proof of Theorem 18.3
  uses the case `j = 1`.
-/

public section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta ArithmeticFunction.sigma

namespace TauCeti

/-- The arithmetic function `n ↦ τ(n) ^ j / n`. -/
private noncomputable def divisorPowDiv (j : ℕ) : ArithmeticFunction ℝ :=
  (((σ 0 : ArithmeticFunction ℕ) : ArithmeticFunction ℝ).ppow j).pdiv ↑ArithmeticFunction.id

private theorem divisorPowDiv_apply (j n : ℕ) :
    divisorPowDiv j n = (#n.divisors : ℝ) ^ j / n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [ArithmeticFunction.map_zero, Nat.cast_zero, div_zero]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [divisorPowDiv, pdiv_apply, ppow_zero, natCoe_apply, zeta_apply_ne hn, natCoe_apply,
      id_apply, pow_zero, Nat.cast_one]
  · rw [divisorPowDiv, pdiv_apply, ppow_apply hj, natCoe_apply, natCoe_apply, sigma_zero_apply,
      id_apply]

private theorem isMultiplicative_divisorPowDiv (j : ℕ) : (divisorPowDiv j).IsMultiplicative :=
  isMultiplicative_sigma.natCast.ppow.pdiv isMultiplicative_id.natCast

private theorem divisorPowDiv_nonneg (j n : ℕ) : 0 ≤ divisorPowDiv j n := by
  rw [divisorPowDiv_apply]
  positivity

/-- `τ(d l) ^ j / (d l) ≤ (τ(d) ^ j / d) (τ(l) ^ j / l)`, for all `d` and `l`. -/
private theorem divisorPowDiv_mul_le (j d l : ℕ) :
    divisorPowDiv j (d * l) ≤ divisorPowDiv j d * divisorPowDiv j l := by
  simpa only [divisorPowDiv_apply] using Nat.card_divisors_pow_div_mul_le (K := ℝ) j d l

/-- The arithmetic function `d ↦ μ(d)² / φ(d)`, with the totient bundled as
`ArithmeticFunction.jordanTotient 1`. -/
private noncomputable def moebiusSqDivTotient : ArithmeticFunction ℝ :=
  (((μ : ArithmeticFunction ℤ) : ArithmeticFunction ℝ).ppow 2).pdiv ↑(jordanTotient 1)

private theorem moebiusSqDivTotient_apply (d : ℕ) :
    moebiusSqDivTotient d = (μ d : ℝ) ^ 2 / d.totient := by
  rw [moebiusSqDivTotient, pdiv_apply, ppow_apply two_pos, intCoe_apply, intCoe_apply,
    jordanTotient_one_apply, Int.cast_natCast]

private theorem isMultiplicative_moebiusSqDivTotient : moebiusSqDivTotient.IsMultiplicative :=
  isMultiplicative_moebius.intCast.ppow.pdiv (isMultiplicative_jordanTotient 1).intCast

private theorem moebiusSqDivTotient_nonneg (d : ℕ) : 0 ≤ moebiusSqDivTotient d := by
  rw [moebiusSqDivTotient_apply]
  positivity

/-- `μ(p ^ k)² / φ(p ^ k) = 0` for a prime `p` and `k ≥ 2`. -/
private theorem moebiusSqDivTotient_apply_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    moebiusSqDivTotient (p ^ k) = 0 := by
  rw [moebiusSqDivTotient_apply, moebius_sq_apply_prime_pow hp, ite_eq_right (by omega), zero_div]

/-- The weight `μ(d)² τ(d) ^ j / (d φ(d))` as a product of the two auxiliary functions. -/
private theorem moebiusSqDivTotient_mul_divisorPowDiv (j d : ℕ) :
    moebiusSqDivTotient d * divisorPowDiv j d =
      (μ d : ℝ) ^ 2 * (#d.divisors : ℝ) ^ j / (d * d.totient) := by
  rw [moebiusSqDivTotient_apply, divisorPowDiv_apply, div_mul_div_comm, mul_comm (d : ℝ)]

/-- For every `j`, the series `∑_d μ(d)² τ(d) ^ j / (d φ(d))` over the natural numbers `d`
converges, where `τ(d)` is the number of divisors of `d`. The term at `d = 0` is `0`. -/
theorem summable_moebius_sq_mul_card_divisors_pow_div_mul_totient (j : ℕ) :
    Summable fun d : ℕ ↦ (μ d : ℝ) ^ 2 * (#d.divisors : ℝ) ^ j / (d * d.totient) := by
  have hmul : (moebiusSqDivTotient.pmul (divisorPowDiv j)).IsMultiplicative :=
    isMultiplicative_moebiusSqDivTotient.pmul (isMultiplicative_divisorPowDiv j)
  simp_rw [← moebiusSqDivTotient_mul_divisorPowDiv]
  refine summable_of_summable_primes_of_squarefree
    (fun n ↦ mul_nonneg (moebiusSqDivTotient_nonneg n) (divisorPowDiv_nonneg j n)) ?_ ?_ ?_ ?_
  · simpa only [pmul_apply] using hmul.map_one
  · intro m n hmn
    simpa only [pmul_apply] using hmul.map_mul_of_coprime hmn
  · intro p k hp hk
    rw [moebiusSqDivTotient_apply_prime_pow hp hk, zero_mul]
  · -- At a prime `p` the term is `2 ^ j / (p (p - 1)) ≤ 2 ^ (j + 1) / p ^ 2`.
    have hsum : Summable fun p : Nat.Primes ↦ (2 : ℝ) ^ (j + 1) * ((p : ℕ) : ℝ) ^ (-2 : ℝ) :=
      (Nat.Primes.summable_rpow.2 (by norm_num)).mul_left _
    refine hsum.of_nonneg_of_le (fun p ↦ mul_nonneg (moebiusSqDivTotient_nonneg p)
      (divisorPowDiv_nonneg j p)) fun p ↦ ?_
    have hp := p.prop
    have hp2 : (2 : ℝ) ≤ (p : ℕ) := mod_cast hp.two_le
    have hval : moebiusSqDivTotient p * divisorPowDiv j p =
        (2 : ℝ) ^ j / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1)) := by
      rw [moebiusSqDivTotient_mul_divisorPowDiv, moebius_apply_prime hp, Nat.totient_prime hp,
        hp.divisors, card_pair hp.one_lt.ne, Nat.cast_pred hp.pos]
      norm_num
    rw [hval, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two]
    calc (2 : ℝ) ^ j / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1))
        ≤ (2 : ℝ) ^ j / (((p : ℕ) : ℝ) ^ 2 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      _ = (2 : ℝ) ^ (j + 1) * (((p : ℕ) : ℝ) ^ 2)⁻¹ := by
          rw [div_div_eq_mul_div, div_eq_mul_inv, pow_succ (2 : ℝ) j]

/-- For all `j` and `N`, `∑_{1 ≤ q ≤ N} τ(q) ^ j / φ(q) ≤ K_j ∑_{1 ≤ l ≤ N} τ(l) ^ j / l`, where
`τ` is the number of divisors and `K_j = ∑_d μ(d)² τ(d) ^ j / (d φ(d))` is a convergent series
depending only on `j`
(`TauCeti.summable_moebius_sq_mul_card_divisors_pow_div_mul_totient`). -/
theorem sum_Ioc_card_divisors_pow_div_totient_le_tsum_mul_sum (j N : ℕ) :
    ∑ q ∈ Ioc 0 N, (#q.divisors : ℝ) ^ j / q.totient ≤
      (∑' d : ℕ, (μ d : ℝ) ^ 2 * (#d.divisors : ℝ) ^ j / (d * d.totient)) *
        ∑ l ∈ Ioc 0 N, (#l.divisors : ℝ) ^ j / l := by
  have hK := summable_moebius_sq_mul_card_divisors_pow_div_mul_totient j
  have hw (d : ℕ) : 0 ≤ (μ d : ℝ) ^ 2 * (#d.divisors : ℝ) ^ j / (d * d.totient) := by
    positivity
  calc ∑ q ∈ Ioc 0 N, (#q.divisors : ℝ) ^ j / q.totient
      = ∑ q ∈ Ioc 0 N, (moebiusSqDivTotient * (ζ : ArithmeticFunction ℝ)) q •
          divisorPowDiv j q := sum_congr rfl fun q hq ↦ by
        have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (mem_Ioc.1 hq).1.ne'
        rw [coe_mul_zeta_apply, smul_eq_mul, divisorPowDiv_apply]
        simp only [moebiusSqDivTotient_apply]
        rw [← Nat.div_totient_eq_sum_divisors_moebius_sq_div_totient (K := ℝ) q,
          div_mul_div_comm, mul_comm, mul_div_mul_right _ _ hq0]
    _ = ∑ d ∈ Ioc 0 N, moebiusSqDivTotient d • ∑ l ∈ Ioc 0 (N / d),
          ((ζ : ArithmeticFunction ℝ) l) • divisorPowDiv j (d * l) :=
        sum_Ioc_mul_smul_eq_sum_sum _ _ _ N
    _ ≤ ∑ d ∈ Ioc 0 N, (moebiusSqDivTotient d * divisorPowDiv j d) *
          ∑ l ∈ Ioc 0 N, divisorPowDiv j l := sum_le_sum fun d _ ↦ by
        rw [smul_eq_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (moebiusSqDivTotient_nonneg d)
        rw [mul_sum]
        calc ∑ l ∈ Ioc 0 (N / d), ((ζ : ArithmeticFunction ℝ) l) • divisorPowDiv j (d * l)
            ≤ ∑ l ∈ Ioc 0 (N / d), divisorPowDiv j d * divisorPowDiv j l :=
              sum_le_sum fun l hl ↦ by
                rw [natCoe_apply, zeta_apply_ne (mem_Ioc.1 hl).1.ne', Nat.cast_one, one_smul]
                exact divisorPowDiv_mul_le j d l
          _ ≤ ∑ l ∈ Ioc 0 N, divisorPowDiv j d * divisorPowDiv j l :=
              sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (Nat.div_le_self N d))
                fun l _ _ ↦ mul_nonneg (divisorPowDiv_nonneg j d) (divisorPowDiv_nonneg j l)
    _ = (∑ d ∈ Ioc 0 N, (μ d : ℝ) ^ 2 * (#d.divisors : ℝ) ^ j / (d * d.totient)) *
          ∑ l ∈ Ioc 0 N, (#l.divisors : ℝ) ^ j / l := by
        simp_rw [sum_mul, moebiusSqDivTotient_mul_divisorPowDiv, divisorPowDiv_apply]
    _ ≤ (∑' d : ℕ, (μ d : ℝ) ^ 2 * (#d.divisors : ℝ) ^ j / (d * d.totient)) *
          ∑ l ∈ Ioc 0 N, (#l.divisors : ℝ) ^ j / l :=
        mul_le_mul_of_nonneg_right (hK.sum_le_tsum _ fun d _ ↦ hw d)
          (sum_nonneg fun l _ ↦ by positivity)

/-- **Divisor moments over reciprocal totients.** For all `j` and `N`,
`∑_{1 ≤ q ≤ N} τ(q) ^ j / φ(q) ≤ K_j H_N ^ (2 ^ j)`, where `τ` is the number of divisors, `H_N` is
the harmonic number and `K_j = ∑_d μ(d)² τ(d) ^ j / (d φ(d))` is a convergent series depending
only on `j` (`TauCeti.summable_moebius_sq_mul_card_divisors_pow_div_mul_totient`). -/
theorem sum_Ioc_card_divisors_pow_div_totient_le (j N : ℕ) :
    ∑ q ∈ Ioc 0 N, (#q.divisors : ℝ) ^ j / q.totient ≤
      (∑' d : ℕ, (μ d : ℝ) ^ 2 * (#d.divisors : ℝ) ^ j / (d * d.totient)) *
        (harmonic N : ℝ) ^ 2 ^ j :=
  (sum_Ioc_card_divisors_pow_div_totient_le_tsum_mul_sum j N).trans
    (mul_le_mul_of_nonneg_left (sum_Ioc_card_divisors_pow_div_le_harmonic_pow j N)
      (tsum_nonneg fun d ↦ by positivity))

/-- **Divisor moments over reciprocal totients, with a real cutoff.** For every `j` there is a
constant `C > 0` such that, for every real `Q ≥ 1`,
`∑_{1 ≤ q ≤ Q} τ(q) ^ j / φ(q) ≤ C (1 + log Q) ^ (2 ^ j)`, and the sum restricted to the `q`
coprime to `s` satisfies the same bound for every `s`. Here `τ` is the number of divisors. -/
theorem exists_sum_Ioc_filter_coprime_card_divisors_pow_div_totient_le_mul_one_add_log_pow
    (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℝ, 1 ≤ Q →
      ∑ q ∈ Ioc 0 ⌊Q⌋₊, (#q.divisors : ℝ) ^ j / q.totient ≤ C * (1 + Real.log Q) ^ 2 ^ j ∧
      ∀ s : ℕ, ∑ q ∈ Ioc 0 ⌊Q⌋₊ with q.Coprime s, (#q.divisors : ℝ) ^ j / q.totient ≤
        C * (1 + Real.log Q) ^ 2 ^ j := by
  have hK := summable_moebius_sq_mul_card_divisors_pow_div_mul_totient j
  have hw (d : ℕ) : 0 ≤ (μ d : ℝ) ^ 2 * (#d.divisors : ℝ) ^ j / (d * d.totient) := by
    positivity
  -- The term of the series at `d = 1` is `1`, so the constant `K_j` is at least `1`.
  have hC : (1 : ℝ) ≤ ∑' d : ℕ, (μ d : ℝ) ^ 2 * (#d.divisors : ℝ) ^ j / (d * d.totient) := by
    refine le_trans (le_of_eq ?_) (hK.le_tsum 1 fun d _ ↦ hw d)
    simp
  refine ⟨_, zero_lt_one.trans_le hC, fun Q hQ ↦ ?_⟩
  have hall : ∑ q ∈ Ioc 0 ⌊Q⌋₊, (#q.divisors : ℝ) ^ j / q.totient ≤
      (∑' d : ℕ, (μ d : ℝ) ^ 2 * (#d.divisors : ℝ) ^ j / (d * d.totient)) *
        (1 + Real.log Q) ^ 2 ^ j :=
    (sum_Ioc_card_divisors_pow_div_totient_le_tsum_mul_sum j ⌊Q⌋₊).trans
      (mul_le_mul_of_nonneg_left (sum_Ioc_card_divisors_pow_div_le_one_add_log_pow j hQ)
        (tsum_nonneg hw))
  exact ⟨hall, fun s ↦ (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun q _ _ ↦ by positivity).trans hall⟩

/-! ### Examples -/

/-- At `Q = 2` the sums for `j = 0`, `1` and `2` are `1 + 1 = 2`, `1 + 2 = 3` and `1 + 4 = 5`. -/
example : ∑ q ∈ Ioc 0 2, (#q.divisors : ℝ) ^ 0 / q.totient = 2 ∧
    ∑ q ∈ Ioc 0 2, (#q.divisors : ℝ) ^ 1 / q.totient = 3 ∧
    ∑ q ∈ Ioc 0 2, (#q.divisors : ℝ) ^ 2 / q.totient = 5 := by
  have hIoc : Ioc 0 2 = {1, 2} := by decide
  have hτ : #(Nat.divisors 2) = 2 := by decide
  rw [hIoc, sum_pair (by decide), sum_pair (by decide), sum_pair (by decide), hτ]
  norm_num

/-- At `Q = 3` and `j = 1` the sum is `1 + 2 + 1 = 4`, and its part over the `q` coprime to `2`
is `1 + 1 = 2`. -/
example : ∑ q ∈ Ioc 0 3, (#q.divisors : ℝ) ^ 1 / q.totient = 4 ∧
    ∑ q ∈ Ioc 0 3 with q.Coprime 2, (#q.divisors : ℝ) ^ 1 / q.totient = 2 := by
  have hIoc : Ioc 0 3 = {1, 2, 3} := by decide
  have hfilter : (Ioc 0 3).filter (·.Coprime 2) = {1, 3} := by decide
  have hτ₂ : #(Nat.divisors 2) = 2 := by decide
  have hτ₃ : #(Nat.divisors 3) = 2 := by decide
  have hφ₃ : Nat.totient 3 = 2 := by decide
  rw [hfilter, hIoc, sum_pair (by decide), sum_insert (by decide), sum_pair (by decide), hτ₂,
    hτ₃, hφ₃]
  norm_num

end TauCeti
