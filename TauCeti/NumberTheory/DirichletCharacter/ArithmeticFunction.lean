/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
public import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.ArithmeticFunction.Misc
import TauCeti.NumberTheory.ArithmeticFunction.Moebius.Basic

/-!
# Arithmetic functions of Dirichlet characters

The product of characters of different levels is taken at their least common multiple. On
natural numbers it is the pointwise product, including at primes dividing either level.
These comparisons allow products of Dirichlet L-functions to be handled on their actual
coefficient functions. A character's arithmetic function is completely multiplicative.
The finite harmonic form of the twisted von Mangoldt convolution expresses the sum of
`χ(n) log(n) / n` in terms of sums of `χ(n) / n`. The coefficients `χ(n) μ(n)` of the
Möbius twist are bounded in norm by one.
The twisted von Mangoldt coefficients of a character and of its primitive character differ
only at the multiples of the prime factors of the level
(`primitiveCharacter_mul_vonMangoldt_sub_mul_vonMangoldt`).
-/

public section

namespace DirichletCharacter

open ArithmeticFunction Finset
open scoped LSeries.notation ArithmeticFunction.Moebius

section CommMonoidWithZero

variable {R : Type*} [CommMonoidWithZero R] {M N : ℕ}

/-- At a power of a nonzero natural number, a character's arithmetic function is the
corresponding power of its character value. -/
theorem toArithmeticFunction_apply_pow (χ : DirichletCharacter R M)
    {n : ℕ} (hn : n ≠ 0) (k : ℕ) : toArithmeticFunction (χ ·) (n ^ k) = χ n ^ k := by
  rw [← χ.apply_eq_toArithmeticFunction_apply (pow_ne_zero _ hn), Nat.cast_pow, map_pow]

/-- Passing from characters to arithmetic functions sends the product at the least common
multiple of their levels to pointwise multiplication. -/
theorem toArithmeticFunction_mul (χ : DirichletCharacter R M) (ψ : DirichletCharacter R N) :
    toArithmeticFunction (χ.mul ψ ·) =
      (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)) := by
  ext n
  rw [ArithmeticFunction.pmul_apply]
  by_cases hn : n = 0
  · simp [hn]
  · rw [← (χ.mul ψ).apply_eq_toArithmeticFunction_apply hn,
      ← χ.apply_eq_toArithmeticFunction_apply hn,
      ← ψ.apply_eq_toArithmeticFunction_apply hn, mul_natCast]

/-- The arithmetic function of a Dirichlet character is completely multiplicative. -/
theorem isCompletelyMultiplicative_toArithmeticFunction (χ : DirichletCharacter R N) :
    (toArithmeticFunction (χ ·)).IsCompletelyMultiplicative := by
  refine .of_ne_zero (isMultiplicative_toArithmeticFunction χ).map_one fun hm hn ↦ ?_
  simp only [← χ.apply_eq_toArithmeticFunction_apply (mul_ne_zero hm hn),
    ← χ.apply_eq_toArithmeticFunction_apply hm, ← χ.apply_eq_toArithmeticFunction_apply hn,
    Nat.cast_mul, map_mul]

end CommMonoidWithZero

/-- The coefficients of the Möbius-twisted Dirichlet character have norm at most one. -/
theorem norm_mul_moebius_le_one {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) :
    ‖χ n * (μ n : ℂ)‖ ≤ 1 :=
  (ArithmeticFunction.norm_mul_moebius_le n (χ n)).trans (χ.norm_le_one n)

/-- The twisted von Mangoldt coefficients of a character `χ` modulo `N` and of its primitive
character `χ°` differ only at multiples of prime factors of `N`: `χ°(n) Λ(n) - χ(n) Λ(n)` is the
sum, over `p ∈ N.primeFactors`, of `χ°(n) Λ(n)` if `p ∣ n` and `0` otherwise. At level `N = 0`
both sides vanish. -/
theorem primitiveCharacter_mul_vonMangoldt_sub_mul_vonMangoldt {N : ℕ}
    (χ : DirichletCharacter ℂ N) (n : ℕ) :
    χ.primitiveCharacter n * (Λ n : ℂ) - χ n * (Λ n : ℂ) =
      ∑ p ∈ N.primeFactors, if p ∣ n then χ.primitiveCharacter n * (Λ n : ℂ) else 0 := by
  have hχ : χ n = if n.Coprime N then χ.primitiveCharacter n else 0 := by
    have h := changeLevel_natCast χ.conductor_dvd_level χ.primitiveCharacter n
    rwa [χ.changeLevel_primitiveCharacter] at h
  by_cases hΛ : Λ n = 0
  · simp [hΛ]
  obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp hΛ)
  have hdvd (p : ℕ) (hp : p ∈ N.primeFactors) : p ∣ q ^ k ↔ p = q :=
    ⟨fun h ↦ (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) hq).mp
      ((Nat.prime_of_mem_primeFactors hp).dvd_of_dvd_pow h), fun h ↦ h ▸ dvd_pow_self q hk.ne'⟩
  have hcop : (q ^ k).Coprime N ↔ ¬q ∣ N := by
    rw [Nat.coprime_pow_left_iff hk, hq.coprime_iff_not_dvd]
  rw [sum_congr rfl fun p hp ↦ if_congr (hdvd p hp) rfl rfl, sum_ite_eq', hχ]
  by_cases hqN : q ∣ N
  · by_cases hN : N = 0
    · -- at level `0` the conductor is `0`, and `q ^ k` is not a unit of `ZMod 0 = ℤ`
      have hu : ¬IsUnit ((q ^ k : ℕ) : ZMod χ.conductor) := by
        rw [ZMod.isUnit_iff_coprime, conductor_eq_zero_iff_level_eq_zero.mpr hN,
          Nat.coprime_zero_right]
        exact (Nat.one_lt_pow hk.ne' hq.one_lt).ne'
      rw [χ.primitiveCharacter.map_nonunit hu]
      simp
    · have hm : q ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqN, hN⟩
      simp [hcop.not_left.mpr hqN, hm]
  · have hm : q ∉ N.primeFactors := fun hm ↦ hqN (Nat.dvd_of_mem_primeFactors hm)
    rw [ite_eq_left (hcop.mpr hqN), sub_self]
    simp [hm]

/-- On `Re s > 1`, a character's arithmetic function has an absolutely convergent
Dirichlet series with sum equal to its continued L-function. -/
theorem LSeriesHasSum_toArithmeticFunction {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (toArithmeticFunction (χ ·)) s (χ.LFunction s) := by
  rw [χ.LFunction_eq_LSeries hs]
  exact (LSeriesHasSum_congr s _ χ.apply_eq_toArithmeticFunction_apply).mp
    (ZMod.LSeriesSummable_of_one_lt_re χ hs).LSeriesHasSum

/-- The finite harmonic form of the twisted von Mangoldt convolution identity. -/
theorem sum_mul_log_div_eq_sum_mul_vonMangoldt_div_mul_sum_div {N : ℕ}
    (χ : DirichletCharacter ℂ N) (m : ℕ) :
    ∑ n ∈ Ioc 0 m, χ n * (Real.log n : ℂ) / (n : ℂ) =
      ∑ d ∈ Ioc 0 m, (χ d * (Λ d : ℂ) / (d : ℂ)) *
        ∑ n ∈ Ioc 0 (m / d), χ n / (n : ℂ) := by
  have h := ArithmeticFunction.sum_Ioc_mul_smul_eq_sum_sum
    (toArithmeticFunction (↗χ * ↗Λ)) (toArithmeticFunction (↗χ))
    (fun n : ℕ ↦ (n : ℂ)⁻¹) m
  rw [← LSeries.convolution, χ.convolution_twist_vonMangoldt] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine sum_congr rfl fun n _ ↦ ?_
    simp [div_eq_mul_inv, smul_eq_mul, mul_assoc, mul_left_comm]
  · refine sum_congr rfl fun d hd ↦ ?_
    have hd₀ : d ≠ 0 := (mem_Ioc.mp hd).1.ne'
    simp only [smul_eq_mul, toArithmeticFunction, ArithmeticFunction.coe_mk,
      hd₀, ite_false, Pi.mul_apply, Finset.mul_sum]
    refine sum_congr rfl fun n hn ↦ ?_
    have hn₀ : n ≠ 0 := (mem_Ioc.mp hn).1.ne'
    simp [hn₀, Nat.cast_mul, div_eq_mul_inv]
    ring

end DirichletCharacter
