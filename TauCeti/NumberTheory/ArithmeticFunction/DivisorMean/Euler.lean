/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticFunction.DivisorMean.Powers
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A harmonic upper bound for multiplicative weights

Use one factorial to majorize the harmonic partial sum by a finite product.
The higher prime powers are uniformly controlled by a summable series.
-/

open Finset Real
open ArithmeticFunction
open scoped ArithmeticFunction.zeta

public section
namespace ArithmeticFunction.DivisorMean

/-- The uniform constant for higher powers at a single prime. -/
@[expose] noncomputable def tailConstant (k : ℕ) : ℝ := ∑' a, majorant k a

theorem tailConstant_nonneg (k : ℕ) : 0 ≤ tailConstant k :=
  tsum_nonneg (majorant_nonneg k)

private noncomputable abbrev harmonic (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  f.pdiv (ArithmeticFunction.id : ArithmeticFunction ℝ)

private theorem higher_power {f : ArithmeticFunction ℝ} {k p : ℕ} (hc : Controlled f k)
    (hp : Nat.Prime p) (a : ℕ) :
    harmonic f (p ^ (a + 2)) ≤ majorant k a / (p : ℝ) ^ 2 := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p : ℝ) := by linarith
  have hh := hc p hp (a + 2) (by omega)
  push_cast at hh
  have ht : f (p ^ (a + 2)) ≤ ((a : ℝ) + 3) ^ (k + 1) := by
    refine hh.trans ?_
    rw [add_assoc, show (2 : ℝ) + 1 = 3 by norm_num]
    exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg (α := ℝ) a)]) (by omega)
  simp only [harmonic, pdiv_apply, natCoe_apply, id_apply, Nat.cast_pow, majorant]
  rw [pow_add (p : ℝ), ← div_div, div_pow, one_pow, ← mul_div_assoc, mul_one]
  gcongr

private theorem local_bound {f : ArithmeticFunction ℝ} {k p : ℕ} (hc : Controlled f k)
    (hm : f.IsMultiplicative) (hf : ∀ n, 0 ≤ f n) (hp : Nat.Prime p) (n : ℕ) :
    (harmonic f * ζ) (p ^ n) ≤ 1 + f p / p + tailConstant k / (p : ℝ) ^ 2 := by
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  cases n with
  | zero =>
    have h₁ := div_nonneg (hf p) (Nat.cast_nonneg (α := ℝ) p)
    have h₂ := div_nonneg (tailConstant_nonneg k) (sq_nonneg (p : ℝ))
    simp only [zero_add, sum_range_one, pow_zero, harmonic, pdiv_apply, natCoe_apply,
      id_apply, hm.map_one,
      Nat.cast_one, div_one]
    linarith
  | succ n =>
    rw [sum_range_succ', sum_range_succ']
    have ht : ∑ i ∈ range n, harmonic f (p ^ (i + 2)) ≤ tailConstant k / (p : ℝ) ^ 2 := by
      refine (sum_le_sum fun i _ ↦ higher_power hc hp i).trans ?_
      simp only [div_eq_mul_inv, ← sum_mul]
      exact mul_le_mul_of_nonneg_right
        ((majorant_summable k).sum_le_tsum _ (fun i _ ↦ majorant_nonneg k i)) (by positivity)
    have h₀ : harmonic f (p ^ 0) = 1 := by simp [harmonic, hm.map_one]
    have h₁ : harmonic f (p ^ (0 + 1)) = f p / p := by simp [harmonic]
    rw [h₀, h₁]
    linarith

private theorem factorial_primes (N : ℕ) : N.factorial.primeFactors = Nat.primesLE N := by
  ext p
  rw [Nat.mem_primeFactors, Nat.mem_primesLE]
  exact ⟨fun ⟨hp, hd, _⟩ ↦ ⟨hp.dvd_factorial.mp hd, hp⟩,
    fun ⟨h, hp⟩ ↦ ⟨hp, hp.dvd_factorial.mpr h, Nat.factorial_ne_zero _⟩⟩

/-- Harmonic partial sums are bounded by the local Euler factors, including
the contributions of powers above the first. -/
theorem harmonic_bound {f : ArithmeticFunction ℝ} {k : ℕ} (hc : Controlled f k)
    (hm : f.IsMultiplicative) (hf : ∀ n, 0 ≤ f n) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, f n / n) ≤
      ∏ p ∈ Nat.primesLE N, (1 + f p / p + tailConstant k / (p : ℝ) ^ 2) := by
  have hp := (hm.pdiv isMultiplicative_id.natCast).mul isMultiplicative_zeta.natCast
  have hs : Ioc 0 N ⊆ N.factorial.divisors := by
    intro n hn
    obtain ⟨hn, hnN⟩ := mem_Ioc.mp hn
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial hn hnN, Nat.factorial_ne_zero _⟩
  have hh (n : ℕ) : 0 ≤ harmonic f n := div_nonneg (hf n) (Nat.cast_nonneg n)
  change (∑ n ∈ Ioc 0 N, harmonic f n) ≤ _
  refine (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ ↦ hh i)).trans ?_
  rw [← coe_mul_zeta_apply, hp.multiplicative_factorization _ (Nat.factorial_ne_zero _),
    Finsupp.prod, Nat.support_factorization, factorial_primes]
  refine prod_le_prod₀ (fun p _ ↦ ?_) fun p h ↦ local_bound hc hm hf (Nat.prime_of_mem_primesLE h) _
  rw [coe_mul_zeta_apply]
  exact sum_nonneg fun i _ ↦ hh i

/-- A uniform upper bound for the exponential correction from higher powers. -/
@[expose] noncomputable def eulerError (k : ℕ) : ℝ :=
  tailConstant k * ∑' n : ℕ, 1 / (n : ℝ) ^ 2

theorem harmonic_exp {f : ArithmeticFunction ℝ} {k : ℕ} (hc : Controlled f k)
    (hm : f.IsMultiplicative) (hf : ∀ n, 0 ≤ f n) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, f n / n) ≤
      Real.exp ((∑ p ∈ Nat.primesLE N, f p / p) + eulerError k) := by
  refine (harmonic_bound hc hm hf N).trans ?_
  have ht := tailConstant_nonneg k
  calc
    _ ≤ ∏ p ∈ Nat.primesLE N, Real.exp (f p / p + tailConstant k / (p : ℝ) ^ 2) := by
      refine prod_le_prod₀ (fun p _ ↦ by have := hf p; positivity) fun p _ ↦ ?_
      linarith only [Real.add_one_le_exp (f p / p + tailConstant k / (p : ℝ) ^ 2)]
    _ ≤ _ := by
      rw [← Real.exp_sum, sum_add_distrib, Real.exp_le_exp]
      apply add_le_add_right
      have hh := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
      have hs := hh.sum_le_tsum (Nat.primesLE N) (fun n _ ↦ by positivity)
      simpa only [eulerError, mul_sum, ← mul_div_assoc, mul_one] using
        mul_le_mul_of_nonneg_left hs ht

end ArithmeticFunction.DivisorMean
