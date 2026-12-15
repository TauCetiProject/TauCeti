/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arend Mellendijk, OpenAI Codex
-/
module

public import TauCeti.NumberTheory.Divisors
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Factorization.Divisors
import Mathlib.NumberTheory.Chebyshev

/-!
# Finite Euler products

These identities evaluate finite divisor sums over powers of squarefree integers.
The geometric estimates bound them by the corresponding Euler factors.

The squarefree identities are adapted from Arend Mellendijk's PNT+ SelbergBounds.lean at revision
 e1ed50ef52b80922d0cf26293cdc74b84039b5d6, in
 https://github.com/TauCetiProject/PrimeNumberTheoremAnd.

`TauCeti.ArithmeticFunction.sum_prod_primeFactors_div_le_prod_primesLE` bounds a harmonic sum
with nonnegative prime weights by an Euler product over the primes up to the cutoff.
-/

public section

open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.zeta

namespace ArithmeticFunction

/-- The divisor sum of a multiplicative function over a power of a squarefree integer
factors into finite sums over the powers of its primes. -/
theorem IsMultiplicative.sum_divisors_pow_eq_prod_primeFactors
    {R : Type*} [CommSemiring R] {f : ArithmeticFunction R} (hf : f.IsMultiplicative)
    (d k : ℕ) (hd : Squarefree d) :
    ∑ m ∈ (d ^ k).divisors, f m =
      ∏ p ∈ d.primeFactors, ∑ i ∈ Finset.range (k + 1), f (p ^ i) := by
  have hmult : (f * (ζ : ArithmeticFunction R)).IsMultiplicative :=
    hf.mul isMultiplicative_zeta.natCast
  have hcop : (d.primeFactors : Set ℕ).Pairwise
      (fun p q ↦ (p ^ k).Coprime (q ^ k)) := by
    intro p hp q hq hpq
    exact Nat.Coprime.pow k k
      ((Nat.coprime_primes (prime_of_mem_primeFactors hp)
        (prime_of_mem_primeFactors hq)).mpr hpq)
  calc
    _ = (f * (ζ : ArithmeticFunction R)) (d ^ k) := coe_mul_zeta_apply.symm
    _ = (f * (ζ : ArithmeticFunction R)) (∏ p ∈ d.primeFactors, p ^ k) := by
      rw [Finset.prod_pow, Nat.prod_primeFactors_of_squarefree hd]
    _ = ∏ p ∈ d.primeFactors, (f * (ζ : ArithmeticFunction R)) (p ^ k) :=
      ArithmeticFunction.IsMultiplicative.map_prod _ hmult _ hcop
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow (prime_of_mem_primeFactors hp)]

end ArithmeticFunction

namespace MonoidHom

/-- A finite geometric product over the prime support of a squarefree integer. -/
theorem prod_sum_Icc_pow_eq_sum_divisors_pow_filter_dvd {R : Type*} [CommSemiring R]
    (F : ℕ →* R) (M d : ℕ) (hd : Squarefree d) :
    ∏ p ∈ d.primeFactors, ∑ j ∈ Icc 1 M, F (p ^ j) =
      ∑ m ∈ (d ^ M).divisors.filter (d ∣ ·), F m := by
  cases M with
  | zero =>
    by_cases hd1 : d = 1
    · simp [hd1]
    · have hne : d.primeFactors.Nonempty :=
        Nat.nonempty_primeFactors.mpr (by have := hd.ne_zero; omega)
      have hnot : ¬d ∣ 1 := by simpa only [Nat.dvd_one] using hd1
      simp only [pow_zero, Nat.divisors_one, Finset.filter_singleton]
      simp [hne.card_pos.ne', hnot]
  | succ k =>
      let f : ArithmeticFunction R := ⟨fun n ↦ if n = 0 then 0 else F n, by simp⟩
      have hf : f.IsMultiplicative := by
        refine ⟨by simp [f], ?_⟩
        intro m n _
        by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [f, hm, hn, map_mul]
      have hsum (n : ℕ) : ∑ m ∈ n.divisors, f m = ∑ m ∈ n.divisors, F m := by
        apply Finset.sum_congr rfl
        intro m hm
        simp [f, (Nat.pos_of_mem_divisors hm).ne']
      have hpowers (p : ℕ) (hp : p ∈ d.primeFactors) :
          ∑ j ∈ Icc 1 (k + 1), F (p ^ j) =
            F p * ∑ j ∈ Finset.range (k + 1), f (p ^ j) := by
        rw [Finset.mul_sum]
        have hshift := Finset.sum_Ico_add' (fun j ↦ F (p ^ j)) 0 (k + 1) 1
        rw [zero_add, Ico_zero_eq_range, Ico_add_one_right_eq_Icc] at hshift
        rw [← hshift]
        apply Finset.sum_congr rfl
        intro j _
        simp [pow_succ, map_mul, f, (prime_of_mem_primeFactors hp).ne_zero, mul_comm]
      calc
        _ = (∏ p ∈ d.primeFactors, F p) *
            ∏ p ∈ d.primeFactors, ∑ j ∈ Finset.range (k + 1), f (p ^ j) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl hpowers
        _ = F d * ∑ m ∈ (d ^ k).divisors, F m := by
          rw [← map_prod F, Nat.prod_primeFactors_of_squarefree hd,
            ← hf.sum_divisors_pow_eq_prod_primeFactors d k hd, hsum]
        _ = _ := by
          rw [pow_succ, mul_comm (d ^ k) d,
            Nat.sum_divisors_filter_dvd (dvd_mul_right d (d ^ k)) F,
            Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd.ne_zero)]
          simp only [map_mul, Finset.mul_sum]

/-- A finite Euler product of geometric sums is bounded by the corresponding infinite factors. -/
theorem prod_sum_Icc_pow_le {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (F : ℕ →* R) (M d : ℕ) (hd : Squarefree d)
    (hF : ∀ p ∈ d.primeFactors, 0 ≤ F p) (hFlt : ∀ p ∈ d.primeFactors, F p < 1) :
    ∏ p ∈ d.primeFactors, ∑ j ∈ Icc 1 M, F (p ^ j) ≤
      F d * ∏ p ∈ d.primeFactors, (1 - F p)⁻¹ := by
  calc
    _ = ∏ p ∈ d.primeFactors, ∑ j ∈ Ico 1 (M + 1), (F p) ^ j := by
      simp only [Ico_add_one_right_eq_Icc, map_pow]
    _ ≤ ∏ p ∈ d.primeFactors, F p / (1 - F p) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        exact Finset.sum_nonneg fun j _ ↦ pow_nonneg (hF p hp) j
      · intro p hp
        simpa only [pow_one] using
          (geom_sum_Ico_le_of_lt_one (m := 1) (n := M + 1) (hF p hp) (hFlt p hp))
    _ = _ := by
      simp only [div_eq_mul_inv]
      rw [Finset.prod_mul_distrib, ← map_prod F, Nat.prod_primeFactors_of_squarefree hd]

end MonoidHom

namespace TauCeti.ArithmeticFunction

private theorem prodPrimeFactors_pdiv_id_apply (a : ℕ → ℝ) (n : ℕ) :
    ((prodPrimeFactors a).pdiv (↑ArithmeticFunction.id : ArithmeticFunction ℝ)) n =
      (∏ p ∈ n.primeFactors, a p) / n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  · rw [pdiv_apply, prodPrimeFactors_apply hn, natCoe_apply, id_apply]

private theorem pdiv_mul_zeta_primePow_le {a : ℕ → ℝ} {p : ℕ}
    (hp : p.Prime) (ha : 0 ≤ a p) (k : ℕ) :
    ((prodPrimeFactors a).pdiv (↑ArithmeticFunction.id : ArithmeticFunction ℝ) * ζ) (p ^ k) ≤
      1 + a p / (p - 1) := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := (zero_lt_one.trans hp').ne'
  have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp'
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp, sum_range_succ']
  simp only [prodPrimeFactors_pdiv_id_apply, pow_zero, Nat.primeFactors_one, prod_empty,
    Nat.cast_one, div_one]
  rw [add_comm]
  apply add_le_add_right
  calc
    _ = ∑ i ∈ range k, (a p / p) * ((p : ℝ)⁻¹) ^ i := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Nat.primeFactors_pow_succ, hp.primeFactors]
      simp [Nat.cast_pow, pow_succ, inv_pow, div_eq_mul_inv, mul_comm, mul_assoc]
    _ = a p / (p - 1) * (1 - ((p : ℝ)⁻¹) ^ k) := by
      rw [← mul_sum, geom_sum_eq hlt.ne]
      have hden : (p : ℝ)⁻¹ - 1 = -(↑p - 1) / p := by field_simp; ring
      rw [hden]
      field_simp [sub_ne_zero.mpr hp'.ne']
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

/-- The harmonic sum over positive integers up to N is bounded by the product of the
local prime-power sums for any nonnegative choice of weights on the primes. -/
public theorem sum_prod_primeFactors_div_le_prod_primesLE {a : ℕ → ℝ}
    (ha : ∀ p, Nat.Prime p → 0 ≤ a p) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, (∏ p ∈ n.primeFactors, a p) / n) ≤
      ∏ p ∈ Nat.primesLE N, (1 + a p / (p - 1)) := by
  let w := (prodPrimeFactors a).pdiv (↑ArithmeticFunction.id : ArithmeticFunction ℝ)
  have hw : w.IsMultiplicative :=
    (IsMultiplicative.prodPrimeFactors a).pdiv isMultiplicative_id.natCast
  have hw_apply (n : ℕ) : w n = (∏ p ∈ n.primeFactors, a p) / n :=
    prodPrimeFactors_pdiv_id_apply a n
  have hpos (n : ℕ) : 0 ≤ w n := by
    rw [hw_apply]
    exact div_nonneg (prod_nonneg fun p hp ↦ ha p (Nat.prime_of_mem_primeFactors hp))
      (by positivity)
  have hs : Ioc 0 N ⊆ (Nat.lcmUpto N).divisors := by
    intro n hn
    refine Nat.mem_divisors.mpr ⟨?_, Nat.lcmUpto_ne_zero _⟩
    exact Finset.dvd_lcm (f := _root_.id) (mem_Icc.mpr (mem_Ioc.mp hn))
  simp_rw [← hw_apply]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ ↦ hpos i)).trans ?_
  rw [← coe_mul_zeta_apply, (hw.mul isMultiplicative_zeta.natCast).multiplicative_factorization
    _ (Nat.lcmUpto_ne_zero _), Finsupp.prod, Nat.support_factorization, Nat.primeFactors_lcmUpto]
  refine prod_le_prod₀ (fun p _ ↦ ?_) fun p hp ↦ ?_
  · rw [coe_mul_zeta_apply]
    exact sum_nonneg fun i _ ↦ hpos i
  · exact pdiv_mul_zeta_primePow_le (Nat.prime_of_mem_primesLE hp)
      (ha _ (Nat.prime_of_mem_primesLE hp)) _

end TauCeti.ArithmeticFunction
