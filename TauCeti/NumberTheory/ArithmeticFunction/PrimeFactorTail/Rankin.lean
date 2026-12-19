/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Squarefree
import TauCeti.NumberTheory.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An upper mean estimate with constant one for strongly multiplicative weights

Expand the factors as a sum over squarefree divisors and interchange the divisor sums.
The resulting weights are nonnegative, so extending the sum to all squarefree products
of primes up to the cutoff gives an upper bound.

## References

* D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*,
  Lemma 7.2 gives the mean-estimate context for its application in Lemma 7.3.
* The earlier Lean formalization in `ErdosLean/DuffinSchaeffer/Parts/Anatomy.lean`
  uses a finite expansion to obtain the constant-one product estimate.
-/

open Finset
public section
namespace ArithmeticFunction

private theorem prod_one_add_eq_sum_squarefree (a : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, (1 + a p)) =
      ∑ d ∈ n.divisors with Squarefree d, ∏ p ∈ d.primeFactors, a p := by
  rw [prod_one_add, Nat.sum_divisors_filter_squarefree hn, Nat.factors_eq]
  refine sum_congr rfl fun s hs ↦ ?_
  have hsub : s ⊆ n.primeFactors := mem_powerset.mp hs
  rw [s.prod_val, Function.id_def, Nat.primeFactors_prod (fun p hp ↦
    Nat.prime_of_mem_primeFactors (hsub hp))]

/-- Count a nonnegative expansion over the distinct prime divisors. -/
theorem sum_prod_one_add_primeFactors_le {a : ℕ → ℝ} (ha : ∀ p : ℕ, Nat.Prime p → 0 ≤ a p)
    (N : ℕ) :
    (∑ n ∈ Ioc 0 N, ∏ p ∈ n.primeFactors, (1 + a p)) ≤
      N * ∏ p ∈ Nat.primesLE N, (1 + a p / p) := by
  classical
  let W (d : ℕ) := if Squarefree d then ∏ p ∈ d.primeFactors, a p else 0
  have hW (d : ℕ) : 0 ≤ W d := by
    unfold W
    split_ifs
    · exact prod_nonneg fun p hp ↦ ha p (Nat.prime_of_mem_primeFactors hp)
    · exact le_rfl
  have hsum (n : ℕ) (hn : n ∈ Ioc 0 N) :
      (∏ p ∈ n.primeFactors, (1 + a p)) = ∑ d ∈ n.divisors, W d := by
    rw [prod_one_add_eq_sum_squarefree a (mem_Ioc.mp hn).1.ne', sum_filter]
  rw [sum_congr rfl hsum, Nat.sum_Ioc_sum_divisors]
  calc
    _ ≤ ∑ d ∈ Ioc 0 N, (N : ℝ) * (W d / d) := by
      refine sum_le_sum fun d _ ↦ ?_
      rw [nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right Nat.cast_div_le (hW d)).trans_eq (by ring)
    _ = N * ∑ d ∈ Ioc 0 N with Squarefree d, ∏ p ∈ d.primeFactors, (a p / p) := by
      rw [mul_sum, sum_filter]
      refine sum_congr rfl fun d _ ↦ ?_
      by_cases hd : Squarefree d
      · have he : (∏ x ∈ d.primeFactors, (x : ℝ)) = d := by
          simpa only [Nat.cast_prod] using
            congrArg (Nat.cast : ℕ → ℝ) (Nat.prod_primeFactors_of_squarefree hd)
        simp only [W, ite_eq_left hd, prod_div_distrib, he]
      · simp [W, hd]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
      let Q := ∏ p ∈ Nat.primesLE N, p
      have hQ : Q ≠ 0 := prod_ne_zero_iff.mpr fun p hp ↦ (Nat.prime_of_mem_primesLE hp).ne_zero
      have hpr : Q.primeFactors = Nat.primesLE N :=
        Nat.primeFactors_prod fun _ hp ↦ Nat.prime_of_mem_primesLE hp
      rw [← hpr, prod_one_add_eq_sum_squarefree _ hQ]
      apply sum_le_sum_of_subset_of_nonneg
      · intro d hd
        obtain ⟨hdN, hsq⟩ := mem_filter.mp hd
        refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hQ⟩, hsq⟩
        rw [← Nat.prod_primeFactors_of_squarefree hsq, Nat.prod_primeFactors_dvd_iff hQ, hpr]
        intro p hp
        obtain ⟨hpp, hpd, hd0⟩ := Nat.mem_primeFactors.mp hp
        exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hpd).trans
          (mem_Ioc.mp hdN).2, hpp⟩
      · intro d _ _
        exact prod_nonneg fun p hp ↦ div_nonneg (ha p (Nat.prime_of_mem_primeFactors hp))
          (Nat.cast_nonneg _)

/-- Rankin-type upper bound with constant one. Only the values on primes
are constrained. -/
theorem sum_prod_primeFactors_le_exp {w : ℕ → ℝ} (hw : ∀ p : ℕ, Nat.Prime p → 1 ≤ w p)
    (N : ℕ) :
    (∑ n ∈ Ioc 0 N, ∏ p ∈ n.primeFactors, w p) ≤
      N * Real.exp (∑ p ∈ Nat.primesLE N, (w p - 1) / p) := by
  have h := sum_prod_one_add_primeFactors_le
    (a := fun p ↦ w p - 1) (fun p hp ↦ sub_nonneg.mpr (hw p hp)) N
  simp only [add_sub_cancel] at h
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
  let f (p : ℕ) := if p.Prime then (w p - 1) / p else 0
  have hf (p : ℕ) : 0 ≤ f p := by
    by_cases hp : p.Prime
    · simpa [f, hp] using div_nonneg (sub_nonneg.mpr (hw p hp)) (Nat.cast_nonneg p)
    · simp [f, hp]
  have he (p : ℕ) (hp : p ∈ Nat.primesLE N) : f p = (w p - 1) / p :=
    ite_eq_left (Nat.prime_of_mem_primesLE hp)
  calc
    _ = ∏ p ∈ Nat.primesLE N, (1 + f p) := prod_congr rfl fun p hp ↦ by rw [he p hp]
    _ ≤ _ := (Real.prod_one_add_le_exp_sum (Nat.primesLE N) hf).trans_eq
      (congrArg Real.exp (sum_congr rfl he))

/-- The arithmetic-function formulation for positive real cutoffs. The prime
weights may be arbitrarily large, but the values on higher powers must agree. -/
theorem IsMultiplicative.sum_le_exp_of_prime_pow {f : ArithmeticFunction ℝ}
    (hm : f.IsMultiplicative) (hw : ∀ p : ℕ, Nat.Prime p → 1 ≤ f p)
    (hc : ∀ p : ℕ, Nat.Prime p → ∀ a : ℕ, 0 < a → f (p ^ a) = f p)
    {x : ℝ} (hx : 0 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, f n ≤ x *
      Real.exp (∑ p ∈ Nat.primesLE ⌊x⌋₊, (f p - 1) / p) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.floor_le hx) (Real.exp_pos _).le)
  refine le_trans ?_ (sum_prod_primeFactors_le_exp (w := f) hw _)
  refine le_of_eq (sum_congr rfl fun n hn ↦ ?_)
  rw [hm.multiplicative_factorization f (mem_Ioc.mp hn).1.ne',
    Finsupp.prod, Nat.support_factorization]
  refine prod_congr rfl fun p hp ↦ hc p (Nat.prime_of_mem_primeFactors hp) _ ?_
  exact Nat.pos_of_ne_zero (by rwa [← Finsupp.mem_support_iff, Nat.support_factorization])

end ArithmeticFunction
