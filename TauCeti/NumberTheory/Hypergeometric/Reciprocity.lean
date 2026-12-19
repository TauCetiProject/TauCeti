/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Hypergeometric.CyclotomicData
public import TauCeti.Algebra.Polynomial.Reverse
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Adjacency
import Mathlib.Data.Nat.Prime.Pow
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import TauCeti.RingTheory.Polynomial.Cyclotomic.Reflect

/-!
# Reciprocity of hypergeometric cyclotomic products

Inverting a local monodromy operator reverses its characteristic polynomial up to
normalization. For each of the two cyclotomic products the sign comes entirely from
the copies of `X - 1`. The corresponding symmetry of the parameters under negation
is `CyclotomicData.neg_toParameters` in the dictionary.

* `reverse_phiA` and `reverse_phiB` give the signed reversal laws over any commutative ring.
* `eval_one_phiA` and `eval_one_phiB` compute the values at one from the prime powers
  among the indices, with multiplicity. Over a field of characteristic zero they detect
  whether the corresponding operator has eigenvalue one.
-/

public section

namespace TauCeti.Hypergeometric.CyclotomicData

open Polynomial

variable (D : CyclotomicData) (R : Type*) [CommRing R]

/-- Each occurrence of the index one contributes a minus sign to reversal. -/
@[simp]
theorem reverse_phiA : (D.phiA R).reverse = (-1 : R) ^ D.multOneA • D.phiA R := by
  let sign (n : ℕ) : R[X] := if n = 1 then -1 else 1
  have h (n : ℕ) : (cyclotomic n R).reverse = sign n * cyclotomic n R := by
    by_cases hn : n = 1
    · subst n
      simpa [sign, neg_sub] using reverse_X_sub_one_pow (R := R) 1
    · simp [sign, hn]
  rw [phiA_def, reverse_multiset_prod_of_monic (by simp [cyclotomic.monic]), Multiset.map_map]
  simp only [Function.comp_def, h, Multiset.prod_map_mul]
  rw [Multiset.prod_map_eq_pow_single (i := 1) (f := sign) (by simp [sign]),
    count_one_A, ← C_mul']
  simp [sign]

/-- Signed reversal for the characteristic polynomial at the zero cusp. -/
@[simp]
theorem reverse_phiB : (D.phiB R).reverse = (-1 : R) ^ D.multOneB • D.phiB R := by
  simpa only [phiA_swap, multOneA_swap] using D.swap.reverse_phiA R

variable {K : Type*} [Field K] {x : K}

/-- The reciprocal identity at a nonzero argument, including a formal variable in a
rational function field. -/
theorem pow_mul_eval_inv_phiA (hx : x ≠ 0) :
    x ^ D.degree * (D.phiA K).eval x⁻¹ = (-1) ^ D.multOneA * (D.phiA K).eval x := by
  simpa only [reverse_phiA, eval_smul, smul_eq_mul, natDegree_phiA] using
    ((D.phiA K).eval_reverse_of_ne_zero hx).symm

/-- The reciprocal identity for the denominator polynomial. -/
theorem pow_mul_eval_inv_phiB (hx : x ≠ 0) :
    x ^ D.degree * (D.phiB K).eval x⁻¹ = (-1) ^ D.multOneB * (D.phiB K).eval x := by
  simpa only [degree_swap, phiA_swap, multOneA_swap] using D.swap.pow_mul_eval_inv_phiA hx

/-- At one, each positive prime power contributes its underlying prime, the index
one contributes zero, and every other index contributes one. -/
theorem eval_one_phiA :
    (D.phiA R).eval 1 =
      ((D.A.map (cycloAdjIndex 1)).prod : ℕ) := by
  rw [phiA_def, eval_multiset_prod, Multiset.map_map, Nat.cast_multiset_prod, Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun n _ ↦ ?_)
  simp only [Function.comp_apply, cycloAdjIndex_one_left]
  by_cases hn : n = 1
  · simp [hn]
  rw [ite_eq_right hn]
  split_ifs with h
  · obtain ⟨p, k, hp, rfl⟩ := (isPrimePow_iff_pow_succ _).mp h
    have hp' := Nat.prime_iff.mpr hp
    have : Fact p.Prime := ⟨hp'⟩
    rw [eval_one_cyclotomic_prime_pow, hp'.pow_minFac (Nat.succ_ne_zero _)]
  · rw [eval_one_cyclotomic_of_not_isPrimePow hn h, Nat.cast_one]

/-- The prime-power product formula at one for the denominator. -/
theorem eval_one_phiB :
    (D.phiB R).eval 1 =
      ((D.B.map (cycloAdjIndex 1)).prod : ℕ) := by
  simpa only [phiA_swap, swap_A] using D.swap.eval_one_phiA R

/-- The factor `X - 1` forces vanishing in every characteristic. -/
@[simp]
theorem eval_one_phiA_of_mem (h : 1 ∈ D.A) : (D.phiA R).eval 1 = 0 := by
  rw [eval_one_phiA, Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨1, h, cycloAdjIndex_self _⟩),
    Nat.cast_zero]

/-- Vanishing of the denominator at one in every characteristic when its indices include one. -/
@[simp]
theorem eval_one_phiB_of_mem (h : 1 ∈ D.B) : (D.phiB R).eval 1 = 0 := by
  rw [← phiA_swap, eval_one_phiA_of_mem _ _ (by rwa [swap_A])]

/-- In characteristic zero, the numerator vanishes at one exactly when it contains
the first cyclotomic factor. -/
@[simp]
theorem eval_one_phiA_eq_zero_iff [CharZero R] : (D.phiA R).eval 1 = 0 ↔ 1 ∈ D.A := by
  rw [eval_one_phiA, Nat.cast_eq_zero, Multiset.prod_eq_zero_iff, Multiset.mem_map]
  simp [cycloAdjIndex_eq_zero_iff]

/-- In characteristic zero, the denominator vanishes at one exactly when its indices
include one. -/
@[simp]
theorem eval_one_phiB_eq_zero_iff [CharZero R] : (D.phiB R).eval 1 = 0 ↔ 1 ∈ D.B := by
  simpa only [phiA_swap, swap_A] using D.swap.eval_one_phiA_eq_zero_iff R

end TauCeti.Hypergeometric.CyclotomicData
