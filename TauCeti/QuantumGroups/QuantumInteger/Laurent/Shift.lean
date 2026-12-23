/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Binomial

import Mathlib.Tactic
import TauCeti.Algebra.LinearRecurrence.NatShift
import TauCeti.QuantumGroups.QuantumInteger.Laurent.Vandermonde

/-!
# Shifts of the upper argument of a Gaussian binomial

This file expands `[x - s choose a]_v` in the products `[s choose i]_v [x - i choose a - i]_v`, and
shows that the Gaussian binomials `[n choose k]_v`, as functions of large `n`, stay independent
after any specialization `v ↦ q`, including roots of unity.

## Main results

* `TauCeti.signedLaurentQuantumBinomial_sub`: the expansion of `[x - s choose a]_v` for integers
  `x` and `s`, a quantum form of inclusion and exclusion.
* `TauCeti.eq_zero_of_sum_mul_algebraMap_laurentQuantumBinomial_eq_zero`: for elements `uₖ` of a
  commutative `ℤ[v, v⁻¹]`-algebra that are not zero divisors, a linear relation between the
  functions `n ↦ uₖⁿ [n choose k]_v`, `k < M`, that holds for all large `n` is trivial.
* `TauCeti.exists_algebraMap_laurentQuantumBinomial_ne_zero`: in a nontrivial `ℤ[v, v⁻¹]`-algebra,
  `[n choose a]` is nonzero for arbitrarily large `n`.

The expansion is the signed Vandermonde convolution after a reflection of `[x - s choose a]_v`.
The proof of the independence uses the shift `E` of sequences. By Pascal's rule, a product of
factors `E - a` kills `n ↦ uₖⁿ [n choose k]_v`, where each `a` is `uₖ` times a power of `v` and so
is not a zero divisor. A sequence that such a product kills is determined by its values at large
`n`, so the relation holds for all `n`, and `n = 0, 1, …, M - 1` give that the coefficients are
zero.
-/

public section

namespace TauCeti

open Finset LaurentPolynomial
open Polynomial (X aeval)
open scoped Polynomial nonZeroDivisors

/-- **Shift of the upper argument.** For `x, s ∈ ℤ` and `a ∈ ℕ`,
`[x - s choose a] = ∑ (-1)^i v^(s (a - i) + i (x - a + 1)) [s choose i] [x - i choose a - i]`,
summed over `0 ≤ i ≤ a`. -/
theorem signedLaurentQuantumBinomial_sub (x s : ℤ) (a : ℕ) :
    signedLaurentQuantumBinomial (x - s) a = ∑ i ∈ range (a + 1),
      (-1) ^ i * T (s * (a - i) + i * (x - a + 1)) * signedLaurentQuantumBinomial s i *
        signedLaurentQuantumBinomial (x - i) (a - i) := by
  rw [← neg_sub s x, signedLaurentQuantumBinomial_neg,
    show s - x + a - 1 = (a - 1 - x) + s by ring, signedLaurentQuantumBinomial_add_left_eq,
    ← Nat.sum_antidiagonal_swap, Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi : i ≤ a := mem_range_succ_iff.1 hi
  have hrefl : signedLaurentQuantumBinomial (a - 1 - x) (a - i) =
      (-1) ^ (a - i) * signedLaurentQuantumBinomial (x - i) (a - i) := by
    rw [show (a : ℤ) - 1 - x = -(x - a + 1) by ring, signedLaurentQuantumBinomial_neg,
      Nat.cast_sub hi]
    ring_nf
  have hsign : (-1 : ℤ[T;T⁻¹]) ^ a * (-1) ^ (a - i) = (-1) ^ i := by
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_sub_cancel_left, pow_add, mul_assoc, ← mul_pow]
    simp
  have hexp : s * ((a - i : ℕ) : ℤ) - (a - 1 - x) * i = s * (a - i) + i * (x - a + 1) := by
    rw [Nat.cast_sub hi]
    ring
  simp only [Prod.swap_prod_mk, hrefl, hexp, ← hsign]
  ring

variable {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]

/-- If `u` is not a zero divisor, then the sequence `n ↦ uⁿ [n choose k]` is killed by a polynomial
in the shift whose constant coefficient is not a zero divisor. -/
private theorem exists_aeval_funLeft_succ_eq_zero (k : ℕ) {u : R} (hu : u ∈ R⁰) :
    ∃ p : R[X], p.coeff 0 ∈ R⁰ ∧ aeval (LinearMap.funLeft R R Nat.succ) p
      (fun n => u ^ n * algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomial n k)) = 0 := by
  let w (j : ℤ) : R := algebraMap ℤ[T;T⁻¹] R (T j)
  have hw (j : ℤ) : w j ∈ R⁰ := ((isUnit_T j).map (algebraMap ℤ[T;T⁻¹] R)).mem_nonZeroDivisors
  have hX {a : R} (ha : a ∈ R⁰) : (X - Polynomial.C a).coeff 0 ∈ R⁰ := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub,
      ← neg_one_mul]
    exact mul_mem isUnit_one.neg.mem_nonZeroDivisors ha
  induction k generalizing u with
  | zero =>
    refine ⟨X - Polynomial.C u, hX hu, funext fun n => ?_⟩
    rw [aeval_funLeft_succ_X_sub_C_apply]
    simp only [laurentQuantumBinomial_zero_right, Pi.zero_apply, smul_eq_mul]
    ring
  | succ k ih =>
    obtain ⟨p, hp, h⟩ := ih (mul_mem hu (hw (-1)))
    refine ⟨p * (X - Polynomial.C (u * w (k + 1))), ?_, ?_⟩
    · rw [Polynomial.mul_coeff_zero]
      exact mul_mem hp (hX (mul_mem hu (hw _)))
    -- Pascal's rule: the last factor lowers `k` and replaces `u` by `u v⁻¹`.
    have hE : aeval (LinearMap.funLeft R R Nat.succ)
        (X - Polynomial.C (u * w (k + 1)))
        (fun n => u ^ n * algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomial n (k + 1))) =
        (u * w k) • fun n => (u * w (-1)) ^ n *
          algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomial n k) := by
      funext n
      have ht : (T (-((n : ℤ) - k)) : ℤ[T;T⁻¹]) = T k * T (-1) ^ n := by
        rw [T_pow, ← T_add]
        congr 1
        ring
      rw [aeval_funLeft_succ_X_sub_C_apply, laurentQuantumBinomial_succ_succ']
      simp only [ht, map_add, map_mul, map_pow, Pi.smul_apply, smul_eq_mul, w]
      ring
    rw [map_mul, mul_apply_eq_comp, hE, map_smul, h, smul_zero]

/-- The functions `n ↦ uₖⁿ [n choose k]`, for elements `uₖ` of a commutative `ℤ[v, v⁻¹]`-algebra
that are not zero divisors, are independent for large `n`: a linear relation between those with
`k < M` that holds for all large `n` is trivial. For instance the `uₖ` may be `1`, or units. The
condition is needed: if `a uₖ = 0`, then `a uₖⁿ [n choose k] = 0` for all `n ≥ 1`. -/
theorem eq_zero_of_sum_mul_algebraMap_laurentQuantumBinomial_eq_zero {M n₀ : ℕ} {φ u : ℕ → R}
    (hu : ∀ k < M, u k ∈ R⁰) (h : ∀ n, n₀ ≤ n → ∑ k ∈ range M, φ k * (u k ^ n *
      algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomial n k)) = 0)
    {k : ℕ} (hk : k < M) : φ k = 0 := by
  let b (k n : ℕ) : R := u k ^ n * algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomial n k)
  choose! p hp hpb using fun k hk => exists_aeval_funLeft_succ_eq_zero k (hu k hk)
  -- The product of the operators for `k < M` kills the relation, which therefore holds for all `n`.
  have hall : ∑ k ∈ range M, φ k • b k = 0 := by
    refine eq_zero_of_aeval_funLeft_succ_eq_zero (p := ∏ k ∈ range M, p k) (n₀ := n₀) ?_
      (fun n hn => by simpa [b] using h n hn) ?_
    · intro x hx
      rw [Polynomial.coeff_zero_prod, smul_eq_mul] at hx
      exact (mul_left_mem_nonZeroDivisors_eq_zero_iff
        (prod_mem fun k hk => hp k (mem_range.1 hk))).1 hx
    rw [map_sum]
    refine sum_eq_zero fun k hk => ?_
    rw [map_smul, ← prod_erase_mul _ _ hk, map_mul, mul_apply_eq_comp,
      show aeval (LinearMap.funLeft R R Nat.succ) (p k) (b k) = 0 from hpb k (mem_range.1 hk),
      map_zero, smul_zero]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hk0 : ∑ j ∈ range M, φ j * b j k = 0 := by simpa using congrFun hall k
    rw [sum_eq_single_of_mem k (mem_range.2 hk) fun j _ hj => ?_] at hk0
    · simp only [b, laurentQuantumBinomial_self, map_one, mul_one] at hk0
      exact (mul_right_mem_nonZeroDivisors_eq_zero_iff (pow_mem (hu k hk) k)).1 hk0
    · rcases lt_or_gt_of_ne hj with hj | hj
      · rw [ih j hj (hj.trans hk), zero_mul]
      · simp [b, laurentQuantumBinomial_eq_zero_of_lt hj]

/-- In a nontrivial `ℤ[v, v⁻¹]`-algebra, for instance at a root of unity, `[n choose a]` is nonzero
for arbitrarily large `n`. -/
theorem exists_algebraMap_laurentQuantumBinomial_ne_zero [Nontrivial R] (a n₀ : ℕ) :
    ∃ n, n₀ ≤ n ∧ algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomial n a) ≠ 0 := by
  by_contra! h
  refine one_ne_zero (α := R) ?_
  simpa using eq_zero_of_sum_mul_algebraMap_laurentQuantumBinomial_eq_zero (M := a + 1) (n₀ := n₀)
    (φ := fun k => if k = a then (1 : R) else 0) (u := 1)
    (fun _ _ => one_mem _) (fun n hn => by simp [h n hn]) (Nat.lt_succ_self a)

end TauCeti
