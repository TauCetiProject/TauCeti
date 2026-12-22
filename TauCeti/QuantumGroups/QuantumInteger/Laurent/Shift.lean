/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Binomial

/-!
# Shifts of the upper argument of a Gaussian binomial

This file expands `[x - s choose a]_v` in the products `[s choose i]_v [x - i choose a - i]_v`, and
shows that the Gaussian binomials `[n choose k]_v`, as functions of large `n`, stay independent
after any specialization `v ↦ q`, including roots of unity.

## Main results

* `TauCeti.signedLaurentQuantumBinomial_sub_natCast`: the expansion of `[x - s choose a]_v`, a
  quantum form of inclusion and exclusion.
* `TauCeti.exists_algebraMap_laurentQuantumBinomial_ne_zero`: in a nontrivial `ℤ[v, v⁻¹]`-algebra,
  `[n choose a]` is nonzero for arbitrarily large `n`.
* `TauCeti.eq_zero_of_sum_mul_algebraMap_laurentQuantumBinomial_eq_zero`: a linear relation between
  the functions `n ↦ v^((M - 1 - k) n) [n choose k]_v`, `k < M`, that holds for all large `n` is
  trivial.
-/

public section

namespace TauCeti

open Finset LaurentPolynomial

/-- Pascal's rule for `[x - s choose a + 1]`, solved for `[x - s - 1 choose a + 1]`. -/
private theorem signedLaurentQuantumBinomial_sub_succ (x : ℤ) (s a : ℕ) :
    signedLaurentQuantumBinomial (x - (s + 1 : ℕ)) (a + 1) =
      T (a + 1) * signedLaurentQuantumBinomial (x - s) (a + 1) -
        T (x - s) * signedLaurentQuantumBinomial (x - 1 - s) a := by
  have h := signedLaurentQuantumBinomial_succ_succ (x - 1 - s) a
  rw [show x - 1 - s + 1 = x - s by ring] at h
  rw [h, mul_add, ← mul_assoc, ← mul_assoc, ← T_add, ← T_add,
    show (a : ℤ) + 1 + (x - 1 - s - a) = x - s by ring, add_neg_cancel, T_zero, one_mul,
    add_sub_cancel_left]
  congr 1
  push_cast
  ring

/-- **Shift of the upper argument.** For `x ∈ ℤ` and `s, a ∈ ℕ`,
`[x - s choose a] = ∑ (-1)^i v^(s (a - i) + i (x - a + 1)) [s choose i] [x - i choose a - i]`,
summed over `0 ≤ i ≤ a`. -/
theorem signedLaurentQuantumBinomial_sub_natCast (x : ℤ) (s a : ℕ) :
    signedLaurentQuantumBinomial (x - s) a = ∑ i ∈ range (a + 1),
      (-1) ^ i * T ((s : ℤ) * (a - i) + i * (x - a + 1)) * laurentQuantumBinomial s i *
        signedLaurentQuantumBinomial (x - i) (a - i) := by
  induction s generalizing x a with
  | zero =>
    rw [sum_range_succ', sum_eq_zero fun i _ => ?_]
    · simp
    · simp
  | succ s ih =>
    cases a with
    | zero => simp
    | succ a =>
      rw [signedLaurentQuantumBinomial_sub_succ, ih x (a + 1), ih (x - 1) a, sum_range_succ',
        sum_range_succ' _ (a + 1), mul_add, mul_sum, mul_sum, add_sub_right_comm, ← sum_sub_distrib]
      congr 1
      · refine sum_congr rfl fun i _ => ?_
        rw [laurentQuantumBinomial_succ_succ' s i, Nat.add_sub_add_right,
          show x - 1 - (i : ℤ) = x - ((i + 1 : ℕ) : ℤ) by push_cast; ring]
        have h1 : (T (((s + 1 : ℕ) : ℤ) * ((a + 1 : ℕ) - (i + 1 : ℕ)) +
            (i + 1 : ℕ) * (x - (a + 1 : ℕ) + 1)) : ℤ[T;T⁻¹]) * T ((i : ℤ) + 1) =
            T ((a : ℤ) + 1) * T ((s : ℤ) * ((a + 1 : ℕ) - (i + 1 : ℕ)) +
              (i + 1 : ℕ) * (x - (a + 1 : ℕ) + 1)) := by
          rw [← T_add, ← T_add]
          congr 1
          push_cast
          ring
        have h2 : (T (((s + 1 : ℕ) : ℤ) * ((a + 1 : ℕ) - (i + 1 : ℕ)) +
            (i + 1 : ℕ) * (x - (a + 1 : ℕ) + 1)) : ℤ[T;T⁻¹]) * T (-((s : ℤ) - i)) =
            T (x - s) * T ((s : ℤ) * (a - i) + i * (x - 1 - a + 1)) := by
          rw [← T_add, ← T_add]
          congr 1
          push_cast
          ring
        linear_combination -(-1) ^ (i + 1) *
          signedLaurentQuantumBinomial (x - (i + 1 : ℕ)) (a - i) *
            (laurentQuantumBinomial s (i + 1) * h1 + laurentQuantumBinomial s i * h2)
      · simp only [pow_zero, one_mul, Nat.cast_zero, sub_zero, zero_mul, add_zero,
          laurentQuantumBinomial_zero_right, mul_one, Nat.sub_zero]
        rw [← mul_assoc, ← T_add]
        congr 2
        push_cast
        ring

variable {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]

/-- In a nontrivial `ℤ[v, v⁻¹]`-algebra, for instance at a root of unity, `[n choose a]` is nonzero
for arbitrarily large `n`. -/
theorem exists_algebraMap_laurentQuantumBinomial_ne_zero [Nontrivial R] (a n₀ : ℕ) :
    ∃ n, n₀ ≤ n ∧ algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomial n a) ≠ 0 := by
  induction a with
  | zero => exact ⟨n₀, le_rfl, by simp⟩
  | succ a ih =>
    by_contra! h
    obtain ⟨n, hn, hne⟩ := ih
    refine hne ?_
    have hp := congrArg (algebraMap ℤ[T;T⁻¹] R) (laurentQuantumBinomial_succ_succ n a)
    rw [map_add, map_mul, map_mul, h _ (by omega), h _ hn, mul_zero, add_zero] at hp
    exact (((isUnit_T _).map (algebraMap ℤ[T;T⁻¹] R)).mul_right_eq_zero).1 hp.symm

/-- The Pascal rule for `[n + 1 choose j + 1]`, with the powers of `v` used below. -/
private theorem T_mul_laurentQuantumBinomial_succ_succ (M j n : ℕ) :
    T ((((M + 1 : ℕ) : ℤ) - 1 - (j + 1 : ℕ)) * (n + 1 : ℕ)) *
        laurentQuantumBinomial (n + 1) (j + 1) =
      T ((M : ℤ) - 1) * T (((M : ℤ) - 1 - j) * n) * T (-(n : ℤ)) * laurentQuantumBinomial n j +
        T M * T ((((M + 1 : ℕ) : ℤ) - 1 - (j + 1 : ℕ)) * n) *
          laurentQuantumBinomial n (j + 1) := by
  have e1 : (T ((((M + 1 : ℕ) : ℤ) - 1 - (j + 1 : ℕ)) * (n + 1 : ℕ)) : ℤ[T;T⁻¹]) *
      T (-((n : ℤ) - j)) = T ((M : ℤ) - 1) * T (((M : ℤ) - 1 - j) * n) * T (-(n : ℤ)) := by
    simp only [← T_add]
    congr 1
    push_cast
    ring
  have e2 : (T ((((M + 1 : ℕ) : ℤ) - 1 - (j + 1 : ℕ)) * (n + 1 : ℕ)) : ℤ[T;T⁻¹]) *
      T ((j : ℤ) + 1) = T M * T ((((M + 1 : ℕ) : ℤ) - 1 - (j + 1 : ℕ)) * n) := by
    simp only [← T_add]
    congr 1
    push_cast
    ring
  rw [laurentQuantumBinomial_succ_succ']
  linear_combination laurentQuantumBinomial n j * e1 + laurentQuantumBinomial n (j + 1) * e2

/-- A linear relation between the functions `n ↦ v^((M - 1 - k) n) [n choose k]`, `k < M`, that
holds for all large `n` is trivial. This is over any commutative `ℤ[v, v⁻¹]`-algebra. -/
theorem eq_zero_of_sum_mul_algebraMap_laurentQuantumBinomial_eq_zero {M n₀ : ℕ} {φ : ℕ → R}
    (h : ∀ n, n₀ ≤ n → ∑ k ∈ range M, φ k *
      algebraMap ℤ[T;T⁻¹] R (T (((M : ℤ) - 1 - k) * n) * laurentQuantumBinomial n k) = 0)
    {k : ℕ} (hk : k < M) : φ k = 0 := by
  induction M generalizing φ k with
  | zero => omega
  | succ M ih =>
    -- The operator `f ↦ (n ↦ f (n + 1) - v^M f n)` removes the term `k = 0`.
    have hu (n : ℤ) : IsUnit (algebraMap ℤ[T;T⁻¹] R (T n)) := (isUnit_T n).map _
    have hs (j : ℕ) (hj : j < M) : φ (j + 1) = 0 := by
      refine (hu ((M : ℤ) - 1)).mul_left_eq_zero.1 (ih (φ := fun j =>
        φ (j + 1) * algebraMap ℤ[T;T⁻¹] R (T ((M : ℤ) - 1))) (fun n hn => ?_) hj)
      refine (hu (-(n : ℤ))).mul_left_eq_zero.1 ?_
      have h1 := h (n + 1) (by omega)
      have h0 := h n hn
      rw [sum_range_succ'] at h1 h0
      rw [sum_mul]
      have key (j : ℕ) : φ (j + 1) * algebraMap ℤ[T;T⁻¹] R (T ((M : ℤ) - 1)) *
          algebraMap ℤ[T;T⁻¹] R (T (((M : ℤ) - 1 - j) * n) * laurentQuantumBinomial n j) *
            algebraMap ℤ[T;T⁻¹] R (T (-(n : ℤ))) =
          φ (j + 1) * algebraMap ℤ[T;T⁻¹] R (T ((((M + 1 : ℕ) : ℤ) - 1 - (j + 1 : ℕ)) *
            (n + 1 : ℕ)) * laurentQuantumBinomial (n + 1) (j + 1)) -
          algebraMap ℤ[T;T⁻¹] R (T M) * (φ (j + 1) * algebraMap ℤ[T;T⁻¹] R
            (T ((((M + 1 : ℕ) : ℤ) - 1 - (j + 1 : ℕ)) * n) *
              laurentQuantumBinomial n (j + 1))) := by
        have e := congrArg (algebraMap ℤ[T;T⁻¹] R) (T_mul_laurentQuantumBinomial_succ_succ M j n)
        rw [e]
        simp only [map_add, map_mul]
        ring
      rw [sum_congr rfl fun j _ => key j, sum_sub_distrib, ← mul_sum]
      have e3 : algebraMap ℤ[T;T⁻¹] R (T ((((M + 1 : ℕ) : ℤ) - 1 - (0 : ℕ)) * (n + 1 : ℕ)) *
          laurentQuantumBinomial (n + 1) 0) = algebraMap ℤ[T;T⁻¹] R (T M) *
            algebraMap ℤ[T;T⁻¹] R (T ((((M + 1 : ℕ) : ℤ) - 1 - (0 : ℕ)) * n) *
              laurentQuantumBinomial n 0) := by
        rw [← map_mul, laurentQuantumBinomial_zero_right, laurentQuantumBinomial_zero_right,
          mul_one, mul_one, ← T_add]
        congr 2
        push_cast
        ring
      linear_combination h1 - algebraMap ℤ[T;T⁻¹] R (T M) * h0 - φ 0 * e3
    cases k with
    | succ j => exact hs j (by omega)
    | zero =>
      have h0 := h n₀ le_rfl
      rw [sum_range_succ', sum_eq_zero fun j hj => by rw [hs j (mem_range.1 hj), zero_mul],
        zero_add, laurentQuantumBinomial_zero_right, mul_one] at h0
      exact (hu _).mul_left_eq_zero.1 h0

end TauCeti
