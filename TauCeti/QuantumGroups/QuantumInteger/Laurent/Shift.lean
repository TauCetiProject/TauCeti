/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Binomial

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic

/-!
# Shifts of the upper argument of a Gaussian binomial

This file expands `[x - s choose a]_v` in the products `[s choose i]_v [x - i choose a - i]_v`, and
shows that the Gaussian binomials `[n choose k]_v`, as functions of large `n`, stay independent
after any specialization `v ↦ q`, including roots of unity.

## Main results

* `TauCeti.signedLaurentQuantumBinomial_sub_natCast`: the expansion of `[x - s choose a]_v`, a
  quantum form of inclusion and exclusion.
* `TauCeti.eq_zero_of_sum_mul_algebraMap_laurentQuantumBinomial_eq_zero`: for units `uₖ` of a
  commutative `ℤ[v, v⁻¹]`-algebra, a linear relation between the functions
  `n ↦ uₖⁿ [n choose k]_v`, `k < M`, that holds for all large `n` is trivial.
* `TauCeti.exists_algebraMap_laurentQuantumBinomial_ne_zero`: in a nontrivial `ℤ[v, v⁻¹]`-algebra,
  `[n choose a]` is nonzero for arbitrarily large `n`.

The proof of the independence uses the shift `E` of sequences. By Pascal's rule, a product of
factors `E - a` with units `a` kills `n ↦ uₖⁿ [n choose k]_v`. A sequence that such a product
kills is determined by its values at large `n`, so the relation holds for all `n`, and
`n = 0, 1, …, M - 1` give that the coefficients are zero.
-/

public section

namespace TauCeti

open Finset LaurentPolynomial
open Polynomial (X aeval)
open scoped Polynomial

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

variable {R : Type*} [CommRing R]

/-- The shift `f ↦ (n ↦ f (n + 1))` of sequences. -/
private def shiftEnd (R : Type*) [CommRing R] : Module.End R (ℕ → R) :=
  LinearMap.funLeft R R Nat.succ

private theorem aeval_shiftEnd_X_sub_C (a : R) (f : ℕ → R) (n : ℕ) :
    aeval (shiftEnd R) (X - Polynomial.C a) f n = f (n + 1) - a * f n := by
  simp [shiftEnd, LinearMap.funLeft_apply, Module.algebraMap_end_apply]

/-- If a product of factors `E - a`, for the shift `E` and units `a`, kills a sequence that is zero
for all large `n`, then the sequence is zero. -/
private theorem eq_zero_of_aeval_shiftEnd_eq_zero {p : R[X]}
    (hp : p ∈ Submonoid.closure {p : R[X] | ∃ a : Rˣ, p = X - Polynomial.C (a : R)}) (n₀ : ℕ)
    (f : ℕ → R) (hf : ∀ n, n₀ ≤ n → f n = 0) :
    (∀ n, n₀ ≤ n → aeval (shiftEnd R) p f n = 0) ∧ (aeval (shiftEnd R) p f = 0 → f = 0) := by
  induction hp using Submonoid.closure_induction generalizing f with
  | mem p hp =>
    obtain ⟨a, rfl⟩ := hp
    refine ⟨fun n hn => ?_, fun h => ?_⟩
    · rw [aeval_shiftEnd_X_sub_C, hf n hn, hf (n + 1) (by omega), mul_zero, sub_zero]
    · have hstep (n : ℕ) (hn : f (n + 1) = 0) : f n = 0 := by
        have := congrFun h n
        rw [aeval_shiftEnd_X_sub_C, hn, zero_sub, Pi.zero_apply, neg_eq_zero] at this
        exact a.isUnit.mul_right_eq_zero.1 this
      have hall (m n : ℕ) (hn : n₀ ≤ n + m) : f n = 0 := by
        induction m generalizing n with
        | zero => exact hf n hn
        | succ m ih => exact hstep n (ih (n + 1) (by omega))
      exact funext fun n => hall n₀ n (by omega)
  | one => exact ⟨by simpa using hf, by simp⟩
  | mul p q _ _ hp hq =>
    rw [map_mul, mul_apply_eq_comp]
    exact ⟨(hp _ (hq f hf).1).1, fun h => (hq f hf).2 ((hp _ (hq f hf).1).2 h)⟩

variable [Algebra ℤ[T;T⁻¹] R]

/-- The sequence `n ↦ uⁿ [n choose k]` is killed by a product of factors `E - a` with `a` a unit. -/
private theorem exists_aeval_shiftEnd_eq_zero (k : ℕ) (u : Rˣ) :
    ∃ p ∈ Submonoid.closure {p : R[X] | ∃ a : Rˣ, p = X - Polynomial.C (a : R)},
      aeval (shiftEnd R) p (fun n => (u : R) ^ n *
        algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomial n k)) = 0 := by
  let w (j : ℤ) : Rˣ := ((isUnit_T j).map (algebraMap ℤ[T;T⁻¹] R)).unit
  have hw (j : ℤ) : (w j : R) = algebraMap ℤ[T;T⁻¹] R (T j) := IsUnit.unit_spec _
  induction k generalizing u with
  | zero =>
    refine ⟨X - Polynomial.C (u : R), Submonoid.subset_closure ⟨u, rfl⟩, funext fun n => ?_⟩
    rw [aeval_shiftEnd_X_sub_C, laurentQuantumBinomial_zero_right,
      laurentQuantumBinomial_zero_right, pow_succ', mul_assoc, sub_self, Pi.zero_apply]
  | succ k ih =>
    obtain ⟨p, hp, h⟩ := ih (u * w (-1))
    refine ⟨p * (X - Polynomial.C ((u * w (k + 1) : Rˣ) : R)),
      mul_mem hp (Submonoid.subset_closure ⟨_, rfl⟩), ?_⟩
    rw [map_mul, mul_apply_eq_comp]
    -- Pascal's rule: the last factor lowers `k` and replaces `u` by `u v⁻¹`.
    have hE : aeval (shiftEnd R) (X - Polynomial.C ((u * w (k + 1) : Rˣ) : R))
        (fun n => (u : R) ^ n * algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomial n (k + 1))) =
        ((u * w k : Rˣ) : R) • fun n => ((u * w (-1) : Rˣ) : R) ^ n *
          algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomial n k) := by
      funext n
      have ht : algebraMap ℤ[T;T⁻¹] R (T (-((n : ℤ) - k))) =
          algebraMap ℤ[T;T⁻¹] R (T k) * algebraMap ℤ[T;T⁻¹] R (T (-1)) ^ n := by
        rw [← map_pow, T_pow, ← map_mul, ← T_add]
        congr 2
        ring
      rw [aeval_shiftEnd_X_sub_C, laurentQuantumBinomial_succ_succ', map_add, map_mul, map_mul, ht,
        Pi.smul_apply, smul_eq_mul, Units.val_mul, Units.val_mul, Units.val_mul, hw, hw, hw]
      ring
    rw [hE, map_smul, h, smul_zero]

/-- The functions `n ↦ uₖⁿ [n choose k]`, for units `uₖ` of a commutative `ℤ[v, v⁻¹]`-algebra, are
independent for large `n`: a linear relation between those with `k < M` that holds for all large `n`
is trivial. The units may be `1`. -/
theorem eq_zero_of_sum_mul_algebraMap_laurentQuantumBinomial_eq_zero {M n₀ : ℕ} {φ : ℕ → R}
    (u : ℕ → Rˣ) (h : ∀ n, n₀ ≤ n → ∑ k ∈ range M, φ k * ((u k : R) ^ n *
      algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomial n k)) = 0)
    {k : ℕ} (hk : k < M) : φ k = 0 := by
  let b (k n : ℕ) : R := (u k : R) ^ n * algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomial n k)
  choose p hp hpb using fun k => exists_aeval_shiftEnd_eq_zero k (u k)
  have hb (k : ℕ) : aeval (shiftEnd R) (p k) (b k) = 0 := hpb k
  -- The product of the operators for `k < M` kills the relation, which therefore holds for all `n`.
  have hall : ∑ k ∈ range M, φ k • b k = 0 := by
    refine (eq_zero_of_aeval_shiftEnd_eq_zero (prod_mem fun k (_ : k ∈ range M) => hp k) n₀ _
      fun n hn => by simpa [b] using h n hn).2 ?_
    rw [map_sum]
    refine sum_eq_zero fun k hk => ?_
    rw [map_smul, ← prod_erase_mul _ _ hk, map_mul, mul_apply_eq_comp, hb k, map_zero,
      smul_zero]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hk0 : ∑ j ∈ range M, φ j * b j k = 0 := by simpa using congrFun hall k
    rw [sum_eq_single_of_mem k (mem_range.2 hk) fun j _ hj => ?_] at hk0
    · simp only [b, laurentQuantumBinomial_self, map_one, mul_one] at hk0
      exact ((u k).isUnit.pow k).mul_left_eq_zero.1 hk0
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
    (φ := fun k => if k = a then (1 : R) else 0) (fun _ => 1)
    (fun n hn => by simp [h n hn]) (Nat.lt_succ_self a)

end TauCeti
