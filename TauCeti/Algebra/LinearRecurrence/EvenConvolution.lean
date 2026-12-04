/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Recurrences from convolutions in steps of two

Let `A`, `B` and `S` be sequences in a commutative ring with
`A n = ∑_{j ≤ n/2} B j * S (n - 2j)` for every `n`: in the language of generating functions,
`∑ A n u ^ n = (∑ B j u ^ (2j)) (∑ S n u ^ n)`. This is the shape of a count sorted by a square
factor, such as the sum of a multiplicative weight over the monic polynomials of degree `n`
written as `e ^ 2 * d` with `d` squarefree. When `B` is geometric with ratio `q` from some index
on, `A (n + 2) - q A n` involves only a bounded window of values of `S`, which turns the
convolution into a recurrence for `S`.

## Main results

* `TauCeti.sub_mul_eq_of_eq_sum`: if `B (j + 1) = q B j` for `j ≥ m`, then `A (n + 2) - q A n`
  involves `S` only in the degrees `n + 2, n, …, n + 2 - 2m`.
* `TauCeti.eq_add_sub_of_eq_sum`: for `B = 1, q - 1, q (q - 1), q ^ 2 (q - 1), …`,
  `S (n + 2) = S n + A (n + 2) - q A n`.
* `TauCeti.eq_add_mul_sub_of_add_four_eq`: the solutions of `S (n + 4) = 2 S (n + 2) - S n` are
  arithmetic progressions on the even and on the odd indices.
-/

public section

open Finset

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- **Inverting a convolution in steps of two.** If `A n = ∑_{j ≤ n/2} B j * S (n - 2j)` for all
`n` and `B` is geometric with ratio `q` from the index `m` on, then `A (n + 2) - q A n` only
involves `S` in the degrees `n + 2, n, …, n + 2 - 2m`. -/
theorem sub_mul_eq_of_eq_sum {A B S : ℕ → R} {q : R} {m : ℕ}
    (hA : ∀ n, A n = ∑ j ∈ range (n / 2 + 1), B j * S (n - 2 * j))
    (hB : ∀ j, m ≤ j → B (j + 1) = q * B j) {n : ℕ} (hn : 2 * m ≤ n + 2) :
    A (n + 2) - q * A n =
      B 0 * S (n + 2) + ∑ j ∈ range m, (B (j + 1) - q * B j) * S (n - 2 * j) := by
  -- The index `n + 2 - 2 (j + 1)` of the shifted sum is `n - 2j`.
  have hidx (j : ℕ) : n + 2 - 2 * (j + 1) = n - 2 * j := by
    rw [mul_add, mul_one, Nat.add_sub_add_right]
  rw [hA, hA, Nat.add_div_right n two_pos, sum_range_succ', mul_sum, Nat.mul_zero, Nat.sub_zero,
    add_sub_right_comm, ← sum_sub_distrib, add_comm]
  congr 1
  refine (sum_subset (range_subset_range.2 (by omega)) fun j _ hjm ↦ ?_).symm.trans
    (sum_congr rfl fun j _ ↦ ?_)
  · rw [hB j (by simpa using hjm), hidx]
    ring
  · rw [hidx]
    ring

/-- The case `B = 1, q - 1, q (q - 1), q ^ 2 (q - 1), …` of `TauCeti.sub_mul_eq_of_eq_sum`, the
coefficients of `(1 - u²) / (1 - q u²)`: then `S (n + 2) - S n = A (n + 2) - q A n`. -/
theorem eq_add_sub_of_eq_sum {A B S : ℕ → R} {q : R}
    (hA : ∀ n, A n = ∑ j ∈ range (n / 2 + 1), B j * S (n - 2 * j)) (hB0 : B 0 = 1)
    (hB : ∀ n, B (n + 1) = q ^ n * (q - 1)) (n : ℕ) :
    S (n + 2) = S n + A (n + 2) - q * A n := by
  have h := sub_mul_eq_of_eq_sum (m := 1) hA (fun j hj ↦ by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [hB, hB]
    ring) (n := n) (by omega)
  rw [sum_range_one, hB0, hB] at h
  simp only [Nat.mul_zero, Nat.sub_zero, pow_zero, one_mul] at h
  linear_combination -h

/-- **Solutions of `S (n + 4) = 2 S (n + 2) - S n`.** The characteristic polynomial is
`(X ^ 2 - 1) ^ 2`, and the solutions are the sequences whose values at the even and at the odd
indices are arithmetic progressions: `S (2k) = S 0 + k (S 2 - S 0)` and
`S (2k + 1) = S 1 + k (S 3 - S 1)`. -/
theorem eq_add_mul_sub_of_add_four_eq {S : ℕ → R} (hrec : ∀ n, S (n + 4) = 2 * S (n + 2) - S n)
    (k : ℕ) :
    S (2 * k) = S 0 + k * (S 2 - S 0) ∧ S (2 * k + 1) = S 1 + k * (S 3 - S 1) := by
  -- Induct on `k`, carrying the closed forms at the indices `2k, …, 2k + 3`.
  suffices h : ∀ k : ℕ,
      (S (2 * k) = S 0 + k * (S 2 - S 0) ∧ S (2 * k + 1) = S 1 + k * (S 3 - S 1)) ∧
        S (2 * k + 2) = S 0 + (k + 1) * (S 2 - S 0) ∧
          S (2 * k + 3) = S 1 + (k + 1) * (S 3 - S 1) from (h k).1
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    -- The indices `2 (k + 1) + 2` and `2 (k + 1) + 3` are those of `hrec (2k)` and
    -- `hrec (2k + 1)`.
    have h₀ : 2 * (k + 1) + 2 = 2 * k + 4 := by ring
    have h₁ : 2 * (k + 1) + 3 = 2 * k + 1 + 4 := by ring
    have h₂ : 2 * k + 1 + 2 = 2 * k + 3 := by ring
    refine ⟨by push_cast; exact ⟨by linear_combination ih.2.1, by linear_combination ih.2.2⟩, ?_⟩
    rw [h₀, h₁, hrec, hrec, h₂, ih.1.1, ih.1.2, ih.2.1, ih.2.2]
    push_cast
    exact ⟨by ring, by ring⟩

end TauCeti
