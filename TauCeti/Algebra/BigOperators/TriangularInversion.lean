/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Inversion of lower-triangular transforms of sequences

Let `v` be a lower-triangular array indexed by `ℕ × ℕ` and `u` an array with `u v = 1` on and
below the diagonal, as infinite matrices. If a sequence `b` is the transform
`bₙ = ∑_{k ≤ n} v(n, k) aₖ` of a sequence `a`, then `a` is recovered as
`aₙ = ∑_{k ≤ n} u(n, k) bₖ`. Stirling inversion, `TauCeti.forall_eq_sum_stirlingSecond_iff`, is an
instance.

## Main results

* `Finset.eq_sum_of_eq_sum_of_lowerTriangular`: the inversion formula.
-/

public section

namespace Finset

/-- **Inversion for a pair of lower-triangular arrays**: if `∑_{k ≤ n} u(n, k) v(k, m) = δₙₘ` for
`m ≤ n` and `v(k, j) = 0` for `k < j`, then `bₙ = ∑_{k ≤ n} v(n, k) aₖ` for all `n` gives
`aₙ = ∑_{k ≤ n} u(n, k) bₖ` for all `n`. -/
theorem eq_sum_of_eq_sum_of_lowerTriangular {R : Type*} [Semiring R] {u v : ℕ → ℕ → R}
    (hv : ∀ k j, k < j → v k j = 0)
    (huv : ∀ n m, m ≤ n → ∑ k ∈ range (n + 1), u n k * v k m = if n = m then 1 else 0)
    {a b : ℕ → R} (h : ∀ n, b n = ∑ k ∈ range (n + 1), v n k * a k) (n : ℕ) :
    a n = ∑ k ∈ range (n + 1), u n k * b k := by
  -- Extend each inner sum to `range (n + 1)`, interchange the sums and apply `huv`.
  have hext (k : ℕ) (hk : k ∈ range (n + 1)) :
      ∑ j ∈ range (k + 1), v k j * a j = ∑ j ∈ range (n + 1), v k j * a j := by
    refine sum_subset (range_subset_range.mpr (mem_range.mp hk)) fun j _ hj ↦ ?_
    rw [hv k j (Nat.add_one_le_iff.mp (not_lt.mp fun h ↦ hj (mem_range.mpr h))), zero_mul]
  simp_rw [h]
  rw [sum_congr rfl fun k hk ↦ by rw [hext k hk]]
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul]
  rw [sum_congr rfl fun j hj ↦ by rw [huv n j (Nat.lt_succ_iff.mp (mem_range.mp hj))]]
  simp

end Finset
