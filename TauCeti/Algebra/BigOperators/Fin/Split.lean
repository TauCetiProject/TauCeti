/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin

/-!
# Splitting a product over `Fin n` at an index `k ≤ n`

A product over `Fin n` is the product over its first `k` indices times the product over its last
`n - k` indices, for any `k ≤ n` (`Fin.prod_univ_eq_prod_mul_prod_of_le`, additively
`Fin.sum_univ_eq_sum_add_sum_of_le`). This is `Fin.prod_univ_add` for a tuple on `Fin n` rather
than on `Fin (k + (n - k))`, with the indices of the two blocks written as natural numbers.
-/

public section

namespace Fin

/-- A product over `Fin n` splits at `k ≤ n` into the products over the first `k` indices and over
the last `n - k` indices. -/
@[to_additive /-- A sum over `Fin n` splits at `k ≤ n` into the sums over the first `k` indices
and over the last `n - k` indices. -/]
theorem prod_univ_eq_prod_mul_prod_of_le {M : Type*} [CommMonoid M] {n k : ℕ} (f : Fin n → M)
    (hk : k ≤ n) :
    ∏ i, f i = (∏ i : Fin k, f ⟨i, by omega⟩) * ∏ i : Fin (n - k), f ⟨k + i, by omega⟩ := by
  rw [← prod_congr' f (Nat.add_sub_cancel' hk), prod_univ_add]
  refine congrArg₂ (· * ·) ?_ ?_ <;>
    exact Finset.prod_congr rfl fun i _ ↦ congrArg f (Fin.ext (by simp))

end Fin
