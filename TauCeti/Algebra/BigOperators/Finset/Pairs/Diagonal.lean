/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Finset.Pairs

/-!
# Double sums split along the diagonal

A double sum over `Fin n × Fin n` is the sum over the strictly upper positions `i < j` of the term
at `(i, j)` plus the term at `(j, i)`, plus the sum over the diagonal. The function need not be
symmetric.

## Main result

* `TauCeti.sum_sum_eq_sum_finStrictUpper_add_diag`.
-/

public section

open Finset

namespace TauCeti

/-- A double sum over `Fin n` splits into the strictly upper positions, their reflections and the
diagonal. -/
theorem sum_sum_eq_sum_finStrictUpper_add_diag {M : Type*} [AddCommMonoid M] {n : ℕ}
    (f : Fin n → Fin n → M) :
    ∑ i, ∑ j, f i j =
      ∑ u : FinStrictUpper n, (f u.val.1 u.val.2 + f u.val.2 u.val.1) + ∑ i, f i i := by
  rw [← Fintype.sum_prod_type', ← univ_product_univ, ← diag_union_offDiag,
    sum_union (disjoint_diag_offDiag _), sum_diag, sum_offDiag_eq_sum_lt_add_swap, add_comm]
  congr 1
  exact sum_subtype _ (by simp) fun p : Fin n × Fin n ↦ f p.1 p.2 + f p.2 p.1

end TauCeti
