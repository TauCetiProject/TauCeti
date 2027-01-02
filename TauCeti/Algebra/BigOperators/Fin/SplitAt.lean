/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Order.SuccPred.Fin

/-!
# Splitting products over `Fin`

For `i ≤ k`, a product over `Fin k` is the product over its first `i` indices times the product
over its last `k - i` indices (`Fin.prod_univ_eq_prod_mul_prod_of_le`). Mathlib's
`Fin.prod_univ_add` states this for a product over `Fin (a + b)`; the version here keeps the
index type `Fin k` and indexes the two pieces by `⟨a, _⟩` and `⟨i + b, _⟩`, the form in which
the pieces arise when a tuple on `Fin k` is cut after its first `i` entries.

`Fin.prod_Ioi_castSucc` splits off the last index of a strict upper interval in `Fin (n + 1)`.
The additive counterpart is `Fin.sum_Ioi_castSucc`. `Fin.prod_Ici_castSucc` splits off the first
index of an upper interval, with the additive counterpart `Fin.sum_Ici_castSucc`.
-/

public section

namespace Fin

/-- **A product over `Fin k` splits at any `i ≤ k`** into the product over the first `i` indices
and the product over the last `k - i` indices. -/
@[to_additive /-- **A sum over `Fin k` splits at any `i ≤ k`** into the sum over the first `i`
indices and the sum over the last `k - i` indices. -/]
theorem prod_univ_eq_prod_mul_prod_of_le {M : Type*} [CommMonoid M] {k i : ℕ} (hi : i ≤ k)
    (f : Fin k → M) :
    ∏ j, f j = (∏ a : Fin i, f ⟨a, by omega⟩) * ∏ b : Fin (k - i), f ⟨i + b, by omega⟩ := by
  rw [← prod_congr' f (Nat.add_sub_cancel' hi), prod_univ_add]
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun a _ => congrArg f (Fin.ext (by simp)))
    (Finset.prod_congr rfl fun b _ => congrArg f (Fin.ext (by simp)))

/-- A product over the indices of `Fin (n + 1)` above `j.castSucc` splits off its last index. -/
@[to_additive /-- A sum over the indices of `Fin (n + 1)` above `j.castSucc` splits off the last
index. -/]
theorem prod_Ioi_castSucc {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin (n + 1) → M) (j : Fin n) :
    ∏ l ∈ Finset.Ioi j.castSucc, f l = f (last n) * ∏ l ∈ Finset.Ioi j, f l.castSucc := by
  simp [← Finset.filter_lt_eq_Ioi, Finset.prod_filter, prod_univ_castSucc, mul_comm]

/-- The product of the entries of a tuple from the index `i.castSucc` on is the entry at this index
times the product of the later ones. -/
@[to_additive /-- The sum of the entries of a tuple from the index `i.castSucc` on is the entry at
this index plus the sum of the later ones. -/]
theorem prod_Ici_castSucc {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin (n + 1) → M) (i : Fin n) :
    ∏ l ∈ Finset.Ici i.castSucc, f l = f i.castSucc * ∏ l ∈ Finset.Ici i.succ, f l := by
  rw [← Finset.mul_prod_Ioi_eq_prod_Ici, ← orderSucc_castSucc,
    Finset.Ici_succ_eq_Ioi_of_not_isMax (by simp [isMax_iff_eq_top, top_eq_last])]

end Fin
