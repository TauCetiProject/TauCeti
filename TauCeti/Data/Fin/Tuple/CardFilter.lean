/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Counting by the first index of `Fin (n + 1)`

This file splits two finite counts at the first index `0 : Fin (n + 1)`.

* `Fin.card_filter_eq_ite_add_card_filter_succ`: the number of `t ∈ S` with `P t`, for
  `S : Finset (Fin (n + 1))`, is the contribution of `0` plus the number of `t : Fin n` with
  `t.succ ∈ S` and `P t.succ`.
* `Fin.card_filter_eq_sum_card_filter_cons`: the number of tuples `ω : Fin (n + 1) → α` with
  `P ω` is the sum over the first entry `a` of the number of tuples `ω' : Fin n → α` with
  `P (Fin.cons a ω')`.
-/

public section

open Finset

namespace Fin

/-- Split a filtered count over `S : Finset (Fin (n + 1))` at the index `0`. -/
theorem card_filter_eq_ite_add_card_filter_succ {n : ℕ} (S : Finset (Fin (n + 1)))
    (P : Fin (n + 1) → Prop) [DecidablePred P] :
    #{t ∈ S | P t} =
      (if 0 ∈ S ∧ P 0 then 1 else 0) + #{t ∈ ({t | t.succ ∈ S} : Finset (Fin n)) | P t.succ} := by
  conv_lhs => rw [← filter_univ_mem S]
  rw [filter_filter, card_filter_univ_succ', filter_filter]

/-- Count the tuples `ω : Fin (n + 1) → α` with `P ω` by their first entry. -/
theorem card_filter_eq_sum_card_filter_cons {n : ℕ} {α : Type*} [Fintype α]
    (P : (Fin (n + 1) → α) → Prop) [DecidablePred P] :
    #{ω | P ω} = ∑ a, #{ω' : Fin n → α | P (Fin.cons a ω')} := by
  simp only [card_filter]
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (consEquiv fun _ => α) _ _ fun _ => rfl).symm

end Fin
