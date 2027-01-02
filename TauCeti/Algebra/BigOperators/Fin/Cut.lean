/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Tactic.FinCases

/-!
# Sums over the cuts of a tuple in two blocks

The structure relations of `A∞` algebras, modules and bimodules are sums over the ways of cutting a
tuple `a₁, …, aₙ` in two consecutive blocks. `TauCeti.sum_cut_zero` to `TauCeti.sum_cut_four` write
out such sums for `n ≤ 4`, with the two blocks as explicit tuples `![a₁, …, aₖ]` and
`![aₖ₊₁, …, aₙ]`. When the summand vanishes on blocks of length at least three these are all the
sums that are not trivially zero (`TauCeti.sum_cut_eq_zero`).

## Main results

* `TauCeti.sum_cut_zero`, `TauCeti.sum_cut_one`, `TauCeti.sum_cut_two`, `TauCeti.sum_cut_three`,
  `TauCeti.sum_cut_four`: the sums over the cuts of a tuple of length at most four.
* `TauCeti.sum_cut_eq_zero`: the sum vanishes for a tuple of length at least five if the summand
  vanishes on blocks of length at least three.
-/

public section

namespace TauCeti

variable {A V : Type*} [AddCommMonoid V] (F : (i j : ℕ) → (Fin i → A) → (Fin j → A) → V)

/-- The only cut of the empty tuple. -/
theorem sum_cut_zero (a : Fin 0 → A) :
    ∑ k : Fin 1, F k (0 - k) (fun l => a ⟨l, l.isLt.trans_le k.is_le⟩)
      (fun l => a ⟨k + l, lt_tsub_iff_left.mp l.isLt⟩) = F 0 0 ![] ![] := by
  rw [Fin.sum_univ_one]
  exact congrArg₂ (F 0 0) (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- The two cuts of a tuple of length one. -/
theorem sum_cut_one (a : Fin 1 → A) :
    ∑ k : Fin 2, F k (1 - k) (fun l => a ⟨l, l.isLt.trans_le k.is_le⟩)
      (fun l => a ⟨k + l, lt_tsub_iff_left.mp l.isLt⟩) =
        F 0 1 ![] ![a 0] + F 1 0 ![a 0] ![] := by
  rw [Fin.sum_univ_two]
  refine congrArg₂ _ (congrArg₂ (F 0 1) (Subsingleton.elim _ _) ?_)
    (congrArg₂ (F 1 0) ?_ (Subsingleton.elim _ _)) <;>
    exact funext fun l => by fin_cases l; rfl

/-- The three cuts of a tuple of length two. -/
theorem sum_cut_two (a : Fin 2 → A) :
    ∑ k : Fin 3, F k (2 - k) (fun l => a ⟨l, l.isLt.trans_le k.is_le⟩)
      (fun l => a ⟨k + l, lt_tsub_iff_left.mp l.isLt⟩) =
        F 0 2 ![] ![a 0, a 1] + F 1 1 ![a 0] ![a 1] + F 2 0 ![a 0, a 1] ![] := by
  rw [Fin.sum_univ_three]
  refine congrArg₂ _ (congrArg₂ _ (congrArg₂ (F 0 2) ?_ ?_) (congrArg₂ (F 1 1) ?_ ?_))
    (congrArg₂ (F 2 0) ?_ ?_) <;>
    exact funext fun l => by fin_cases l <;> rfl

/-- The four cuts of a tuple of length three. -/
theorem sum_cut_three (a : Fin 3 → A) :
    ∑ k : Fin 4, F k (3 - k) (fun l => a ⟨l, l.isLt.trans_le k.is_le⟩)
      (fun l => a ⟨k + l, lt_tsub_iff_left.mp l.isLt⟩) =
        F 0 3 ![] ![a 0, a 1, a 2] + F 1 2 ![a 0] ![a 1, a 2] + F 2 1 ![a 0, a 1] ![a 2] +
          F 3 0 ![a 0, a 1, a 2] ![] := by
  rw [Fin.sum_univ_four]
  refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ (congrArg₂ (F 0 3) ?_ ?_)
    (congrArg₂ (F 1 2) ?_ ?_)) (congrArg₂ (F 2 1) ?_ ?_)) (congrArg₂ (F 3 0) ?_ ?_) <;>
    exact funext fun l => by fin_cases l <;> rfl

/-- The five cuts of a tuple of length four. -/
theorem sum_cut_four (a : Fin 4 → A) :
    ∑ k : Fin 5, F k (4 - k) (fun l => a ⟨l, l.isLt.trans_le k.is_le⟩)
      (fun l => a ⟨k + l, lt_tsub_iff_left.mp l.isLt⟩) =
        F 0 4 ![] ![a 0, a 1, a 2, a 3] + F 1 3 ![a 0] ![a 1, a 2, a 3] +
          F 2 2 ![a 0, a 1] ![a 2, a 3] + F 3 1 ![a 0, a 1, a 2] ![a 3] +
          F 4 0 ![a 0, a 1, a 2, a 3] ![] := by
  rw [Fin.sum_univ_five]
  refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ (congrArg₂ _ (congrArg₂ (F 0 4) ?_ ?_)
    (congrArg₂ (F 1 3) ?_ ?_)) (congrArg₂ (F 2 2) ?_ ?_)) (congrArg₂ (F 3 1) ?_ ?_))
    (congrArg₂ (F 4 0) ?_ ?_) <;>
    exact funext fun l => by fin_cases l <;> rfl

/-- If the summand vanishes whenever one of the blocks has length at least three, the sum over the
cuts of a tuple of length at least five vanishes. -/
theorem sum_cut_eq_zero (hF₁ : ∀ i j b b', 3 ≤ i → F i j b b' = 0)
    (hF₂ : ∀ i j b b', 3 ≤ j → F i j b b' = 0) {n : ℕ} (hn : 5 ≤ n) (a : Fin n → A) :
    ∑ k : Fin (n + 1), F k (n - k) (fun l => a ⟨l, l.isLt.trans_le k.is_le⟩)
      (fun l => a ⟨k + l, lt_tsub_iff_left.mp l.isLt⟩) = 0 :=
  Finset.sum_eq_zero fun k _ => by
    rcases le_or_gt 3 (k : ℕ) with hk | hk
    · exact hF₁ _ _ _ _ hk
    · exact hF₂ _ _ _ _ (by omega)

end TauCeti
