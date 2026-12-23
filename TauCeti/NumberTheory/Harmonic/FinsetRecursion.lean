/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Real
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.Inv
import TauCeti.NumberTheory.Harmonic.Basic

/-!
# A harmonic bound from a recursion over finite sets

Let `f` assign a value in `[0, ∞]` to each finite set, with `f ∅ = 0`. Suppose that each
nonempty subset `C` of a finite set `B` satisfies `#C * f C ≤ ∑ y ∈ C, f (C.erase y) + t`. Then
`f B ≤ t * H_#B`, where `H_k = 1 + 1/2 + ... + 1/k` is the harmonic number `harmonic k`.
The proof is an induction on `#B`: if each `f (B.erase y)` is at most `t * H_(k - 1)`, then
`k * f B ≤ k * t * H_(k - 1) + t = k * t * H_k`.

Dually, if each nonempty subset `C` of `B` satisfies `∑ y ∈ C, f (C.erase y) + t ≤ #C * f C`,
then `t * H_#B ≤ f B`, by the same induction with the inequalities reversed.

These recursions are the combinatorial steps of Matthews' upper and lower bounds on the mean cover
time of a Markov chain, where `f B` is the mean time to visit each state of `B`.

## Main statements

* `TauCeti.ofReal_harmonic_succ`: the recursion `H_(n + 1) = H_n + 1 / (n + 1)`, read in `ℝ≥0∞`.
* `TauCeti.le_mul_harmonic_card_of_card_mul_le_sum_erase`: the bound `f B ≤ t * H_#B`.
* `TauCeti.mul_harmonic_card_le_of_sum_erase_le_card_mul`: the bound `t * H_#B ≤ f B`.
-/

public section

open Finset
open scoped ENNReal

namespace TauCeti

/-- The harmonic number `H_(n + 1)`, read in `ℝ≥0∞`, is `H_n + 1 / (n + 1)`. -/
theorem ofReal_harmonic_succ (n : ℕ) :
    ENNReal.ofReal (harmonic (n + 1)) = ENNReal.ofReal (harmonic n) + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [harmonic_succ, Rat.cast_add,
    ENNReal.ofReal_add (Rat.cast_nonneg.mpr (harmonic_nonneg n)) (by positivity), Rat.cast_inv,
    Rat.cast_natCast, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]

/-- The inductive step shared by both harmonic bounds below: multiplying `t * H_(n + 1)` by
`n + 1` gives `(n + 1) * (t * H_n) + t`. -/
private theorem natCast_succ_mul_mul_ofReal_harmonic_succ (n : ℕ) (t : ℝ≥0∞) :
    ((n + 1 : ℕ) : ℝ≥0∞) * (t * ENNReal.ofReal (harmonic (n + 1))) =
      ((n + 1 : ℕ) : ℝ≥0∞) * (t * ENNReal.ofReal (harmonic n)) + t := by
  rw [ofReal_harmonic_succ, mul_add t, mul_add, mul_left_comm _ t ((n + 1 : ℕ) : ℝ≥0∞)⁻¹,
    ENNReal.mul_inv_cancel (by exact_mod_cast n.succ_ne_zero) (ENNReal.natCast_ne_top _), mul_one]

/-- **A harmonic bound from a recursion over finite sets.** If `f ∅ = 0` and every nonempty
subset `C` of a finite set `B` satisfies `#C * f C ≤ ∑ y ∈ C, f (C.erase y) + t`, then
`f B ≤ t * H_#B`. -/
theorem le_mul_harmonic_card_of_card_mul_le_sum_erase {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ≥0∞} {t : ℝ≥0∞} {B : Finset α} (h0 : f ∅ = 0)
    (h : ∀ C ⊆ B, C.Nonempty → (#C : ℝ≥0∞) * f C ≤ ∑ y ∈ C, f (C.erase y) + t) :
    f B ≤ t * ENNReal.ofReal (harmonic #B) := by
  suffices key : ∀ n : ℕ, ∀ C ⊆ B, #C = n → f C ≤ t * ENNReal.ofReal (harmonic n) from
    key _ B subset_rfl rfl
  intro n
  induction n with
  | zero =>
    intro C _ hC
    rw [card_eq_zero.mp hC, h0]
    exact zero_le
  | succ n ih =>
    intro C hCB hC
    have hne : C.Nonempty := card_pos.mp (by omega)
    have hsum : ∑ y ∈ C, f (C.erase y) ≤ ((n + 1 : ℕ) : ℝ≥0∞) * (t * ENNReal.ofReal (harmonic n)) :=
      calc ∑ y ∈ C, f (C.erase y) ≤ ∑ _y ∈ C, t * ENNReal.ofReal (harmonic n) :=
            sum_le_sum fun y hy => ih _ ((erase_subset y C).trans hCB)
              (by rw [card_erase_of_mem hy, hC, Nat.add_sub_cancel])
        _ = ((n + 1 : ℕ) : ℝ≥0∞) * (t * ENNReal.ofReal (harmonic n)) := by
            rw [sum_const, hC, nsmul_eq_mul]
    refine (ENNReal.mul_le_mul_iff_right (a := ((n + 1 : ℕ) : ℝ≥0∞))
      (by exact_mod_cast n.succ_ne_zero) (ENNReal.natCast_ne_top _)).mp ?_
    calc ((n + 1 : ℕ) : ℝ≥0∞) * f C ≤ ∑ y ∈ C, f (C.erase y) + t := by
          rw [← hC]
          exact h C hCB hne
      _ ≤ ((n + 1 : ℕ) : ℝ≥0∞) * (t * ENNReal.ofReal (harmonic n)) + t := by gcongr
      _ = ((n + 1 : ℕ) : ℝ≥0∞) * (t * ENNReal.ofReal (harmonic (n + 1))) :=
        (natCast_succ_mul_mul_ofReal_harmonic_succ n t).symm

/-- **A harmonic lower bound from a recursion over finite sets.** If every nonempty subset `C` of
a finite set `B` satisfies `∑ y ∈ C, f (C.erase y) + t ≤ #C * f C`, then `t * H_#B ≤ f B`. -/
theorem mul_harmonic_card_le_of_sum_erase_le_card_mul {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ≥0∞} {t : ℝ≥0∞} {B : Finset α}
    (h : ∀ C ⊆ B, C.Nonempty → ∑ y ∈ C, f (C.erase y) + t ≤ (#C : ℝ≥0∞) * f C) :
    t * ENNReal.ofReal (harmonic #B) ≤ f B := by
  suffices key : ∀ n : ℕ, ∀ C ⊆ B, #C = n → t * ENNReal.ofReal (harmonic n) ≤ f C from
    key _ B subset_rfl rfl
  intro n
  induction n with
  | zero =>
    intro C _ _
    simp
  | succ n ih =>
    intro C hCB hC
    have hsum : ((n + 1 : ℕ) : ℝ≥0∞) * (t * ENNReal.ofReal (harmonic n)) ≤ ∑ y ∈ C, f (C.erase y) :=
      calc ((n + 1 : ℕ) : ℝ≥0∞) * (t * ENNReal.ofReal (harmonic n))
          = ∑ _y ∈ C, t * ENNReal.ofReal (harmonic n) := by rw [sum_const, hC, nsmul_eq_mul]
        _ ≤ ∑ y ∈ C, f (C.erase y) :=
            sum_le_sum fun y hy => ih _ ((erase_subset y C).trans hCB)
              (by rw [card_erase_of_mem hy, hC, Nat.add_sub_cancel])
    refine (ENNReal.mul_le_mul_iff_right (a := ((n + 1 : ℕ) : ℝ≥0∞))
      (by exact_mod_cast n.succ_ne_zero) (ENNReal.natCast_ne_top _)).mp ?_
    calc ((n + 1 : ℕ) : ℝ≥0∞) * (t * ENNReal.ofReal (harmonic (n + 1)))
        = ((n + 1 : ℕ) : ℝ≥0∞) * (t * ENNReal.ofReal (harmonic n)) + t :=
          natCast_succ_mul_mul_ofReal_harmonic_succ n t
      _ ≤ ∑ y ∈ C, f (C.erase y) + t := by gcongr
      _ ≤ ((n + 1 : ℕ) : ℝ≥0∞) * f C := by
          rw [← hC]
          exact h C hCB (card_pos.mp (by omega))

end TauCeti
