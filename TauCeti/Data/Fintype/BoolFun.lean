/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum

/-!
# Sums over Boolean functions by the number of `true` values

A function `x : ι → Bool` on a finite type is the indicator of the finset `{i | x i = true}`, so
exactly `C(card ι, k)` such functions take the value `true` at `k` points. Consequently a sum
over all Boolean functions of a quantity that depends only on the number of `true` values
reduces to a sum over that number, weighted by binomial coefficients
(`Fintype.sum_apply_card_filter_eq_true`). This is the Boolean-function form of Mathlib's
`Finset.sum_powerset_apply_card`. Configurations of `±1` spins are Boolean functions, and their
total spin depends only on this count, so the identity groups the configurations of a mean-field
model by their magnetisation.

The functions with `k` values `true` that are `true` on a fixed finset `T` correspond to the
`k`-element finsets that contain `T` (`Fintype.card_filter_card_eq_true_and_forall_mem`).
-/

public section

open Finset

namespace Fintype

/-- A sum over all Boolean functions `x : ι → Bool` of a quantity depending only on the number of
`true` values is the sum over that number `k`, weighted by the number `C(card ι, k)` of functions
with exactly `k` such values. -/
theorem sum_apply_card_filter_eq_true {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (f : ℕ → M) :
    ∑ x : ι → Bool, f #{i | x i = true} =
      ∑ k ∈ range (card ι + 1), (card ι).choose k • f k := by
  rw [← card_univ, ← sum_powerset_apply_card, powerset_univ]
  exact sum_nbij' (fun x : ι → Bool ↦ ({i | x i = true} : Finset ι)) (fun s i ↦ decide (i ∈ s))
    (by simp) (by simp)
    (fun x _ ↦ by ext i; simp) (fun s _ ↦ by ext i; simp) fun _ _ ↦ rfl

/-- The Boolean functions `x : ι → Bool` with exactly `k` values `true` that are `true` at every
point of `T` correspond to the `k`-element finsets that contain `T`: there are
`C(card ι - #T, k - #T)` of them when `#T ≤ k`. -/
theorem card_filter_card_eq_true_and_forall_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Finset ι) {k : ℕ} (hk : #T ≤ k) :
    #{x : ι → Bool | #{i | x i = true} = k ∧ ∀ i ∈ T, x i = true} =
      (card ι - #T).choose (k - #T) := by
  rw [← card_univ, ← card_filter_powersetCard_subset T univ k (subset_univ T) hk]
  refine card_nbij' (fun x : ι → Bool ↦ ({i | x i = true} : Finset ι))
    (fun u i ↦ decide (i ∈ u)) (fun x hx ↦ ?_) (fun u hu ↦ ?_)
    (fun x _ ↦ by ext i; simp) (fun u _ ↦ by ext i; simp)
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
    have hT : T ⊆ ({i | x i = true} : Finset ι) := fun i hi ↦ by simpa using hx.2 i hi
    simp [mem_powersetCard, hx.1, hT]
  · simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_ofPred_eq] at hu
    simpa [hu.1] using fun i hi ↦ hu.2 hi

end Fintype
