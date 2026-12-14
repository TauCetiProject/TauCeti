/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Powerset

/-!
# Permutations with a given number of fixed points

A permutation of a finite type `α` with fixed-point set exactly `S` is a derangement of the
complement of `S`. So there are `numDerangements (card α - #S)` such permutations, and the number
of permutations of `α` with exactly `j` fixed points is `(card α).choose j` times
`numDerangements (card α - j)`. Divided by `(card α)!`, these counts give the law of the number
of fixed points of a uniformly random permutation.

## Main statements

* `card_filter_fixedPoints_eq_numDerangements`: the number of permutations whose set of fixed
  points is exactly `S` is `numDerangements (card α - #S)`.
* `card_filter_card_fixedPoints_eq`: the number of permutations with exactly `j` fixed points is
  `(card α).choose j * numDerangements (card α - j)`; it is `0` for `j > card α`.
-/

public section

open Equiv Finset

namespace TauCeti

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The permutations of a finite type whose set of fixed points is exactly `S` are counted by the
derangements of the complement of `S`. -/
theorem card_filter_fixedPoints_eq_numDerangements (S : Finset α) :
    #{σ : Perm α | ({x | σ x = x} : Finset α) = S} = numDerangements (Fintype.card α - #S) := by
  calc #{σ : Perm α | ({x | σ x = x} : Finset α) = S}
      = Fintype.card {σ : Perm α // ∀ a, ¬a ∉ S ↔ a ∈ Function.fixedPoints σ} := by
        rw [Fintype.card_subtype]
        refine congrArg card (filter_congr fun σ _ => ?_)
        simp [Finset.ext_iff, Function.IsFixedPt, Iff.comm]
    _ = Fintype.card (derangements {a // a ∉ S}) :=
        (Fintype.card_congr (derangements.subtypeEquiv _)).symm
    _ = numDerangements (Fintype.card α - #S) := by
        rw [card_derangements_eq_numDerangements]
        simp

/-- Count permutations whose fixed-point set belongs to a prescribed family. Different
members of the family may have different sizes. -/
theorem card_filter_fixedPoints_mem (F : Finset (Finset α)) :
    #{σ : Perm α | ({x | σ x = x} : Finset α) ∈ F} =
      ∑ S ∈ F, numDerangements (Fintype.card α - #S) := by
  have hmaps : (({σ : Perm α | ({x | σ x = x} : Finset α) ∈ F} : Finset (Perm α)) :
      Set (Perm α)).MapsTo (fun σ ↦ ({x | σ x = x} : Finset α)) F :=
    fun σ hσ ↦ (mem_filter.mp hσ).2
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun S hS ↦ ?_
  rw [filter_filter, ← card_filter_fixedPoints_eq_numDerangements]
  exact congrArg card (filter_congr fun σ _ ↦ and_iff_right_of_imp fun h ↦ h.symm ▸ hS)

/-- The number of permutations of a finite type `α` with exactly `j` fixed points is
`(card α).choose j * numDerangements (card α - j)`. It is `0` for `j > card α`. -/
theorem card_filter_card_fixedPoints_eq (j : ℕ) :
    #{σ : Perm α | #{x | σ x = x} = j} =
      (Fintype.card α).choose j * numDerangements (Fintype.card α - j) := by
  have h := card_filter_fixedPoints_mem (powersetCard j (univ : Finset α))
  have he (S : Finset α) (hS : S ∈ powersetCard j univ) :
      numDerangements (Fintype.card α - #S) = numDerangements (Fintype.card α - j) := by
    rw [mem_powersetCard_univ.mp hS]
  rw [sum_congr rfl he, sum_const, card_powersetCard, card_univ, smul_eq_mul] at h
  simpa only [mem_powersetCard_univ] using h

end TauCeti
