/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Descartes quadruples

The two possible bends completing three fixed bends are exchanged by an involution.
It preserves the Descartes form over any commutative ring. Over the reals it also
preserves the positive sheet of the null cone.
-/

@[expose] public section

open Finset

namespace Apollonian

variable {R : Type*} [CommRing R]

/-- The Descartes form, with the square of the sum taken positively. -/
def descartesForm (a : Fin 4 → R) : R :=
  (∑ i, a i) ^ 2 - 2 * ∑ i, a i ^ 2

/-- Replace one bend by twice the sum of the remaining bends minus the old bend. -/
def swapBend (i : Fin 4) (a : Fin 4 → R) : Fin 4 → R :=
  Function.update a i (2 * ∑ j ∈ univ.erase i, a j - a i)

@[simp]
theorem swapBend_self (i : Fin 4) (a : Fin 4 → R) :
    swapBend i a i = 2 * ∑ j ∈ univ.erase i, a j - a i :=
  Function.update_self ..

@[simp]
theorem swapBend_of_ne {i j : Fin 4} (h : j ≠ i) (a : Fin 4 → R) :
    swapBend i a j = a j :=
  Function.update_of_ne h ..

private theorem sum_erase_swapBend (i : Fin 4) (a : Fin 4 → R) (f : R → R) :
    ∑ j ∈ univ.erase i, f (swapBend i a j) = ∑ j ∈ univ.erase i, f (a j) :=
  sum_congr rfl fun j hj => by rw [swapBend_of_ne (mem_erase.mp hj).1]

@[simp]
theorem swapBend_swapBend (i : Fin 4) (a : Fin 4 → R) :
    swapBend i (swapBend i a) = a := by
  funext j
  by_cases h : j = i
  · subst j
    rw [swapBend_self, swapBend_self, sum_erase_swapBend i a (fun x => x)]
    exact sub_sub_cancel ..
  · simp [h]

/-- Exchanging roots in one coordinate preserves every level of the form. -/
@[simp]
theorem descartesForm_swapBend (i : Fin 4) (a : Fin 4 → R) :
    descartesForm (swapBend i a) = descartesForm a := by
  unfold descartesForm
  rw [← add_sum_erase _ (swapBend i a) (mem_univ i),
    ← add_sum_erase _ (fun j => swapBend i a j ^ 2) (mem_univ i),
    sum_erase_swapBend i a (fun x => x), sum_erase_swapBend i a (· ^ 2),
    ← add_sum_erase _ a (mem_univ i), ← add_sum_erase _ (fun j => a j ^ 2) (mem_univ i),
    swapBend_self]
  ring

@[simp]
theorem descartesForm_neg (a : Fin 4 → R) : descartesForm (-a) = descartesForm a := by
  simp [descartesForm, sum_neg_distrib]

/-- A real solution of the Descartes equation with positive total bend. -/
def IsDescartesQuadruple (a : Fin 4 → ℝ) : Prop :=
  descartesForm a = 0 ∧ 0 < ∑ i, a i

/-- The reflected total is three times the original total minus four times the
chosen bend. Its positivity follows from the bound on a single squared bend. -/
theorem IsDescartesQuadruple.swapBend {a : Fin 4 → ℝ} (ha : IsDescartesQuadruple a)
    (i : Fin 4) : IsDescartesQuadruple (Apollonian.swapBend i a) := by
  refine ⟨(descartesForm_swapBend i a).trans ha.1, ?_⟩
  have bound : a i ^ 2 ≤ ∑ j, a j ^ 2 :=
    single_le_sum (f := fun j => a j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
  have eq := sub_eq_zero.mp ha.1
  have pos := ha.2
  rw [← add_sum_erase _ (Apollonian.swapBend i a) (mem_univ i),
    Apollonian.swapBend_self, sum_erase_swapBend i a (fun x => x)]
  have total := add_sum_erase univ a (mem_univ i)
  by_contra! hn
  have h : 3 * (∑ j, a j) ≤ 4 * a i := by linarith
  have hsq := mul_self_le_mul_self (by linarith) h
  nlinarith [sq_pos_of_pos pos]

/-- Exactly one orientation has positive total for a null vector of nonzero sum. -/
theorem isDescartesQuadruple_neg_iff {a : Fin 4 → ℝ} (hq : descartesForm a = 0)
    (hs : ∑ i, a i ≠ 0) : IsDescartesQuadruple (-a) ↔ ¬ IsDescartesQuadruple a := by
  simp [IsDescartesQuadruple, hq, sum_neg_distrib, lt_iff_le_and_ne, hs, Ne.symm hs]

end Apollonian
