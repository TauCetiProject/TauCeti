/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-!
# Descartes quadruples

Given three fixed bends, the involution sends a completion to another, possibly identical,
completion.
It preserves the Descartes form over any ring. Over the reals it also
preserves the positive sheet of the null cone.
-/

public section

open Finset

namespace TauCeti.Apollonian

variable {R : Type*} [Ring R]

/-- The Descartes form, with the square of the sum taken positively. -/
def descartesForm (a : Fin 4 → R) : R :=
  (∑ i, a i) ^ 2 - 2 * ∑ i, a i ^ 2

/-- Expand the form as a difference of quadratic expressions. -/
theorem descartesForm_def (a : Fin 4 → R) :
    descartesForm a = (∑ i, a i) ^ 2 - 2 * ∑ i, a i ^ 2 := (rfl)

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

/-- Exchanging the same bend twice restores the original quadruple. -/
@[simp]
theorem swapBend_swapBend (i : Fin 4) (a : Fin 4 → R) :
    swapBend i (swapBend i a) = a := by
  funext j
  by_cases h : j = i
  · subst j
    rw [swapBend_self, swapBend_self]
    unfold swapBend
    rw [sum_update_of_notMem (notMem_erase i univ)]
    exact sub_sub_cancel ..
  · simp [h]

/-- Exchanging roots in one coordinate preserves every level of the form. -/
@[simp]
theorem descartesForm_swapBend (i : Fin 4) (a : Fin 4 → R) :
    descartesForm (swapBend i a) = descartesForm a := by
  unfold descartesForm swapBend
  simp only [Function.apply_update (fun (_ : Fin 4) (x : R) => x ^ 2) a i,
    sum_update_of_mem (mem_univ i), sdiff_singleton_eq_erase]
  rw [← add_sum_erase _ a (mem_univ i), ← add_sum_erase _ (fun j => a j ^ 2) (mem_univ i)]
  noncomm_ring

/-- Simultaneously negating all bends preserves the Descartes form. -/
@[simp]
theorem descartesForm_neg (a : Fin 4 → R) : descartesForm (-a) = descartesForm a := by
  simp [descartesForm, sum_neg_distrib]

/-- A real solution of the Descartes equation with positive total bend. -/
def IsDescartesQuadruple (a : Fin 4 → ℝ) : Prop :=
  descartesForm a = 0 ∧ 0 < ∑ i, a i

/-- The two conditions defining the positive sheet of the Descartes cone. -/
theorem isDescartesQuadruple_iff {a : Fin 4 → ℝ} :
    IsDescartesQuadruple a ↔ descartesForm a = 0 ∧ 0 < ∑ i, a i := Iff.rfl

/-- Exchanging any bend of a Descartes quadruple yields a Descartes quadruple. -/
theorem IsDescartesQuadruple.swapBend {a : Fin 4 → ℝ} (ha : IsDescartesQuadruple a)
    (i : Fin 4) : IsDescartesQuadruple (Apollonian.swapBend i a) := by
  refine ⟨(descartesForm_swapBend i a).trans ha.1, ?_⟩
  have bound : a i ^ 2 ≤ ∑ j, a j ^ 2 :=
    single_le_sum (f := fun j => a j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
  have eq := sub_eq_zero.mp ha.1
  have pos := ha.2
  unfold Apollonian.swapBend
  rw [sum_update_of_mem (mem_univ i), sdiff_singleton_eq_erase]
  have total := add_sum_erase univ a (mem_univ i)
  by_contra! hn
  have h : 3 * (∑ j, a j) ≤ 4 * a i := by linarith
  have hsq := mul_self_le_mul_self (by linarith) h
  nlinarith [sq_pos_of_pos pos]

/-- A bend exchange preserves and reflects membership in the positive sheet. -/
@[simp]
theorem isDescartesQuadruple_swapBend_iff (i : Fin 4) {a : Fin 4 → ℝ} :
    IsDescartesQuadruple (swapBend i a) ↔ IsDescartesQuadruple a :=
  ⟨fun h => by simpa using h.swapBend i, fun h => h.swapBend i⟩

/-- Exactly one orientation has positive total for a null vector of nonzero sum. -/
theorem isDescartesQuadruple_neg_iff {a : Fin 4 → ℝ} (hq : descartesForm a = 0)
    (hs : ∑ i, a i ≠ 0) : IsDescartesQuadruple (-a) ↔ ¬ IsDescartesQuadruple a := by
  simp [IsDescartesQuadruple, hq, sum_neg_distrib, lt_iff_le_and_ne, hs, Ne.symm hs]

end TauCeti.Apollonian
