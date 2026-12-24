/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Nat.Cast.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.CastCard
import Mathlib.Tactic.Linarith

/-!
# Diagonal energy of a trace-free symmetric cubic array

For a totally symmetric array with three finite indices, entries in a linearly ordered commutative
ring and vanishing traces, `Finset.card_add_two_mul_sum_sq_diagonal_le_of_traceFree` bounds `n + 2`
times its diagonal energy by `n` times its full energy, where `n` is the number of indices.
-/

public section

namespace Finset

variable {ι R : Type*} [Fintype ι] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Trace-freeness bounds the completely diagonal coefficients by the remaining diagonal ones. -/
private theorem sum_sq_diagonal_le_of_sum_eq_zero (t : ι → ι → ι → R)
    (htrace : ∀ k, ∑ i, t k i i = 0) :
    (∑ k, t k k k ^ 2) ≤ ((Fintype.card ι : R) - 1) *
      ((∑ k, ∑ i, t k i i ^ 2) - ∑ k, t k k k ^ 2) := by
  classical
  have hrow (k : ι) : t k k k ^ 2 ≤ ((Fintype.card ι : R) - 1) *
      ((∑ i, t k i i ^ 2) - t k k k ^ 2) := by
    simpa only [Finset.sum_erase_eq_sub (Finset.mem_univ k), htrace k, zero_sub, neg_sq,
      Finset.cast_card_erase_of_mem (Finset.mem_univ k), Finset.card_univ] using
      sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase k) (f := fun i ↦ t k i i)
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hrow k
  simpa only [← Finset.mul_sum, Finset.sum_sub_distrib] using hsum

omit [Fintype ι] in
private theorem pair_indicator_sq_le [DecidableEq ι] (t : ι → ι → ι → R) (k i j : ι) :
    (if i = j then t k i j ^ 2 else 0) + (if k = j then t k i j ^ 2 else 0) +
      (if k = i then t k i j ^ 2 else 0) ≤
      t k i j ^ 2 + 2 * (if k = i ∧ i = j then t k i j ^ 2 else 0) := by
  by_cases hki : k = i <;> by_cases hij : i = j <;> by_cases hkj : k = j <;>
    simp_all <;> nlinarith [sq_nonneg (t k i j)]

/-- For a totally symmetric cubic, each coefficient with a repeated index is counted three times
and the completely diagonal ones once. -/
private theorem three_mul_sum_sq_diagonal_le (t : ι → ι → ι → R)
    (hfirst : ∀ k i j, t k i j = t i k j) (hlast : ∀ k i j, t k i j = t k j i) :
    3 * (∑ k, ∑ i, t k i i ^ 2) ≤
      (∑ k, ∑ i, ∑ j, t k i j ^ 2) + 2 * ∑ k, t k k k ^ 2 := by
  classical
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
    Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ pair_indicator_sq_le t k i j
  have hdiag : (∑ k, ∑ i, ∑ j, if k = i ∧ i = j then t k i j ^ 2 else 0) =
      ∑ k, t k k k ^ 2 := by
    simp only [ite_and]
    simp
  have hp₁ : (∑ k, ∑ i, ∑ j, if i = j then t k i j ^ 2 else 0) =
      ∑ k, ∑ i, t k i i ^ 2 := by simp
  have hp₂ : (∑ k, ∑ i, ∑ j, if k = j then t k i j ^ 2 else 0) =
      ∑ k, ∑ i, t k i i ^ 2 := by
    calc
      _ = ∑ k, ∑ i, t k i k ^ 2 := by simp
      _ = ∑ k, ∑ i, t i k k ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
          congrArg (fun r : R ↦ r ^ 2) (hfirst k i k)
      _ = _ := Finset.sum_comm
  have hp₃ : (∑ k, ∑ i, ∑ j, if k = i then t k i j ^ 2 else 0) =
      ∑ k, ∑ i, t k i i ^ 2 := by
    calc
      _ = ∑ k, ∑ j, t k k j ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_comm]
        simp
      _ = ∑ k, ∑ j, t j k k ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
          congrArg (fun r : R ↦ r ^ 2) ((hlast k k j).trans (hfirst k j k))
      _ = _ := Finset.sum_comm
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [hp₁, hp₂, hp₃, hdiag] at hsum
  linarith only [hsum]

/-- For a trace-free totally symmetric cubic with `n` indices, `n + 2` times the diagonal energy is
at most `n` times the full energy. -/
theorem card_add_two_mul_sum_sq_diagonal_le_of_traceFree (t : ι → ι → ι → R)
    (hfirst : ∀ k i j, t k i j = t i k j) (hlast : ∀ k i j, t k i j = t k j i)
    (htrace : ∀ k, ∑ i, t k i i = 0) :
    ((Fintype.card ι : R) + 2) * (∑ k, ∑ i, t k i i ^ 2) ≤
      (Fintype.card ι : R) * (∑ k, ∑ i, ∑ j, t k i j ^ 2) := by
  have ht := sum_sq_diagonal_le_of_sum_eq_zero t htrace
  have hp := mul_le_mul_of_nonneg_left (three_mul_sum_sq_diagonal_le t hfirst hlast)
    (Nat.cast_nonneg (α := R) (Fintype.card ι))
  nlinarith only [ht, hp]

end Finset
