/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Cast.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.CastCard
import Mathlib.Tactic.Linarith

/-!
# Diagonal energy of a trace-free symmetric cubic array

For an array with three indices in a finite set `s` that is totally symmetric on `s`, has entries
in a linearly ordered commutative ring and has vanishing traces over `s`,
`Finset.card_add_two_mul_sum_sum_sq_le_card_mul_sum_sum_sum_sq` bounds `#s + 2` times its diagonal
energy by `#s` times its full energy.
-/

public section

namespace Finset

variable {ι R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Trace-freeness bounds the completely diagonal coefficients by the remaining diagonal ones. -/
private theorem sum_sq_le_card_sub_one_mul_sum_sum_sq_sub (s : Finset ι) (t : ι → ι → ι → R)
    (htrace : ∀ k ∈ s, ∑ i ∈ s, t k i i = 0) :
    (∑ k ∈ s, t k k k ^ 2) ≤ ((#s : R) - 1) *
      ((∑ k ∈ s, ∑ i ∈ s, t k i i ^ 2) - ∑ k ∈ s, t k k k ^ 2) := by
  classical
  have hrow (k : ι) (hk : k ∈ s) : t k k k ^ 2 ≤ ((#s : R) - 1) *
      ((∑ i ∈ s, t k i i ^ 2) - t k k k ^ 2) := by
    simpa only [sum_erase_eq_sub hk, htrace k hk, zero_sub, neg_sq, cast_card_erase_of_mem hk]
      using sq_sum_le_card_mul_sum_sq (s := s.erase k) (f := fun i ↦ t k i i)
  simpa only [← mul_sum, sum_sub_distrib] using sum_le_sum hrow

private theorem pair_indicator_sq_le [DecidableEq ι] (t : ι → ι → ι → R) (k i j : ι) :
    (if i = j then t k i j ^ 2 else 0) + (if k = j then t k i j ^ 2 else 0) +
      (if k = i then t k i j ^ 2 else 0) ≤
      t k i j ^ 2 + 2 * (if k = i ∧ i = j then t k i j ^ 2 else 0) := by
  by_cases hki : k = i <;> by_cases hij : i = j <;> by_cases hkj : k = j <;>
    simp_all <;> nlinarith [sq_nonneg (t k i j)]

/-- For a totally symmetric cubic, each coefficient with a repeated index is counted three times
and the completely diagonal ones once. -/
private theorem three_mul_sum_sum_sq_le (s : Finset ι) (t : ι → ι → ι → R)
    (hfirst : ∀ k ∈ s, ∀ i ∈ s, ∀ j ∈ s, t k i j = t i k j)
    (hlast : ∀ k ∈ s, ∀ i ∈ s, ∀ j ∈ s, t k i j = t k j i) :
    3 * (∑ k ∈ s, ∑ i ∈ s, t k i i ^ 2) ≤
      (∑ k ∈ s, ∑ i ∈ s, ∑ j ∈ s, t k i j ^ 2) + 2 * ∑ k ∈ s, t k k k ^ 2 := by
  classical
  have hsum := sum_le_sum fun k (_ : k ∈ s) ↦ sum_le_sum fun i (_ : i ∈ s) ↦
    sum_le_sum fun j (_ : j ∈ s) ↦ pair_indicator_sq_le t k i j
  have hdiag : (∑ k ∈ s, ∑ i ∈ s, ∑ j ∈ s, if k = i ∧ i = j then t k i j ^ 2 else 0) =
      ∑ k ∈ s, t k k k ^ 2 :=
    sum_congr rfl fun k hk ↦ by simp +contextual [ite_and, hk]
  have hp₁ : (∑ k ∈ s, ∑ i ∈ s, ∑ j ∈ s, if i = j then t k i j ^ 2 else 0) =
      ∑ k ∈ s, ∑ i ∈ s, t k i i ^ 2 :=
    sum_congr rfl fun k _ ↦ sum_congr rfl fun i hi ↦ by simp [hi]
  have hp₂ : (∑ k ∈ s, ∑ i ∈ s, ∑ j ∈ s, if k = j then t k i j ^ 2 else 0) =
      ∑ k ∈ s, ∑ i ∈ s, t k i i ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun i hi ↦ sum_congr rfl fun k hk ↦ by simp [hk, hfirst k hk i hi k hk]
  have hp₃ : (∑ k ∈ s, ∑ i ∈ s, ∑ j ∈ s, if k = i then t k i j ^ 2 else 0) =
      ∑ k ∈ s, ∑ i ∈ s, t k i i ^ 2 := by
    rw [sum_congr rfl fun k _ ↦ sum_comm, sum_comm]
    exact sum_congr rfl fun j hj ↦ sum_congr rfl fun k hk ↦ by
      simp [hk, hlast k hk k hk j hj, hfirst k hk j hj k hk]
  simp only [sum_add_distrib, ← mul_sum] at hsum
  rw [hp₁, hp₂, hp₃, hdiag] at hsum
  linarith only [hsum]

/-- For a cubic array that is totally symmetric and trace-free on a finite set `s` of indices,
`#s + 2` times the diagonal energy is at most `#s` times the full energy. -/
theorem card_add_two_mul_sum_sum_sq_le_card_mul_sum_sum_sum_sq (s : Finset ι) (t : ι → ι → ι → R)
    (hfirst : ∀ k ∈ s, ∀ i ∈ s, ∀ j ∈ s, t k i j = t i k j)
    (hlast : ∀ k ∈ s, ∀ i ∈ s, ∀ j ∈ s, t k i j = t k j i)
    (htrace : ∀ k ∈ s, ∑ i ∈ s, t k i i = 0) :
    ((#s : R) + 2) * (∑ k ∈ s, ∑ i ∈ s, t k i i ^ 2) ≤
      #s * (∑ k ∈ s, ∑ i ∈ s, ∑ j ∈ s, t k i j ^ 2) := by
  have ht := sum_sq_le_card_sub_one_mul_sum_sum_sq_sub s t htrace
  have hp := mul_le_mul_of_nonneg_left (three_mul_sum_sum_sq_le s t hfirst hlast)
    (Nat.cast_nonneg (α := R) #s)
  nlinarith only [ht, hp]

end Finset
