/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling

/-!
# The finite Stirling-number summation step used in Euler-operator iteration.
-/

public noncomputable section
open scoped BigOperators

namespace TauCeti.ModularCovariantDifferentialEquations

/-- A finite weighted sum realizes the Stirling-number recurrence. -/
lemma sum_stirlingSecond_mul_add_shift (g : ℕ → ℂ) (j : ℕ) :
    (∑ l ∈ Finset.range (j + 1), (Nat.stirlingSecond j l : ℂ) *
      ((l : ℂ) * g l + g (l + 1))) =
      ∑ l ∈ Finset.range (j + 2), (Nat.stirlingSecond (j + 1) l : ℂ) * g l := by
  have hshift :
      (∑ l ∈ Finset.range (j + 1), (Nat.stirlingSecond j l : ℂ) * (l : ℂ) * g l) =
        ∑ l ∈ Finset.range (j + 1),
          ((l + 1 : ℕ) : ℂ) * (Nat.stirlingSecond j (l + 1) : ℂ) * g (l + 1) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero,
      Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self j)]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hrhs :
      (∑ l ∈ Finset.range (j + 2), (Nat.stirlingSecond (j + 1) l : ℂ) * g l) =
        ∑ l ∈ Finset.range (j + 1),
          (Nat.stirlingSecond (j + 1) (l + 1) : ℂ) * g (l + 1) := by
    rw [show j + 2 = (j + 1) + 1 by omega, Finset.sum_range_succ']
    simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, add_zero]
  rw [hrhs]
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hfirst :
      (∑ x ∈ Finset.range (j + 1),
        (Nat.stirlingSecond j x : ℂ) * ((x : ℂ) * g x)) =
        ∑ x ∈ Finset.range (j + 1),
          ((x + 1 : ℕ) : ℂ) * (Nat.stirlingSecond j (x + 1) : ℂ) * g (x + 1) := by
    rw [← hshift]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hfirst]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [Nat.stirlingSecond_succ_succ]
  push_cast
  ring

end TauCeti.ModularCovariantDifferentialEquations
