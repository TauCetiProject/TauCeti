/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.BigOperators
public import Mathlib.RingTheory.Int.Basic
import TauCeti.Algebra.BigOperators.ModEq

/-!
# Floor differences over rational grids

Mathlib's `Int.sum_floor_add_div` evaluates sums of floors on an equally spaced grid. In a
difference of such sums, integer translates of individual grid points cancel. Multiplication of the
indices by any integer coprime to the grid size leaves the same formula. This form is useful
for counting points of rational rotations, including intervals crossing an integer.
-/

public section

open Finset

namespace Int

/-- Hermite's identity for a difference of floors along a reduced rational rotation.
The integer parts contributed by the numerator cancel between the two sums. -/
theorem sum_floor_sub_floor_mul_div {K : Type*} [Field K] [LinearOrder K]
    [IsOrderedRing K] [FloorRing K] (p : ℤ) (q : ℕ) (hpq : IsCoprime p (q : ℤ))
    (x y : K) :
    ∑ j ∈ range q, (⌊x + j * p / q⌋ - ⌊y + j * p / q⌋) =
      ⌊(q : K) * x⌋ - ⌊(q : K) * y⌋ := by
  by_cases hq : q = 0
  · subst q
    simp
  have hqK : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr hq
  let a := (p % q).natAbs
  have ha : (a : ℤ) = p % q := Int.natAbs_of_nonneg (Int.emod_nonneg _ (by omega))
  have hcop : a.Coprime q := by
    have h := (Int.isCoprime_iff_gcd_eq_one.mp hpq)
    rw [← Int.gcd_emod p q] at h
    simpa [a, Int.gcd, Nat.Coprime] using h
  have hshift (j : ℕ) (z : K) :
      ⌊z + j * p / q⌋ = ⌊z + (a * j % q : ℕ) / q⌋ +
        ((j : ℤ) * p / q) := by
    have hmod : ((a * j % q : ℕ) : ℤ) = (j : ℤ) * p % q := by
      rw [Int.natCast_emod, Nat.cast_mul, ha]
      simp [Int.mul_emod, mul_comm]
    have heq : z + (j : K) * p / q =
        (z + (a * j % q : ℕ) / q) + (((j : ℤ) * p / q : ℤ) : K) := by
      have h := Int.emod_add_mul_ediv ((j : ℤ) * p) q
      have hcast := congrArg (fun n : ℤ ↦ (n : K)) h
      rw [← hmod] at hcast
      push_cast only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at hcast
      field_simp
      nlinarith [hcast]
    rw [heq, Int.floor_add_intCast]
  calc
    _ = ∑ j ∈ range q, (⌊x + (a * j % q : ℕ) / q⌋ -
        ⌊y + (a * j % q : ℕ) / q⌋) := by
      apply sum_congr rfl
      intro j _
      rw [hshift j x, hshift j y]
      omega
    _ = ∑ j ∈ range q, (⌊x + j / (q : K)⌋ - ⌊y + j / (q : K)⌋) :=
      hcop.sum_range_mul_mod (fun j : ℕ ↦ ⌊x + j / (q : K)⌋ - ⌊y + j / (q : K)⌋)
    _ = _ := by rw [sum_sub_distrib, Int.sum_floor_add_div, Int.sum_floor_add_div]

end Int
