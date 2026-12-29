/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Int.GCD
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Order.SuccPred.Nat

/-!
# Computing Bézout coefficients for a finite sequence

`Nat.bezoutCoeff` computes the integer multipliers of the entries `f 1, …, f k` by
successive applications of the extended Euclidean algorithm. Unlike an existence proof
such as `Finset.gcd_eq_sum_mul`, this gives executable multiplicities, for instance when
forming signed combinations of manifolds with prescribed characteristic numbers.

`Nat.sum_mul_bezoutCoeff` identifies the resulting linear combination with the gcd,
including for the empty sequence.
-/

public section

open Finset

namespace Nat

/-- Coefficient of entry `i` in the Bézout identity for `f 1, …, f k`, zero outside
this interval. At each step the old coefficients are scaled by the multiplier of the
previous gcd in `Nat.gcd_eq_gcd_ab`. -/
def bezoutCoeff : ℕ → (ℕ → ℕ) → ℕ → ℤ
  | 0, _, _ => 0
  | k + 1, f, i =>
    let d := (Icc 1 k).gcd f
    if i = k + 1 then gcdA (f (k + 1)) d
    else bezoutCoeff k f i * gcdB (f (k + 1)) d

/-- Adjoining the last entry updates all coefficients by one extended gcd step. -/
theorem bezoutCoeff_succ (k : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    bezoutCoeff (k + 1) f i =
      if i = k + 1 then gcdA (f (k + 1)) ((Icc 1 k).gcd f)
      else bezoutCoeff k f i * gcdB (f (k + 1)) ((Icc 1 k).gcd f) := by
  rw [bezoutCoeff]

@[simp]
theorem bezoutCoeff_eq_zero_of_notMem {k i : ℕ} (f : ℕ → ℕ) (hi : i ∉ Icc 1 k) :
    bezoutCoeff k f i = 0 := by
  induction k with
  | zero => rw [bezoutCoeff]
  | succ k ih =>
    rw [mem_Icc] at hi
    rw [bezoutCoeff_succ, ite_eq_right (by omega), ih (by rw [mem_Icc]; omega), zero_mul]

/-- The computed multipliers express the nonnegative gcd as a signed sum. -/
theorem sum_mul_bezoutCoeff (k : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Icc 1 k, (f i : ℤ) * bezoutCoeff k f i = ↑((Icc 1 k).gcd f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) :=
      (insert_Icc_right_eq_Icc_succ (a := 1) (b := k) (succ_pos k)).symm
    rw [hstep, sum_insert (by simp), gcd_insert, gcd_eq_nat_gcd]
    rw [gcd_eq_gcd_ab,
      bezoutCoeff_succ, ite_eq_left rfl]
    congr 1
    rw [← ih, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have hne : i ≠ k + 1 := (Nat.lt_succ_of_le (mem_Icc.mp hi).2).ne
    rw [bezoutCoeff_succ, ite_eq_right hne, mul_assoc]

end Nat
