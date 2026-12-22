/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.LinearAlgebra.Matrix.Irreducible.Period
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Periods of two `2 × 2` matrices

The swap `[[0, 1], [1, 0]]` has closed walks of every even length and of no odd length, so both
of its indices have period `2`, and it is not primitive. The matrix `[[1, 1], [1, 0]]` has a
positive square, so it is primitive, and both of its indices have period `1`: the first through
its loop, the second, which has no loop, through `Matrix.isPrimitive_iff_period_eq_one`.
-/

public section

namespace TauCeti.PeriodExamples

open Matrix

/-- The swap of two indices. -/
def swap : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; 1, 0]

/-- The square of the swap is the identity. -/
theorem swap_sq : swap ^ 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swap, sq, Matrix.mul_apply, Fin.sum_univ_two]

/-- The powers of the swap alternate between the identity and the swap. -/
theorem swap_pow (k : ℕ) : swap ^ k = if Even k then 1 else swap := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    by_cases hk : Even k
    · simp [hk, Nat.even_add_one]
    · simp [hk, Nat.even_add_one, ← sq, swap_sq]

/-- Every index of the swap has period two. -/
theorem period_swap (i : Fin 2) : swap.period i = 2 := by
  refine Nat.dvd_antisymm
    (period_dvd_of_mem_returnLengths (mem_returnLengths.mpr ⟨two_pos, ?_⟩))
    (dvd_period_iff_forall_mem_returnLengths.mpr fun k hk ↦ ?_)
  · simp [swap_sq]
  · -- An odd power of the swap is the swap, whose diagonal entries vanish.
    rw [mem_returnLengths, swap_pow] at hk
    by_contra hodd
    rw [← even_iff_two_dvd] at hodd
    fin_cases i <;> simp [hodd, swap] at hk

/-- The swap is not primitive: its period is two, not one. -/
theorem not_isPrimitive_swap : ¬swap.IsPrimitive := by
  rw [isPrimitive_iff_period_eq_one 0, period_swap]
  simp

/-- A matrix with a loop at the first index only. -/
def fib : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 1; 1, 0]

/-- The matrix `fib` is `[[1, 1], [1, 0]]`. -/
theorem fib_def : fib = !![1, 1; 1, 0] :=
  (rfl)

/-- The matrix `[[1, 1], [1, 0]]` is primitive, its square `[[2, 1], [1, 1]]` being positive. -/
theorem isPrimitive_fib : fib.IsPrimitive := by
  refine ⟨fun i j ↦ ?_, 2, two_pos, fun i j ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> norm_num [fib, sq, Matrix.mul_apply, Fin.sum_univ_two]

/-- The first index of `[[1, 1], [1, 0]]` has period one, through its loop. -/
theorem period_fib_zero : fib.period 0 = 1 :=
  period_eq_one_of_pos (by norm_num [fib])

/-- The second index of `[[1, 1], [1, 0]]` has period one, although it carries no loop. -/
theorem period_fib_one : fib.period 1 = 1 :=
  ((isPrimitive_iff_period_eq_one 1).mp isPrimitive_fib).2

end TauCeti.PeriodExamples
