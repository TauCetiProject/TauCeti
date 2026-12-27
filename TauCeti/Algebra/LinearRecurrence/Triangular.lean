/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95@gmail.com
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Finset.Range

/-!
# Solving triangular recurrences

For a sequence over a field, solve the equation with diagonal coefficient `q n` and a lower
term `R n` depending only on entries below `n`. At a zero diagonal the recurrence prescribes
an entry, and the equation at that index is a separate condition.

This solver generalizes the former private solver and prefix uniqueness proof in
`TauCeti.Analysis.ODE.Complex.RegularSingularPoint` and the former nonresonant coefficient
recursion in `TauCeti.NumberTheory.ModularForms.Derivative.IndicialRecurrence`.
-/

public section

namespace TauCeti

open scoped BigOperators

variable {K : Type*}
variable {q : ℕ → K} {R : ℕ → (ℕ → K) → K} {rhs rhs' v : ℕ → K}

/-- A finite kernel sum over indices below `j` depends only on that prefix of its input. -/
theorem triangularKernel_congr [AddCommMonoid K] [Mul K]
    (kernel : ℕ → ℕ → K) (j : ℕ) (x y : ℕ → K) (h : ∀ k < j, x k = y k) :
    ∑ k ∈ Finset.range j, kernel j k * x k = ∑ k ∈ Finset.range j, kernel j k * y k :=
  Finset.sum_congr rfl fun k hk ↦ by rw [h k (Finset.mem_range.1 hk)]

/-- Solutions of the same triangular recurrence agree on a prefix if their right-hand sides
and their entries at zero diagonals agree there. Only the nonzero-diagonal equations enter. -/
theorem eq_of_triangular [Add K] [IsRightCancelAdd K] [Mul K] [Zero K]
    [IsLeftCancelMulZero K] {x y : ℕ → K} {n : ℕ}
    (hR : ∀ j c d, (∀ m < j, c m = d m) → R j c = R j d)
    (hx : ∀ j < n, q j ≠ 0 → q j * x j + R j x = rhs j)
    (hy : ∀ j < n, q j ≠ 0 → q j * y j + R j y = rhs' j)
    (hrhs : ∀ j < n, rhs j = rhs' j) (hxy : ∀ j < n, q j = 0 → x j = y j) :
    ∀ j < n, x j = y j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    by_cases hq : q j = 0
    · exact hxy j hj hq
    · have hlow : R j x = R j y := hR j x y (fun m hm ↦ ih m hm (hm.trans hj))
      have h :
          q j * x j + R j y = q j * y j + R j y := by
        rw [← hlow, hx j hj hq, hrhs j hj, ← hy j hj hq, hlow]
      exact mul_left_cancel₀ hq (add_right_cancel h)

variable [Field K] [DecidableEq K]

/-- Use the prescribed entry at a zero diagonal and solve for the entry otherwise. The
argument to the lower term is truncated so that every recursive call is at a smaller index. -/
def triangularSolve (q : ℕ → K) (R : ℕ → (ℕ → K) → K) (rhs v : ℕ → K) (n : ℕ) : K :=
  if q n = 0 then v n else
    (rhs n - R n (fun m ↦ if _hm : m < n then triangularSolve q R rhs v m else 0)) / q n
termination_by n
decreasing_by exact _hm

/-- The recurrence written using the whole solution sequence. -/
theorem triangularSolve_eq (hR : ∀ j c d, (∀ m < j, c m = d m) → R j c = R j d) (n : ℕ) :
    triangularSolve q R rhs v n =
      if q n = 0 then v n else (rhs n - R n (triangularSolve q R rhs v)) / q n := by
  conv_lhs => rw [triangularSolve]
  have h := hR n (fun m ↦ if m < n then triangularSolve q R rhs v m else 0)
    (triangularSolve q R rhs v) (fun m hm ↦ by simp [hm])
  simpa only [dite_eq_ite] using congrArg
    (fun z ↦ if q n = 0 then v n else (rhs n - z) / q n) h

/-- At a zero diagonal no condition on the lower term is needed to read the prescribed entry. -/
@[simp]
theorem triangularSolve_of_eq_zero {n : ℕ} (hq : q n = 0) :
    triangularSolve q R rhs v n = v n := by
  rw [triangularSolve]
  simp [hq]

/-- At a nonzero diagonal the equation determines the entry by division. -/
theorem triangularSolve_of_ne_zero
    (hR : ∀ j c d, (∀ m < j, c m = d m) → R j c = R j d) {n : ℕ} (hq : q n ≠ 0) :
    triangularSolve q R rhs v n = (rhs n - R n (triangularSolve q R rhs v)) / q n := by
  rw [triangularSolve_eq hR]
  simp [hq]

/-- The constructed sequence satisfies the equation at a nonzero diagonal. -/
theorem triangularSolve_spec (hR : ∀ j c d, (∀ m < j, c m = d m) → R j c = R j d)
    {n : ℕ} (hq : q n ≠ 0) :
    q n * triangularSolve q R rhs v n + R n (triangularSolve q R rhs v) = rhs n := by
  rw [triangularSolve_of_ne_zero hR hq, mul_div_cancel₀ _ hq, sub_add_cancel]

end TauCeti
