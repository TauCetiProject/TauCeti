/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, jcguu95@gmail.com
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Finset.Range

/-!
# Solving triangular recurrences

This file solves the triangular recurrence `q n * x n + R n x = rhs n` for a sequence `x`, where
`q n` is the diagonal coefficient, `rhs n` the right-hand side, and the lower term `R n x`
depends only on the entries `x m` with `m < n`. Where `q n ≠ 0` the equation determines `x n`.
Where `q n = 0` the entry is a prescribed value `v n`, and the equation at `n` is a separate
condition that the entry cannot affect.

`triangularSolve` is the resulting candidate sequence over a field, and `eq_of_triangular`
compares two solutions on a prefix. They are used for the logarithmic Frobenius recurrence in
`TauCeti.Analysis.ODE.Complex.RegularSingularPoint` and the formal Serre recurrence in
`TauCeti.NumberTheory.ModularForms.Derivative.IndicialRecurrence`.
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

/-- Let `R j` depend only on entries below `j`. If `x` satisfies `q j * x j + R j x = rhs j` and
`y` satisfies `q j * y j + R j y = rhs' j` at every `j < n` with `q j ≠ 0`, the right-hand sides
agree below `n`, and `x j = y j` at every `j < n` with `q j = 0`, then `x` and `y` agree below
`n`. -/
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

/-- The candidate solution of `q n * x n + R n x = rhs n`: the prescribed value `v n` where
`q n = 0`, and otherwise `(rhs n - R n x) / q n`, where `x` agrees with the candidate below `n`
and is `0` from `n` on. When each `R j` depends only on entries below `j`, it satisfies the
equation wherever `q n ≠ 0` (`triangularSolve_spec`). -/
def triangularSolve (q : ℕ → K) (R : ℕ → (ℕ → K) → K) (rhs v : ℕ → K) (n : ℕ) : K :=
  if q n = 0 then v n else
    (rhs n - R n (fun m ↦ if _hm : m < n then triangularSolve q R rhs v m else 0)) / q n
termination_by n
decreasing_by exact _hm

/-- If each `R j` depends only on entries below `j`, then `triangularSolve q R rhs v n` is `v n`
when `q n = 0` and `(rhs n - R n x) / q n` otherwise, where `x` is the whole sequence
`triangularSolve q R rhs v`. -/
theorem triangularSolve_eq (hR : ∀ j c d, (∀ m < j, c m = d m) → R j c = R j d) (n : ℕ) :
    triangularSolve q R rhs v n =
      if q n = 0 then v n else (rhs n - R n (triangularSolve q R rhs v)) / q n := by
  conv_lhs => rw [triangularSolve]
  have h := hR n (fun m ↦ if m < n then triangularSolve q R rhs v m else 0)
    (triangularSolve q R rhs v) (fun m hm ↦ by simp [hm])
  simpa only [dite_eq_ite] using congrArg
    (fun z ↦ if q n = 0 then v n else (rhs n - z) / q n) h

/-- Where `q n = 0`, the candidate entry is the prescribed value `v n`, for every lower term `R`. -/
@[simp]
theorem triangularSolve_of_eq_zero {n : ℕ} (hq : q n = 0) :
    triangularSolve q R rhs v n = v n := by
  rw [triangularSolve]
  simp [hq]

/-- If each `R j` depends only on entries below `j` and `q n ≠ 0`, the candidate entry is
`(rhs n - R n x) / q n`, where `x` is the whole sequence `triangularSolve q R rhs v`. -/
theorem triangularSolve_of_ne_zero
    (hR : ∀ j c d, (∀ m < j, c m = d m) → R j c = R j d) {n : ℕ} (hq : q n ≠ 0) :
    triangularSolve q R rhs v n = (rhs n - R n (triangularSolve q R rhs v)) / q n := by
  rw [triangularSolve_eq hR]
  simp [hq]

/-- If each `R j` depends only on entries below `j` and `q n ≠ 0`, the candidate sequence `x`
satisfies `q n * x n + R n x = rhs n`. -/
theorem triangularSolve_spec (hR : ∀ j c d, (∀ m < j, c m = d m) → R j c = R j d)
    {n : ℕ} (hq : q n ≠ 0) :
    q n * triangularSolve q R rhs v n + R n (triangularSolve q R rhs v) = rhs n := by
  rw [triangularSolve_of_ne_zero hR hq, mul_div_cancel₀ _ hq, sub_add_cancel]

end TauCeti
