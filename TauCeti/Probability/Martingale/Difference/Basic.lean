/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Differences of discrete processes

The differences of a process include its initial value at index zero and its successive
increments at positive indices.
-/

public section

open scoped ENNReal

namespace TauCeti

variable {Ω : Type*}

/-- The `j`-th difference of a sequence of functions: `jumpDiff f 0 = f 0` and
`jumpDiff f (j + 1) = f (j + 1) - f j`. The initial value is included. -/
def jumpDiff {G : Type*} [AddGroup G] (f : ℕ → Ω → G) (j : ℕ) (ω : Ω) : G :=
  f j ω - if j = 0 then 0 else f (j - 1) ω

/-- Unfolding lemma for `TauCeti.jumpDiff`. -/
theorem jumpDiff_def {G : Type*} [AddGroup G] (f : ℕ → Ω → G) (j : ℕ) (ω : Ω) :
    jumpDiff f j ω = f j ω - if j = 0 then 0 else f (j - 1) ω :=
  (rfl)

/-- The initial difference is the initial value. -/
@[simp]
theorem jumpDiff_zero {G : Type*} [AddGroup G] (f : ℕ → Ω → G) (ω : Ω) :
    jumpDiff f 0 ω = f 0 ω := by
  simp [jumpDiff]

/-- The difference of index `j + 1` is `f (j + 1) - f j`. -/
@[simp]
theorem jumpDiff_succ {G : Type*} [AddGroup G] (f : ℕ → Ω → G) (j : ℕ) (ω : Ω) :
    jumpDiff f (j + 1) ω = f (j + 1) ω - f j ω := by
  simp [jumpDiff]

/-- If the levels of a process through time `n` belong to `Lᵖ`, so do its differences,
including the initial value. No martingale assumption is needed. -/
theorem memLp_jumpDiff {E : Type*} [NormedAddCommGroup E] {m : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω} {p : ℝ≥0∞} {f : ℕ → Ω → E} {n j : ℕ}
    (hf : ∀ i ≤ n, MeasureTheory.MemLp (f i) p μ) (hj : j ≤ n) :
    MeasureTheory.MemLp (jumpDiff f j) p μ := by
  cases j with
  | zero =>
    have hz : jumpDiff f 0 = f 0 := funext (jumpDiff_zero f)
    rw [hz]
    exact hf 0 hj
  | succ j =>
    have hs : jumpDiff f (j + 1) = f (j + 1) - f j := funext (jumpDiff_succ f j)
    rw [hs]
    exact (hf (j + 1) hj).sub (hf j ((Nat.le_succ j).trans hj))

/-- The differences of a sequence up to time `n` add up to its value at time `n`. -/
theorem sum_jumpDiff {G : Type*} [AddCommGroup G] (f : ℕ → Ω → G) (n : ℕ) (ω : Ω) :
    ∑ j : Fin (n + 1), jumpDiff f j ω = f n ω := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ jumpDiff f j ω)]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, jumpDiff_succ, add_sub_cancel]

end TauCeti
