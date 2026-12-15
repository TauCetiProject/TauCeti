/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Difference.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Lᵖ membership of discrete differences

A path whose levels lie in Lᵖ through a horizon has Lᵖ differences through that horizon,
including its initial value. This supplies integrable increments for joint approximation
of paths and predictable scalar transforms.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- Lᵖ membership of a path through `n` implies membership of its differences through `n`,
including the initial difference. No restriction on the exponent is required. -/
theorem memLp_jumpDiff {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {f : ℕ → Ω → E} {p : ℝ≥0∞} {n j : ℕ}
    (hL : ∀ k ≤ n, MemLp (f k) p μ) (hj : j ≤ n) : MemLp (jumpDiff f j) p μ := by
  cases j with
  | zero => exact (hL 0 hj).ae_eq (.of_forall fun ω ↦ (jumpDiff_zero f ω).symm)
  | succ j =>
    exact ((hL _ hj).sub (hL j (by omega))).ae_eq
      (.of_forall fun ω ↦ (jumpDiff_succ f j ω).symm)

/-- The Lᵖ error of a difference is at most the sum of the errors at its two levels,
for `1 ≤ p`. At time zero this also bounds the initial value's error. -/
theorem eLpNorm_jumpDiff_sub_jumpDiff_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} {f g : ℕ → Ω → E} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (j : ℕ) :
    eLpNorm (jumpDiff f j - jumpDiff g j) p μ ≤
      eLpNorm (f j - g j) p μ + eLpNorm (f (j - 1) - g (j - 1)) p μ := by
  cases j with
  | zero =>
    rw [funext (jumpDiff_zero f), funext (jumpDiff_zero g)]
    exact le_self_add
  | succ j =>
    have heq : jumpDiff f (j + 1) - jumpDiff g (j + 1) =
        (f (j + 1) - g (j + 1)) - (f j - g j) := by
      ext ω
      simp only [Pi.sub_apply, jumpDiff_succ]
      abel
    rw [heq, Nat.add_sub_cancel]
    exact eLpNorm_sub_le hp

end TauCeti
