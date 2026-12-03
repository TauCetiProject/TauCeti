/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Convolution

/-!
# Multiplicative convolution powers for random walks

`MeasureTheory.Measure.convPow` iterates the Mathlib operation
`MeasureTheory.Measure.mconv`, starting from the Dirac measure at the identity.
On a finite group with the discrete σ-algebra, these powers give the laws of a
random walk started at the identity. The construction and preservation of
`IsProbabilityMeasure` work for any monoid with a measurable space structure.
-/

public section

namespace MeasureTheory.Measure

variable {M : Type*} [Monoid M] [MeasurableSpace M]

/-- The `n`-fold multiplicative convolution of `μ`, starting from the point mass at `1`
and convolving with `μ` on the right at each step. -/
noncomputable def convPow (μ : Measure M) : ℕ → Measure M
  | 0 => dirac 1
  | n + 1 => convPow μ n ∗ₘ μ

/-- The zeroth multiplicative convolution power of `μ` is the point mass at `1`. -/
@[simp]
theorem convPow_zero (μ : Measure M) : μ.convPow 0 = dirac 1 := convPow.eq_1 μ

/-- The `(n + 1)`-st multiplicative convolution power appends one copy of `μ` on the right. -/
@[simp]
theorem convPow_succ (μ : Measure M) (n : ℕ) :
    μ.convPow (n + 1) = μ.convPow n ∗ₘ μ := convPow.eq_2 μ n

/-- Each multiplicative convolution power of a probability measure is a probability measure. -/
instance isProbabilityMeasure_convPow (μ : Measure M) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (μ.convPow n) := by
  induction n with
  | zero =>
      have h : IsProbabilityMeasure (dirac (1 : M)) := inferInstance
      simpa only [convPow_zero] using h
  | succ n ih =>
      have h : IsProbabilityMeasure (μ.convPow n ∗ₘ μ) := inferInstance
      simpa only [convPow_succ] using h

end MeasureTheory.Measure
