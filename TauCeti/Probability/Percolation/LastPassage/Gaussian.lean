/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.LastPassage.Basic
public import TauCeti.Probability.Distributions.Gaussian.PairMaximum

/-!
# Gaussian lower bound for last passage

Staying on either of two lines gives a lower bound that only depends on their endpoint
increments. For independent Brownian motions on $[0,t]$ these increments have mean zero
and variance $t$, so the two competing paths alone contribute a lower bound of $√(t/π)$
to the expected value whenever the passage value is integrable.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℝ} {v₁ v₂ : ℝ≥0}

namespace TauCeti.LastPassage

/-- Two lines with independent Gaussian increments of equal mean suffice
for the lower bound. The other lines can be dependent and need not be Gaussian. -/
theorem le_integral_value_of_gaussianReal {n : ℕ} {f : Ω → Fin (n + 1) → ℝ → ℝ}
    {x y : ℝ} {i j : Fin (n + 1)} (hxy : x ≤ y)
    (hb : ∀ᵐ ω ∂P, BddAbove (pathWeight (f ω) '' jumpTimes n x y))
    (hv : Integrable (fun ω ↦ value (f ω) x y) P)
    (hi : HasLaw (fun ω ↦ f ω i y - f ω i x) (gaussianReal m v₁) P)
    (hj : HasLaw (fun ω ↦ f ω j y - f ω j x) (gaussianReal m v₂) P)
    (h : IndepFun (fun ω ↦ f ω i y - f ω i x) (fun ω ↦ f ω j y - f ω j x) P) :
    m + √(((v₁ : ℝ) + v₂) / (2 * π)) ≤ ∫ ω, value (f ω) x y ∂P := by
  rw [← h.integral_max_gaussianReal hi hj]
  refine integral_mono_ae ((hi.hasGaussianLaw.integrable).sup
    (hj.hasGaussianLaw.integrable)) hv ?_
  filter_upwards [hb] with ω hω
  exact max_le (sub_le_value hxy hω i) (sub_le_value hxy hω j)

end TauCeti.LastPassage
