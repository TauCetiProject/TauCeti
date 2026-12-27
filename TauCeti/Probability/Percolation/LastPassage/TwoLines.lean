/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.LastPassage.Basic
public import TauCeti.Probability.Distributions.Gaussian.Moments
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Mean last passage with two independent Gaussian increments

A path can spend the entire interval on either chosen line. For two independent Brownian
lines on `[0, t]`, their increments are centered Gaussians of variance `t`, so the mean
passage value is at least `√(t / π)` when the path weights are almost surely bounded above
and the passage value is integrable.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Real NNReal

namespace TauCeti.LastPassage

/-- Suppose the path weights are almost surely bounded above and the passage value is
integrable. If two lines have independent centered Gaussian increments of variance `t` on
`[x, y]` with `x ≤ y`, the mean passage value is at least `√(t / π)`. -/
theorem sqrt_div_pi_le_integral_value {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {f : Ω → Fin (n + 1) → ℝ → ℝ} {x y : ℝ} {t : ℝ≥0}
    {i j : Fin (n + 1)} (hxy : x ≤ y)
    (hi : HasLaw (fun ω ↦ f ω i y - f ω i x) (gaussianReal 0 t) P)
    (hj : HasLaw (fun ω ↦ f ω j y - f ω j x) (gaussianReal 0 t) P)
    (hind : IndepFun (fun ω ↦ f ω i y - f ω i x) (fun ω ↦ f ω j y - f ω j x) P)
    (hb : ∀ᵐ ω ∂P, BddAbove (pathWeight (f ω) '' jumpTimes n x y))
    (hv : Integrable (fun ω ↦ value (f ω) x y) P) :
    √(t / π) ≤ ∫ ω, value (f ω) x y ∂P := by
  have he := hind.integral_max_gaussianReal hi hj
  rw [show 2 * ((t : ℝ) + t) / π = 2 ^ 2 * ((t : ℝ) / π) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num), mul_div_cancel_left₀ _
      (by norm_num : (2 : ℝ) ≠ 0)] at he
  rw [← he]
  refine integral_mono_ae ((hi.integrable IsGaussian.integrable_id).sup
    (hj.integrable IsGaussian.integrable_id)) hv ?_
  filter_upwards [hb] with ω hω
  exact max_le (sub_le_value hxy hω i) (sub_le_value hxy hω j)

end TauCeti.LastPassage
