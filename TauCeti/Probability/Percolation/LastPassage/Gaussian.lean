/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.MeanVariance
public import TauCeti.Probability.Percolation.LastPassage.Basic
import TauCeti.Probability.Distributions.Gaussian.PositivePart

/-!
# A Gaussian lower bound for expected last passage

A path can spend the whole interval on either of two lines. When their increments are
independent centered Gaussians of variance `t`, the better of those two paths has mean
`√(t / π)`. This applies in particular to independent standard Brownian lines over time `t`.
The comparison uses only the endpoint laws and allows additional lines.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal Real

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {t : ℝ≥0}

/-- The expected maximum of two independent centered Gaussians of common variance `t`,
including the degenerate case `t = 0`. -/
theorem ProbabilityTheory.IndepFun.integral_max_gaussianReal {X Y : Ω → ℝ}
    (h : IndepFun X Y P) (hX : HasLaw X (gaussianReal 0 t) P)
    (hY : HasLaw Y (gaussianReal 0 t) P) :
    ∫ ω, max (X ω) (Y ω) ∂P = √(t / Real.pi) := by
  have ix := hX.hasGaussianLaw.integrable
  have iy := hY.hasGaussianLaw.integrable
  have hd : HasLaw (Y - X) (gaussianReal 0 (t + t)) P := by
    refine ⟨hY.aemeasurable.sub hX.aemeasurable, ?_⟩
    simpa only [sub_eq_add_neg, neg_zero, add_zero] using
      gaussianReal_add_gaussianReal_of_indepFun h.symm.neg_right hY (gaussianReal_neg hX)
  have hs : HasLaw (fun z : ℝ ↦ √(2 * ↑t) * z) (gaussianReal 0 (t + t))
      (gaussianReal 0 1) := by
    have hv : NNReal.mk (√(2 * ↑t) ^ 2) (sq_nonneg _) = t + t := by
      apply NNReal.eq
      change √(2 * ↑t) ^ 2 = (t : ℝ) + ↑t
      rw [Real.sq_sqrt (by positivity), two_mul]
    rw [← hv]
    simpa only [id_eq, mul_zero, mul_one] using
      gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) (√(2 * ↑t))
  have hp : ∫ z, max z 0 ∂gaussianReal 0 1 = (√(2 * Real.pi))⁻¹ := by
    simpa [gaussianPDFReal] using TauCeti.Probability.integral_max_sub_gaussianReal 0
  have hmax (a b : ℝ) : max a b = a + max (b - a) 0 := by
    rw [add_max, add_comm a (b - a), sub_add_cancel, add_zero, max_comm]
  have := hX.isProbabilityMeasure
  have hint : Integrable (fun ω ↦ max (Y ω - X ω) 0) P :=
    (iy.sub ix).sup (integrable_const 0)
  rw [show (fun ω ↦ max (X ω) (Y ω)) = (fun ω ↦ X ω + max (Y ω - X ω) 0) from
    funext fun ω ↦ hmax _ _]
  rw [integral_add ix hint, hX.integral_gaussianReal, zero_add]
  let g := fun z : ℝ ↦ max z 0
  change ∫ ω, (g ∘ (Y - X)) ω ∂P = _
  have hg : Measurable g := by unfold g; fun_prop
  rw [hd.integral_comp hg.aestronglyMeasurable, ← hs.integral_comp hg.aestronglyMeasurable]
  have he (z : ℝ) : g (√(2 * ↑t) * z) = √(2 * ↑t) * max z 0 := by
    rw [mul_max_of_nonneg _ _ (Real.sqrt_nonneg _), mul_zero]
  simp only [Function.comp_apply, he, integral_const_mul, hp, ← div_eq_mul_inv]
  rw [← Real.sqrt_div (by positivity), mul_div_mul_left _ _ (by norm_num)]

namespace TauCeti.LastPassage

/-- Two independent Gaussian increments give a lower bound for the expected last passage
value. No independence from the other lines is required. -/
theorem sqrt_div_pi_le_integral_value {n : ℕ} {f : Ω → Fin (n + 1) → ℝ → ℝ}
    {x y : ℝ} (hxy : x ≤ y) {i j : Fin (n + 1)}
    (hi : HasLaw (fun ω ↦ f ω i y - f ω i x) (gaussianReal 0 t) P)
    (hj : HasLaw (fun ω ↦ f ω j y - f ω j x) (gaussianReal 0 t) P)
    (h : IndepFun (fun ω ↦ f ω i y - f ω i x) (fun ω ↦ f ω j y - f ω j x) P)
    (hb : ∀ᵐ ω ∂P, BddAbove (pathWeight (f ω) '' jumpTimes n x y))
    (hint : Integrable (fun ω ↦ value (f ω) x y) P) :
    √(t / Real.pi) ≤ ∫ ω, value (f ω) x y ∂P := by
  rw [← h.integral_max_gaussianReal hi hj]
  refine integral_mono_ae (hi.hasGaussianLaw.integrable.sup hj.hasGaussianLaw.integrable) hint ?_
  filter_upwards [hb] with ω hω
  exact max_le (sub_le_value hxy hω i) (sub_le_value hxy hω j)

end TauCeti.LastPassage
