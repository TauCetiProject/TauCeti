/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.Laplacian.MeanValueInequality

/-!
# Integral bounds from an upper bound on the Laplacian

Let `E` be a real inner product space of dimension `n`. For a nonnegative function `f` with
`Δ f ≤ n A` on a ball, the mean-value inequality for `-f` centred at any nearby point
(`TauCeti.mul_le_setIntegral_ball_add_of_neg_le_laplacian`) bounds the integral of `f` over a
smaller ball by its values there, with an error quadratic in the radius. This is the weak Harnack
inequality for the Laplacian at exponent one, with an explicit constant.

## Main results

* `TauCeti.setIntegral_ball_le_mul_add_of_laplacian_le`: for `f ≥ 0` and `Δ f ≤ n A` on
  `B(x₀, 3r)`, `∫_{B(x₀, r)} f ≤ μ(B(0, 2r)) (f y + 2 A r²)` for every `y ∈ B(x₀, r)`.
-/

public section

open InnerProductSpace MeasureTheory Metric Module Set
open scoped ContDiff Laplacian

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → ℝ} {x₀ : E}
  {A r : ℝ}

/-- **The integral of a nonnegative function over a ball is bounded by its values there**, under
an upper bound on the Laplacian: if `f ≥ 0` is `C²` with `Δ f ≤ n A` on `ball x₀ (3 * r)`, where `n`
is the dimension and `A ≥ 0`, then `∫_{ball x₀ r} f ≤ μ(ball 0 (2 * r)) (f y + 2 A r ^ 2)` for every
`y ∈ ball x₀ r`. -/
theorem setIntegral_ball_le_mul_add_of_laplacian_le (hf : ContDiffOn ℝ 2 f (ball x₀ (3 * r)))
    (hf₀ : ∀ x ∈ ball x₀ (3 * r), 0 ≤ f x) (hA : 0 ≤ A)
    (hΔ : ∀ x ∈ ball x₀ (3 * r), Δ f x ≤ finrank ℝ E * A) {y : E} (hy : y ∈ ball x₀ r) :
    ∫ x in ball x₀ r, f x ∂μ ≤ μ.real (ball 0 (2 * r)) * (f y + 2 * A * r ^ 2) := by
  -- The ball of radius `2r` about `y` lies between `ball x₀ r` and `ball x₀ (3 * r)`.
  have hsub : closedBall y (2 * r) ⊆ ball x₀ (3 * r) :=
    closedBall_subset_ball' (by linarith [mem_ball.1 hy])
  have hsub' : ball x₀ r ⊆ ball y (2 * r) :=
    ball_subset_ball' (by linarith [mem_ball'.1 hy])
  have hball := ball_subset_closedBall.trans hsub
  have hint : IntegrableOn f (ball y (2 * r)) μ :=
    ((hf.continuousOn.mono hsub).integrableOn_compact (isCompact_closedBall y _)).mono_set
      ball_subset_closedBall
  have hmean := mul_le_setIntegral_ball_add_of_neg_le_laplacian (μ := μ) (w := -f)
    (K := finrank ℝ E * A) (hf.neg.mono hball) (hf.continuousOn.neg.mono hsub) fun x hx ↦ by
      rw [laplacian_neg, Pi.neg_apply]
      exact neg_le_neg (hΔ x (hball hx))
  simp only [Pi.neg_apply, integral_neg] at hmean
  -- The error constant `n A (2r)² / (2 (n + 2))` is at most `2 A r²`.
  have herr : finrank ℝ E * A * (2 * r) ^ 2 / (2 * (finrank ℝ E + 2)) ≤ 2 * A * r ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hA (sq_nonneg r)]
  have herr' := mul_le_mul_of_nonneg_right herr (measureReal_nonneg (μ := μ) (s := ball y (2 * r)))
  calc ∫ x in ball x₀ r, f x ∂μ ≤ ∫ x in ball y (2 * r), f x ∂μ :=
        setIntegral_mono_set hint ((ae_restrict_mem measurableSet_ball).mono
          fun x hx ↦ hf₀ x (hball hx)) hsub'.eventuallySubset
    _ ≤ μ.real (ball y (2 * r)) * (f y + 2 * A * r ^ 2) := by linarith
    _ = _ := by rw [Measure.addHaar_real_ball_center]

end TauCeti
