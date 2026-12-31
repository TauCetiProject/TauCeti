/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Mean-value inequalities under a one-sided bound on the Laplacian

Let `E` be a real inner product space of dimension `n`. Adding the quadratic function
`(A / 2) ‖x - x₀‖ ^ 2`, whose Laplacian is `n A`, to a function `f` with `Δ f ≥ -n A` gives a
subharmonic function. The sub-mean-value inequality then holds for `f` with an error quadratic in
the radius:

`f x₀ ≤ ⨍_{B(x₀, R)} f + (A / 2) R ^ 2`.

For a nonnegative function `f` with `Δ f ≤ n A` on a ball, the same inequality centred at any
nearby point bounds the integral of `f` over a smaller ball by its values there. This is the weak
Harnack inequality for the Laplacian at exponent one, with an explicit constant.

## Main results

* `TauCeti.le_setAverage_ball_add_of_neg_le_laplacian`: the sub-mean-value inequality for
  `Δ f ≥ -n A`.
* `TauCeti.setIntegral_ball_le_mul_add_of_laplacian_le`: for `f ≥ 0` and `Δ f ≤ n A` on
  `B(x₀, 3r)`, `∫_{B(x₀, r)} f ≤ μ(B(0, 2r)) (f y + 2 A r²)` for every `y ∈ B(x₀, r)`.
-/

public section

open InnerProductSpace MeasureTheory Metric Module Set
open scoped ContDiff Laplacian

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → ℝ} {x₀ : E}
  {A R r : ℝ}

/-- **The sub-mean-value inequality with a lower bound on the Laplacian.** If `f` is `C²` on
`ball x₀ R`, continuous on its closure, and `Δ f ≥ -n A` on the ball, where `n` is the dimension
and `A ≥ 0`, then `f x₀ ≤ ⨍_{ball x₀ R} f + (A / 2) R ^ 2`. -/
theorem le_setAverage_ball_add_of_neg_le_laplacian (hf : ContDiffOn ℝ 2 f (ball x₀ R))
    (hfc : ContinuousOn f (closedBall x₀ R)) (hA : 0 ≤ A)
    (hΔ : ∀ x ∈ ball x₀ R, -(finrank ℝ E * A) ≤ Δ f x) (hR : 0 < R) :
    f x₀ ≤ (⨍ x in ball x₀ R, f x ∂μ) + A / 2 * R ^ 2 := by
  have hq : ContDiff ℝ 2 fun x : E ↦ ‖x - x₀‖ ^ 2 :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hq' : ContDiff ℝ 2 ((A / 2) • fun x : E ↦ ‖x - x₀‖ ^ 2) := contDiff_const.mul hq
  have hint : IntegrableOn f (ball x₀ R) μ :=
    (hfc.integrableOn_compact (isCompact_closedBall x₀ R)).mono_set ball_subset_closedBall
  have hmean := le_setAverage_ball_of_laplacian_nonneg (μ := μ)
    (f := f + (A / 2) • fun x ↦ ‖x - x₀‖ ^ 2) (hf.add hq'.contDiffOn)
    (hfc.add hq'.continuous.continuousOn) (fun x hx ↦ by
      rw [(hf.contDiffAt (isOpen_ball.mem_nhds hx)).laplacian_add hq'.contDiffAt,
        laplacian_smul _ hq.contDiffAt, laplacian_norm_sub_sq, smul_eq_mul]
      linarith [hΔ x hx]) hR
  have hμ : μ (ball x₀ R) ≠ 0 := (measure_ball_pos μ x₀ hR).ne'
  have hμ' : μ (ball x₀ R) ≠ ⊤ := measure_ball_lt_top.ne
  simp only [Pi.add_apply, Pi.smul_apply, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, smul_zero, add_zero] at hmean
  refine hmean.trans ?_
  have hconst : ⨍ _ in ball x₀ R, A / 2 * R ^ 2 ∂μ = A / 2 * R ^ 2 := setAverage_const hμ hμ' _
  simp only [setAverage_eq, smul_eq_mul] at hconst ⊢
  rw [← hconst, ← mul_add, ← integral_add hint (integrableOn_const hμ')]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
    (hint.add ((hq'.continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall x₀ R)).mono_set ball_subset_closedBall))
    (hint.add (integrableOn_const hμ')) measurableSet_ball fun x hx ↦ ?_)
    (inv_nonneg.2 measureReal_nonneg)
  have hxR : ‖x - x₀‖ ≤ R := by simpa [dist_eq_norm] using (mem_ball.1 hx).le
  gcongr

/-- **The integral of a nonnegative function over a ball is bounded by its values there**, under
an upper bound on the Laplacian: if `f ≥ 0` is `C²` with `Δ f ≤ n A` on `ball x₀ (3 * r)`, where `n`
is the dimension and `A ≥ 0`, then `∫_{ball x₀ r} f ≤ μ(ball 0 (2 * r)) (f y + 2 A r ^ 2)` for every
`y ∈ ball x₀ r`. -/
theorem setIntegral_ball_le_mul_add_of_laplacian_le (hf : ContDiffOn ℝ 2 f (ball x₀ (3 * r)))
    (hf₀ : ∀ x ∈ ball x₀ (3 * r), 0 ≤ f x) (hA : 0 ≤ A)
    (hΔ : ∀ x ∈ ball x₀ (3 * r), Δ f x ≤ finrank ℝ E * A) {y : E} (hy : y ∈ ball x₀ r) :
    ∫ x in ball x₀ r, f x ∂μ ≤ μ.real (ball 0 (2 * r)) * (f y + 2 * A * r ^ 2) := by
  have hr : 0 < r := pos_of_mem_ball hy
  -- The ball of radius `2r` about `y` lies between `ball x₀ r` and `ball x₀ (3 * r)`.
  have hsub : closedBall y (2 * r) ⊆ ball x₀ (3 * r) :=
    closedBall_subset_ball' (by linarith [mem_ball.1 hy])
  have hsub' : ball x₀ r ⊆ ball y (2 * r) :=
    ball_subset_ball' (by linarith [mem_ball'.1 hy])
  have hball := ball_subset_closedBall.trans hsub
  have hint : IntegrableOn f (ball y (2 * r)) μ :=
    ((hf.continuousOn.mono hsub).integrableOn_compact (isCompact_closedBall y _)).mono_set
      ball_subset_closedBall
  have hmean := le_setAverage_ball_add_of_neg_le_laplacian (μ := μ) (f := -f) (hf.neg.mono hball)
    (hf.continuousOn.neg.mono hsub) hA (fun x hx ↦ by
      rw [laplacian_neg, Pi.neg_apply]
      exact neg_le_neg (hΔ x (hball hx))) (by positivity : 0 < 2 * r)
  have hpos : 0 < μ.real (ball y (2 * r)) :=
    ENNReal.toReal_pos (measure_ball_pos μ y (by positivity)).ne' measure_ball_lt_top.ne
  simp only [Pi.neg_apply, setAverage_eq, integral_neg, smul_eq_mul, mul_neg] at hmean
  calc ∫ x in ball x₀ r, f x ∂μ ≤ ∫ x in ball y (2 * r), f x ∂μ :=
        setIntegral_mono_set hint ((ae_restrict_mem measurableSet_ball).mono
          fun x hx ↦ hf₀ x (hball hx)) hsub'.eventuallySubset
    _ ≤ μ.real (ball y (2 * r)) * (f y + 2 * A * r ^ 2) :=
        (inv_mul_le_iff₀ hpos).1 (by linarith)
    _ = _ := by rw [Measure.addHaar_real_ball_center]

end TauCeti
