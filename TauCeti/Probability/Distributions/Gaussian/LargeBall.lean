/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import TauCeti.Probability.Cdf
import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Large balls in Gauss space

Let `γ` be the standard Gaussian measure on a finite-dimensional real inner product space and `Φ`
the standard normal distribution function. For `t ≥ 0`, a `K`-Lipschitz function exceeds its mean
by at most `K (t + 2)` on a set of mass at least `Φ(t)`
(`LipschitzWith.cdf_gaussianReal_le_measureReal_stdGaussian_setOf_le`). In particular, the closed
ball of radius `t + O(1)` about any point has mass at least `Φ(t)`
(`TauCeti.Probability.cdf_gaussianReal_le_measureReal_stdGaussian_closedBall`). The bounded term
depends on the center and on the dimension, but the coefficient of `t` is the sharp one.

The sharp coefficient matters when a convex set `C` is interpolated with large balls `B` centered
at one of its points. For each `r > 0`, the ball and the weight `θ` can be chosen so that
`(1 - θ) • C + θ • B` stays in the open `r`-neighborhood of `C`, while the interpolated level
`(1 - θ) a + θ b`, where `Φ(b) ≤ γ(B)`, is as close to `a + r` as desired
(`Convex.exists_smul_add_smul_closedBall_subset_thickening_of_lt`). Ehrhard's inequality bounds
the mass of such an interpolation from below by `Φ` of the interpolated level, so these balls are
the test sets that lead from it to the enlargement bound `Φ(a + r)` for convex sets.

## References

* A. Ehrhard, *Symétrisation dans l'espace de Gauss*, Math. Scand. 53 (1983),
  281–301, Theorem 3.2.
-/

public section

open MeasureTheory ProbabilityTheory Filter Metric Set Real TauCeti.Probability
open scoped NNReal Pointwise Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For `t ≥ 0`, a `K`-Lipschitz function is at most its mean plus `K (t + 2)` on a set of
standard Gaussian mass at least `Φ(t)`, whatever the dimension. -/
theorem LipschitzWith.cdf_gaussianReal_le_measureReal_stdGaussian_setOf_le {f : E → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) {t : ℝ} (ht : 0 ≤ t) :
    cdf (gaussianReal 0 1) t ≤
      (stdGaussian E).real {x | f x ≤ (∫ y, f y ∂stdGaussian E) + K * (t + 2)} := by
  rcases eq_or_ne K 0 with rfl | hK
  · -- A `0`-Lipschitz function is constant.
    have hi (x : E) : ∫ y, f y ∂stdGaussian E = f x := by
      have hc (y : E) : f y = f x := dist_le_zero.mp (by simpa using hf.dist_le_mul y x)
      exact (integral_congr_ae (.of_forall hc)).trans (by simp)
    rw [eq_univ_of_forall (s := {x | _}) fun x ↦ by simp [hi x], probReal_univ]
    exact cdf_le_one _ _
  -- Concentration bounds the exceptional mass by `exp (-(t + 2) ^ 2 / 2)`, which is at most the
  -- density at `t + 1`, hence at most the mass beyond `t` of the standard normal law.
  have htail := mul_gaussianPDFReal_add_le_measureReal_Ioi_gaussianReal 1 ht (t := 1)
  rw [one_mul, Measure.measureReal_Ioi_eq_one_sub_cdf] at htail
  have hφ : exp (-(t + 2) ^ 2 / 2) ≤ gaussianPDFReal 0 1 (t + 1) := by
    rw [gaussianPDFReal_zero_one, ← div_eq_inv_mul, le_div_iff₀ (by positivity),
      mul_comm, ← le_div_iff₀ (exp_pos _), ← exp_sub,
      show -((t + 1) ^ 2 / 2) - -(t + 2) ^ 2 / 2 = t + 3 / 2 by ring]
    have hπ : √(2 * π) ≤ 3 := sqrt_le_iff.mpr ⟨by norm_num, by linarith [pi_le_four]⟩
    exact (hπ.trans (by nlinarith)).trans (quadratic_le_exp_of_nonneg (by linarith))
  have h := measureReal_sub_integral_ge_le_of_lipschitzWith_stdGaussian E hf
    (t := K * (t + 2)) (by positivity)
  rw [show -(K * (t + 2)) ^ 2 / (2 * (K : ℝ) ^ 2) = -(t + 2) ^ 2 / 2 by field_simp] at h
  rw [← sub_le_sub_iff_left (1 : ℝ), ← probReal_compl_eq_one_sub
    (measurableSet_le hf.continuous.measurable measurable_const)]
  refine (measureReal_mono fun x hx ↦ ?_).trans (h.trans (hφ.trans htail))
  simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hx ⊢
  linarith

namespace TauCeti.Probability

/-- For `t ≥ 0`, the closed ball about `z` whose radius is `t + 2` plus the mean distance to `z`
has standard Gaussian mass at least `Φ(t)`. -/
theorem cdf_gaussianReal_le_measureReal_stdGaussian_closedBall (z : E) {t : ℝ} (ht : 0 ≤ t) :
    cdf (gaussianReal 0 1) t ≤
      (stdGaussian E).real (closedBall z ((∫ y, dist y z ∂stdGaussian E) + (t + 2))) := by
  simpa only [NNReal.coe_one, one_mul, ← mem_closedBall, ofPred_mem_eq] using
    (LipschitzWith.dist_left z).cdf_gaussianReal_le_measureReal_stdGaussian_setOf_le ht

end TauCeti.Probability

/-- **Interpolation of a convex set with large balls.** Let `C` be convex, `z ∈ C` and `r > 0`.
For every real `a` and every `c < a + r` there are a closed ball `B` about `z`, a level `b` with
`Φ(b)` at most the standard Gaussian mass of `B`, and a weight `0 < θ < 1` such that
`(1 - θ) • C + θ • B` lies in the open `r`-neighborhood of `C` and `c < (1 - θ) a + θ b`. -/
theorem Convex.exists_smul_add_smul_closedBall_subset_thickening_of_lt {C : Set E}
    (hC : Convex ℝ C) {z : E} (hz : z ∈ C) {a c r : ℝ} (hr : 0 < r) (hc : c < a + r) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, ∃ R b : ℝ,
      cdf (gaussianReal 0 1) b ≤ (stdGaussian E).real (closedBall z R) ∧
      (1 - θ) • C + θ • closedBall z R ⊆ Metric.thickening r C ∧
      c < (1 - θ) * a + θ * b := by
  let M := ∫ y, dist y z ∂stdGaussian E
  have hM : 0 ≤ M := integral_nonneg fun _ ↦ dist_nonneg
  -- The weight `r / (M + t + 3)` times the radius `M + t + 2` is less than `r`.
  let θ (t : ℝ) := r / (M + t + 3)
  have hθ : Tendsto θ atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ 3 (tendsto_atTop_add_const_left _ M tendsto_id))
  have hlim : Tendsto (fun t ↦ a + r - θ t * (a + M + 3)) atTop (𝓝 (a + r)) := by
    simpa using (hθ.mul_const (a + M + 3)).const_sub (a + r)
  obtain ⟨t, ht, hct, ht1⟩ := ((eventually_ge_atTop 0).and
    ((hlim.eventually (lt_mem_nhds hc)).and (hθ.eventually (gt_mem_nhds zero_lt_one)))).exists
  have hpos : 0 < M + t + 3 := by linarith
  have ht0 : 0 < θ t := div_pos hr hpos
  have he : θ t * (M + t + 3) = r := div_mul_cancel₀ _ hpos.ne'
  refine ⟨θ t, ⟨ht0, ht1⟩, M + (t + 2), t,
    cdf_gaussianReal_le_measureReal_stdGaussian_closedBall z ht, ?_, by linarith⟩
  have hR : θ t * (M + (t + 2)) < r := by linarith
  have hball : θ t • closedBall z (M + (t + 2)) ⊆ θ t • C + ball 0 r := by
    rw [_root_.smul_closedBall _ _ (by linarith), Real.norm_of_nonneg ht0.le]
    refine (closedBall_subset_ball hR).trans ?_
    rw [← singleton_add_ball_zero]
    exact add_subset_add_right (singleton_subset_iff.mpr (smul_mem_smul_set hz))
  refine (add_subset_add_left hball).trans_eq ?_
  rw [← add_assoc, ← hC.add_smul (sub_nonneg.mpr ht1.le) ht0.le, sub_add_cancel, one_smul,
    add_ball_zero]
