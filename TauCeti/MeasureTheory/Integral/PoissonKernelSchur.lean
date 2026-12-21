/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.MeasureTheory.Integral.SchurTest
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Schur bounds for Poisson-type scale kernels

On a finite-dimensional real normed space `E` of dimension `n` equipped with an additive Haar
measure `μ`, the scale-`r` Poisson-type kernel

`k_r(x, y) = r ^ δ / (r + dist x y) ^ (n + δ)`

(`δ > 0`, `r ≥ 0`) has uniformly bounded row and column integrals: splitting at `closedBall 0 r`
gives `μ.real (ball 0 1)` from the interior ball and `μ.real (ball 0 1) * (n / δ)` from the
exterior tail (`TauCeti.setLIntegral_ofReal_rpow_div_add_norm_rpow_compl_closedBall_le`).
Applying the uniform bilinear Schur test (`TauCeti.lintegral_lintegral_mul_mul_le_of_le`) then
bounds the bilinear form on `Lᵖ × L^q` for Hölder conjugate exponents `p` and `q`, with constant
`μ.real (ball 0 1) * (1 + n / δ)` independent of the scale `r`.

## Main declarations

* `TauCeti.lintegral_ofReal_rpow_div_add_dist_rpow_le`: uniform row/column `lintegral` bound
  `μ.real (ball 0 1) * (1 + n / δ)` independent of `r ≥ 0` and `x ∈ E`.
* `TauCeti.lintegral_lintegral_mul_ofReal_rpow_div_add_dist_rpow_mul_le`: `Lᵖ`–`L^q` bilinear
  Schur bound for `r ^ δ / (r + dist x y) ^ (n + δ)`.

## References

* G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed.,
  Theorem 6.18.
-/

public section

namespace TauCeti

open MeasureTheory Metric
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Uniform row/column `lintegral` bound for `y ↦ r ^ δ / (r + dist x y) ^ (n + δ)`: its
integral with respect to any additive Haar measure `μ` is at most
`μ.real (ball 0 1) * (1 + n / δ)`, independent of `r ≥ 0` and `x ∈ E`. -/
theorem lintegral_ofReal_rpow_div_add_dist_rpow_le {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) (x : E) :
    ∫⁻ y : E, ENNReal.ofReal (r ^ δ / (r + dist x y) ^ ((Module.finrank ℝ E : ℝ) + δ)) ∂μ ≤
      ENNReal.ofReal (μ.real (ball (0 : E) 1) * (1 + (Module.finrank ℝ E : ℝ) / δ)) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [Real.zero_rpow hδ.ne']
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  rw [← lintegral_add_right_eq_self _ x]
  simp only [dist_comm x, dist_eq_norm, add_sub_cancel_right]
  have h1 : ∫⁻ y in closedBall (0 : E) r, ENNReal.ofReal (r ^ δ / (r + ‖y‖) ^ (n + δ)) ∂μ ≤
      ENNReal.ofReal (μ.real (ball (0 : E) 1)) :=
    calc ∫⁻ y in closedBall (0 : E) r, ENNReal.ofReal (r ^ δ / (r + ‖y‖) ^ (n + δ)) ∂μ
        ≤ ∫⁻ _ in closedBall (0 : E) r, ENNReal.ofReal (r ^ (-n)) ∂μ :=
          setLIntegral_mono' measurableSet_closedBall fun y _ ↦ ENNReal.ofReal_le_ofReal <|
            (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hr _)
              (Real.rpow_le_rpow hr.le (by linarith [norm_nonneg y]) (by positivity))).trans_eq <|
              by rw [← Real.rpow_sub hr, show δ - (n + δ) = -n by ring]
      _ = ENNReal.ofReal (μ.real (ball (0 : E) 1)) := by
          rw [setLIntegral_const, Measure.addHaar_closedBall μ 0 hr.le, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity)]
          rw [← Real.rpow_natCast r, ← Real.rpow_add hr]
          simp [n, Measure.real_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  rw [← lintegral_add_compl _ measurableSet_closedBall]
  exact (add_le_add h1
    (setLIntegral_ofReal_rpow_div_add_norm_rpow_compl_closedBall_le (mu := μ) hδ hr.le)).trans_eq
    (by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring)

/-- **Schur's test** for the scale-`r` kernel `(x, y) ↦ r ^ δ / (r + dist x y) ^ (n + δ)`: for
Hölder conjugate exponents `p, q : ℝ≥0∞` and a.e. measurable `f, g : E → ℝ≥0∞`,
`∫⁻ x, ∫⁻ y, f x * (r ^ δ / (r + dist x y) ^ (n + δ) * g y) ∂μ ∂μ ≤
μ.real (ball 0 1) * (1 + n / δ) * ‖f‖_p * ‖g‖_q`. -/
theorem lintegral_lintegral_mul_ofReal_rpow_div_add_dist_rpow_mul_le {δ r : ℝ} (hδ : 0 < δ)
    (hr : 0 ≤ r) {f g : E → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] :
    ∫⁻ x, ∫⁻ y,
      f x * (ENNReal.ofReal (r ^ δ / (r + dist x y) ^ ((Module.finrank ℝ E : ℝ) + δ)) * g y)
      ∂μ ∂μ ≤
      ENNReal.ofReal (μ.real (ball (0 : E) 1) * (1 + (Module.finrank ℝ E : ℝ) / δ)) *
        eLpNorm f p μ * eLpNorm g q μ := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [Real.zero_rpow hδ.ne']
  have hcont : Continuous fun p : E × E ↦
      r ^ δ / (r + dist p.1 p.2) ^ ((Module.finrank ℝ E : ℝ) + δ) := by
    refine continuous_const.div ?_ fun p ↦
      (Real.rpow_pos_of_pos (by linarith [dist_nonneg (x := p.1) (y := p.2)]) _).ne'
    exact (continuous_const.add continuous_dist).rpow_const fun p ↦
      Or.inl (by linarith [dist_nonneg (x := p.1) (y := p.2)] : (0 : ℝ) < r + dist p.1 p.2).ne'
  have hk : AEMeasurable (Function.uncurry fun x y : E ↦
      ENNReal.ofReal (r ^ δ / (r + dist x y) ^ ((Module.finrank ℝ E : ℝ) + δ))) (μ.prod μ) :=
    (ENNReal.continuous_ofReal.comp hcont).measurable.aemeasurable
  exact lintegral_lintegral_mul_mul_le_of_le hk hf hg (p := p) (q := q)
    (ae_of_all _ fun x ↦ lintegral_ofReal_rpow_div_add_dist_rpow_le hδ hr.le x)
    (ae_of_all _ fun y ↦ by
      simpa only [dist_comm] using lintegral_ofReal_rpow_div_add_dist_rpow_le hδ hr.le y)

end TauCeti
