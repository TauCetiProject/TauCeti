/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.Calculus.Hardy.Radial.Integral
import TauCeti.Analysis.Calculus.Hardy.Radial.Laplacian
import TauCeti.Analysis.Calculus.IteratedDeriv.SlowDilation
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Normed.Group.CompactSupport

/-!
# The best constant in Rellich's inequality

Let `E` be a real inner product space of finite dimension `n` with an additive Haar measure.
Rellich's inequality (`TauCeti.rellich_le`) reads

`(n (n - 4) / 4)² ∫ u² / ‖x‖⁴ ≤ ∫ (Δu)²`

for `n ≥ 4` and compactly supported real `C²` functions `u`. This file shows that the constant
cannot be raised, even if only smooth functions supported in a compact subset of `E \ {0}` are
considered.

## Main results

* `TauCeti.rellich_sharp`: the constant `(n (n - 4) / 4)²` is best possible.

The counterexamples exist in every dimension `n ≥ 1`. In dimensions one to three they show that a
lower bound for `∫ (Δu)²` by `∫ u² / ‖x‖⁴` on functions vanishing near the origin has a constant of
at most `(n (n - 4) / 4)²`.

## Method

Put `a = (n - 4) / 2` and, for `φ` smooth of compact support on the line,
`u(x) = ‖x‖ ^ (-a) φ(log ‖x‖)`. For this `a` the Laplacian of `u` is
`‖x‖ ^ (-n / 2) (φ'' + 2 φ' - k φ)(log ‖x‖)` with `k = n (n - 4) / 4`, so in logarithmic polar
coordinates the two sides become `∫ (Δu)² = σ ∫ (φ'' + 2 φ' - k φ)²` and
`∫ u² / ‖x‖⁴ = σ ∫ φ²`, where `σ` is the area of the unit sphere. On slowly varying `φ` the
quotient of the two integrals on the line is arbitrarily close to `k²`.

## References

* A. Bazan and W. Neves, *The Hardy and Caffarelli–Kohn–Nirenberg inequalities revisited*,
  arXiv:1007.2005v1, 2010, Theorem 4.1, where the optimality is stated without proof.
-/

public section

open MeasureTheory Metric Module
open scoped ContDiff ENNReal Laplacian

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The square integral of `‖x‖ ^ (-b) g(log ‖x‖)` against `‖x‖ ^ (-m)`, for the exponent with
`2 b + m = n`, is the area of the unit sphere times the square integral of `g`. -/
private theorem lintegral_radialLogProfile_norm_sq_div {b : ℝ} {m : ℕ}
    (hb : 2 * b + m = finrank ℝ E) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫⁻ x, ‖radialLogProfile b g ‖x‖‖ₑ ^ 2 / ‖x‖ₑ ^ m ∂μ =
      finrank ℝ E * μ (ball 0 1) * ∫⁻ t, ‖g t‖ₑ ^ 2 := by
  rw [← funext fun t ↦ ENNReal.rpow_two ‖g t‖ₑ, ← lintegral_radialLogProfile_norm_rpow_mul μ
    hg.measurable (a := b) (w := -m) (by linarith)]
  refine lintegral_congr_ae ?_
  filter_upwards [μ.ae_ne 0] with x hx
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [ENNReal.rpow_two, Real.rpow_neg hr.le, Real.rpow_natCast, ENNReal.ofReal_inv_of_pos
    (by positivity), ENNReal.ofReal_pow hr.le, ofReal_norm, div_eq_mul_inv]

/-- **The constant in Rellich's inequality is best possible.** Let `E` be a nontrivial real inner
product space of finite dimension `n` with an additive Haar measure. For every
`c > (n (n - 4) / 4)²` there is a smooth real-valued function `u`, supported in a compact subset of
`E \ {0}`, with `∫ (Δu)² < c ∫ u² / ‖x‖⁴`. For `n ≥ 4` this is the converse of
`TauCeti.rellich_le`. -/
theorem rellich_sharp {c : ℝ≥0∞}
    (hc : ENNReal.ofReal (((finrank ℝ E : ℝ) * (finrank ℝ E - 4) / 4) ^ 2) < c) :
    ∃ u : E → ℝ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ (0 : E) ∉ tsupport u ∧
      ∫⁻ x, ‖Δ u x‖ₑ ^ 2 ∂μ < c * ∫⁻ x, ‖u x‖ₑ ^ 2 / ‖x‖ₑ ^ 4 ∂μ := by
  set n : ℝ := (finrank ℝ E : ℝ) with hn
  set k : ℝ := n * (n - 4) / 4 with hk
  set a : ℝ := (n - 4) / 2 with ha
  obtain ⟨φ, hφ, hφc, hlt⟩ := exists_lintegral_sum_mul_iteratedDeriv_lt two_pos ![-k, 2, 1]
    (c := c) (by simpa [← ofReal_norm, ← ENNReal.ofReal_pow] using hc)
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hL : Continuous fun t ↦ -k * φ t + 2 * deriv φ t + deriv (deriv φ) t :=
    ((hφ.continuous.const_mul _).add ((hφ.continuous_deriv (by simp)).const_mul _)).add
      (by simpa [iteratedDeriv_succ] using hφ2.continuous_iteratedDeriv 2 le_rfl)
  have h0 := hφc.zero_notMem_tsupport_radialLogProfile a
  refine ⟨fun x ↦ radialLogProfile a φ ‖x‖, (hφ.radialLogProfile hφc a).comp_norm h0,
    (hφc.radialLogProfile a).comp_norm, fun h' ↦ h0 ?_, ?_⟩
  · simpa using tsupport_comp_subset_preimage (radialLogProfile a φ) continuous_norm h'
  have hΔ : ∫⁻ x, ‖Δ (fun y : E ↦ radialLogProfile a φ ‖y‖) x‖ₑ ^ 2 ∂μ =
      finrank ℝ E * μ (ball 0 1) * ∫⁻ t, ‖-k * φ t + 2 * deriv φ t + deriv (deriv φ) t‖ₑ ^ 2 := by
    rw [← lintegral_radialLogProfile_norm_sq_div μ (b := a + 2) (m := 0)
      (by rw [ha, ← hn]; push_cast; ring) hL]
    refine lintegral_congr_ae ?_
    filter_upwards [μ.ae_ne 0] with x hx
    rw [laplacian_radialLogProfile_norm a hφ2.contDiffAt hx, pow_zero, div_one, ← hn]
    congr 4 with t
    rw [hk, ha]
    ring
  have hσ0 : (finrank ℝ E : ℝ≥0∞) * μ (ball 0 1) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast finrank_pos.ne') (measure_ball_pos μ 0 one_pos).ne'
  rw [hΔ, lintegral_radialLogProfile_norm_sq_div μ (m := 4)
    (by rw [ha, ← hn]; push_cast; ring) hφ.continuous, mul_left_comm]
  refine ENNReal.mul_lt_mul_right hσ0
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_lt_top.ne) ?_
  simpa [Fin.sum_univ_three, iteratedDeriv_succ, add_assoc] using hlt

end TauCeti
