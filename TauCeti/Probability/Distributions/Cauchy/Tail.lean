/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# The two-sided tail of the Cauchy law

For the Cauchy law of location `x₀` and scale `γ ≠ 0`, the two-sided tail
`N(r) = P(|X - x₀| ≥ r)` is `1 - (2 / π) arctan (r / γ)` for `r ≥ 0`. It decays like
`2 γ / (π r)`: `r N(r) → 2 γ / π` as `r → ∞`. Consequently the tail is regularly varying of index
`-1`: `N(r C) / N(r) → 1 / C` for every `C > 0`. Tail recursions `N(r C) ≤ q N(r)` for every
`q ∈ (0, 1)`, which give moments of every order, therefore fail for the Cauchy law, in accordance
with its lack of a first moment.

## Main results

* `TauCeti.Probability.measureReal_le_abs_sub_cauchyMeasure`: the two-sided tail formula.
* `TauCeti.Probability.tendsto_mul_measureReal_le_abs_sub_cauchyMeasure`: `r N(r) → 2 γ / π`. This
  also holds at scale zero, where the law is a point mass and the tail vanishes for `r > 0`.
* `TauCeti.Probability.isRegularlyVarying_measureReal_le_abs_sub_cauchyMeasure`: the tail is
  regularly varying of index `-1`, so `N(r C) / N(r) → 1 / C`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace TauCeti.Probability

/-- `arctan u / u → 1` as `u → 0`: the derivative of the arctangent at `0` is `1`. -/
private theorem tendsto_inv_mul_arctan_nhdsNE_zero :
    Tendsto (fun u : ℝ ↦ u⁻¹ * Real.arctan u) (𝓝[≠] 0) (𝓝 1) := by
  simpa using hasDerivAt_iff_tendsto_slope_zero.1 (Real.hasDerivAt_arctan 0)

/-- **The two-sided tail of the Cauchy law.** For the Cauchy law of location `x₀` and scale
`γ ≠ 0`, the set `{y | r ≤ |y - x₀|}` has mass `1 - (2 / π) arctan (r / γ)` for `r ≥ 0`. -/
theorem measureReal_le_abs_sub_cauchyMeasure (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) {r : ℝ}
    (hr : 0 ≤ r) :
    (cauchyMeasure x₀ γ).real {y | r ≤ |y - x₀|} = 1 - 2 / Real.pi * Real.arctan (r / γ) := by
  have : NullSingletonClass (cauchyMeasure x₀ γ) := by
    rw [cauchyMeasure_of_scale_ne_zero x₀ hγ]
    infer_instance
  have hset : {y | r ≤ |y - x₀|} = (Metric.ball x₀ r)ᶜ := by
    ext y
    simp [Real.dist_eq]
  have hball : (cauchyMeasure x₀ γ) (Metric.ball x₀ r) =
      (cauchyMeasure x₀ γ) (Metric.closedBall x₀ r) := by
    rw [Real.ball_eq_Ioo, Real.closedBall_eq_Icc, measure_congr Ioo_ae_eq_Icc]
  have hnn : 0 ≤ 2 / Real.pi * Real.arctan (r / γ) :=
    mul_nonneg (by positivity) (Real.arctan_nonneg.2 (by positivity))
  rw [hset, measureReal_compl measurableSet_ball, probReal_univ, measureReal_def, hball,
    cauchyMeasure_closedBall x₀ hγ, ENNReal.toReal_ofReal hnn]

/-- **The tail of the Cauchy law decays like `2 γ / (π r)`.** For the Cauchy law of location `x₀`
and scale `γ`, `r P(|X - x₀| ≥ r) → 2 γ / π` as `r → ∞`. At scale zero the law is the point mass
at `x₀` and both sides are `0`. -/
theorem tendsto_mul_measureReal_le_abs_sub_cauchyMeasure (x₀ : ℝ) (γ : ℝ≥0) :
    Tendsto (fun r ↦ r * (cauchyMeasure x₀ γ).real {y | r ≤ |y - x₀|}) atTop
      (𝓝 (2 * γ / Real.pi)) := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · -- The point mass at `x₀` gives no mass to `{y | r ≤ |y - x₀|}` once `r > 0`.
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    have : x₀ ∉ {y | r ≤ |y - x₀|} := by simpa using hr
    simp [cauchyMeasure_zero_scale, measureReal_def, indicator_of_notMem this]
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hγ)
  -- Along `u = γ / r → 0`, `r N(r) = (2 γ / π) (arctan u / u)`.
  have hu : Tendsto (fun r : ℝ ↦ (γ : ℝ) / r) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop tendsto_id,
      by filter_upwards [eventually_gt_atTop 0] with r hr using div_ne_zero hγ'.ne' hr.ne'⟩
  have h := (tendsto_inv_mul_arctan_nhdsNE_zero.comp hu).const_mul (2 * γ / Real.pi)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [Function.comp_apply, measureReal_le_abs_sub_cauchyMeasure x₀ hγ hr.le,
    ← inv_div (γ : ℝ) r, Real.arctan_inv_of_pos (div_pos hγ' hr)]
  field_simp
  ring

/-- **The tail of the Cauchy law is regularly varying of index `-1`.** For the Cauchy law of
location `x₀` and scale `γ ≠ 0`, `r ↦ P(|X - x₀| ≥ r)` is eventually positive and
`P(|X - x₀| ≥ r C) / P(|X - x₀| ≥ r) → C⁻¹` as `r → ∞`, for every `C > 0`. -/
theorem isRegularlyVarying_measureReal_le_abs_sub_cauchyMeasure (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    IsRegularlyVarying (-1) fun r ↦ (cauchyMeasure x₀ γ).real {y | r ≤ |y - x₀|} := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hγ)
  refine (isRegularlyVarying_rpow (-1)).of_tendsto_div
    ((tendsto_mul_measureReal_le_abs_sub_cauchyMeasure x₀ γ).congr fun r ↦ ?_)
    (div_pos (mul_pos two_pos hγ') Real.pi_pos)
  rw [Real.rpow_neg_one, div_inv_eq_mul, mul_comm]

end TauCeti.Probability
