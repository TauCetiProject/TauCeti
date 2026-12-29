/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.Calculus.Hardy.Radial.Integral
import TauCeti.Analysis.Calculus.IteratedDeriv.SlowDilation
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Normed.Group.CompactSupport
import TauCeti.MeasureTheory.Integral.Radial.LogPolar

/-!
# The best constant in Hardy's inequality with power weights

Let `E` be a nontrivial finite-dimensional real inner product space of dimension `n` with an
additive Haar measure. Hardy's inequality with power weights
(`TauCeti.hardy_fderiv_rpow_weight_le`) reads

`∫ ‖u(x)‖^p ‖x‖^(s - p) dx ≤ (p / |n + s - p|)^p ∫ ‖Du(x)‖^p ‖x‖^s dx`

for `p ≥ 1` and `p ≠ n + s`. This file shows that the constant cannot be lowered, and that at the
critical exponent `p = n + s` no finite constant works. In both cases the counterexamples are
real-valued smooth functions supported in a compact subset of `E \ {0}`. For instance, in the
plane `∫ u² / ‖x‖²` is not bounded by a multiple of `∫ ‖Du‖²`.

## Main results

* `TauCeti.hardy_fderiv_rpow_weight_sharp`: the constant `(p / |n + s - p|)^p` is best possible.
* `TauCeti.hardy_fderiv_rpow_weight_critical_unbounded`: for `p = n + s` no inequality of this
  form holds.

Both hold for every `p > 0`, although the inequality itself needs `p ≥ 1`.

## Method

Put `a = (n + s - p) / p` and, for `φ` smooth of compact support on the line,
`u(x) = ‖x‖^(-a) φ(log ‖x‖)`. In logarithmic polar coordinates
(`TauCeti.lintegral_rpow_mul_comp_log_norm_rpow_mul`) the two sides become
`∫ ‖u‖^p ‖x‖^(s - p) dx = σ ∫ |φ|^p dt` and `∫ ‖Du‖^p ‖x‖^s dx = σ ∫ |φ' - a φ|^p dt`, where `σ`
is the area of the unit sphere. Replacing `φ` by the dilate `φ(ε t)` and letting `ε → 0`, the
quotient of the second integral by the first tends to `|a|^p`, which is `0` at the critical
exponent.

## References

* A. Bazan and W. Neves, *The Hardy and Caffarelli–Kohn–Nirenberg inequalities revisited*,
  arXiv:1007.2005v1, 2010, Theorems 2.1 and 2.2, where the optimality is stated for `s = 0`.
* R. L. Frank, *Sobolev inequalities and uncertainty principles in mathematical physics, part I*,
  lecture notes, LMU Munich, 2011, Theorem 1.4, where it is stated for `p = 2` and `s = 0`.
-/

public section

noncomputable section

open MeasureTheory Metric Module
open scoped ContDiff ENNReal

namespace TauCeti

/-- The one-dimensional inequality behind the best constant: if `c |a|^p < 1`, then
`c ∫ |φ' - a φ|^p < ∫ |φ|^p` for some smooth `φ` of compact support, namely a slowly
varying one. -/
private theorem exists_mul_lintegral_deriv_sub_mul_lt {p a : ℝ} (hp : 0 < p) {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (h : c * ‖a‖ₑ ^ p < 1) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      c * ∫⁻ t, ‖deriv φ t - a * φ t‖ₑ ^ p < ∫⁻ t, ‖φ t‖ₑ ^ p := by
  have ha : ‖a‖ₑ ^ p < 1 / c :=
    (ENNReal.lt_div_iff_mul_lt (.inr (ENNReal.rpow_ne_top_of_nonneg hp.le eNorm_ne_top))
      (.inl hc)).2 (by rwa [mul_comm])
  obtain ⟨φ, hφ, hφc, hlt⟩ :=
    exists_lintegral_sum_mul_iteratedDeriv_lt hp ![-a, 1] (c := 1 / c) (by simpa using ha)
  refine ⟨φ, hφ, hφc, ENNReal.mul_lt_of_lt_div' ?_⟩
  simpa [Fin.sum_univ_two, neg_add_eq_sub, div_eq_mul_inv, mul_comm] using hlt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The norm of the derivative of the radial function `‖x‖^(-a) φ(log ‖x‖)` is
`‖x‖^(-a - 1) |φ' - a φ|(log ‖x‖)`. -/
private theorem eNorm_fderiv_radialLogProfile_norm {a : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) {x : E} (hx : x ≠ 0) :
    ‖fderiv ℝ (fun y : E ↦ radialLogProfile a φ ‖y‖) x‖ₑ =
      ENNReal.ofReal (‖x‖ ^ (-a - 1)) *
        ‖deriv φ (Real.log ‖x‖) - a * φ (Real.log ‖x‖)‖ₑ := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hd := hasDerivAt_radialLogProfile (a := a) hx'
    (hφ.differentiable (by simp) (Real.log ‖x‖)).hasDerivAt
  have hD := (hd.differentiableAt.hasFDerivAt_comp_norm
    (hφc.zero_notMem_tsupport_radialLogProfile a)).fderiv
  have hr : 0 ≤ ‖x‖ ^ (-a - 1) := by positivity
  simp [hD, hd.deriv, ← ofReal_norm, norm_smul, hx, abs_of_nonneg hr, ENNReal.ofReal_mul hr]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The common form of the best constant and of the critical exponent: with
`a = (n + s - p) / p`, no finite constant `c` with `c |a|^p < 1` is admissible in Hardy's
inequality with power weights. -/
private theorem exists_mul_lintegral_fderiv_rpow_weight_lt {p s : ℝ} (hp : 0 < p) {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (h : c * ‖(finrank ℝ E + s - p) / p‖ₑ ^ p < 1) :
    ∃ u : E → ℝ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ (0 : E) ∉ tsupport u ∧
      c * ∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ p * ENNReal.ofReal (‖x‖ ^ s) ∂μ <
        ∫⁻ x, ‖u x‖ₑ ^ p * ENNReal.ofReal (‖x‖ ^ (s - p)) ∂μ := by
  set a : ℝ := (finrank ℝ E + s - p) / p
  have hap : a * p = finrank ℝ E + s - p := div_mul_cancel₀ _ hp.ne'
  obtain ⟨φ, hφ, hφc, hlt⟩ := exists_mul_lintegral_deriv_sub_mul_lt hp hc h
  have h0 := hφc.zero_notMem_tsupport_radialLogProfile a
  refine ⟨fun x ↦ radialLogProfile a φ ‖x‖, (hφ.radialLogProfile hφc a).comp_norm h0,
    (hφc.radialLogProfile a).comp_norm, fun h' ↦ h0 ?_, ?_⟩
  · simpa using tsupport_comp_subset_preimage (radialLogProfile a φ) continuous_norm h'
  have hDu : ∫⁻ x, ‖fderiv ℝ (fun y : E ↦ radialLogProfile a φ ‖y‖) x‖ₑ ^ p *
      ENNReal.ofReal (‖x‖ ^ s) ∂μ =
        finrank ℝ E * μ (ball 0 1) * ∫⁻ t, ‖deriv φ t - a * φ t‖ₑ ^ p := by
    have hm : Measurable fun t ↦ ‖deriv φ t - a * φ t‖ₑ :=
      ((hφ.continuous_deriv (by simp)).sub (continuous_const.mul hφ.continuous)).eNorm.measurable
    rw [← lintegral_rpow_mul_comp_log_norm_rpow_mul μ hm (b := -a - 1) (w := s)
      (by linarith)]
    refine lintegral_congr_ae ?_
    filter_upwards [μ.ae_ne 0] with x hx
    rw [eNorm_fderiv_radialLogProfile_norm hφ hφc hx]
  rw [lintegral_radialLogProfile_norm_rpow_mul μ hφ.continuous.measurable (by linarith), hDu,
    mul_left_comm]
  refine ENNReal.mul_lt_mul_right (mul_ne_zero ?_ (measure_ball_pos μ 0 one_pos).ne')
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_lt_top.ne) hlt
  exact_mod_cast (finrank_pos (R := ℝ) (M := E)).ne'

/-- **The constant in Hardy's inequality with power weights is best possible.** Let `E` be a
nontrivial real inner product space of finite dimension `n` with an additive Haar measure, `p > 0`
and `s` real. For every `c < (p / |n + s - p|)^p` there is a smooth real-valued function `u`,
supported in a compact subset of `E \ {0}`, with
`c ∫ ‖Du‖^p ‖x‖^s < ∫ ‖u‖^p ‖x‖^(s - p)`. This is the converse of
`TauCeti.hardy_fderiv_rpow_weight_le`. At the critical exponent `p = n + s` the bound on `c` reads
`c < 0` and the statement is empty; see
`TauCeti.hardy_fderiv_rpow_weight_critical_unbounded` for that case. -/
theorem hardy_fderiv_rpow_weight_sharp {p s : ℝ} (hp : 0 < p) {c : ℝ≥0∞}
    (hc : c < ENNReal.ofReal ((p / |finrank ℝ E + s - p|) ^ p)) :
    ∃ u : E → ℝ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ (0 : E) ∉ tsupport u ∧
      c * ∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ p * ENNReal.ofReal (‖x‖ ^ s) ∂μ <
        ∫⁻ x, ‖u x‖ₑ ^ p * ENNReal.ofReal (‖x‖ ^ (s - p)) ∂μ := by
  refine exists_mul_lintegral_fderiv_rpow_weight_lt μ hp hc.ne_top ?_
  have hb : 0 < |finrank ℝ E + s - p| := by
    refine abs_pos.2 fun h0 ↦ ?_
    simp [h0, hp.ne'] at hc
  have hA : ‖(finrank ℝ E + s - p) / p‖ₑ ^ p =
      ENNReal.ofReal ((|finrank ℝ E + s - p| / p) ^ p) := by
    rw [← ofReal_norm, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg hp.le,
      ENNReal.ofReal_rpow_of_pos (div_pos hb hp)]
  have hpos : 0 < (|finrank ℝ E + s - p| / p) ^ p := Real.rpow_pos_of_pos (div_pos hb hp) p
  have hinv : p / |finrank ℝ E + s - p| * (|finrank ℝ E + s - p| / p) = 1 := by
    rw [div_mul_div_cancel₀ hb.ne', div_self hp.ne']
  calc c * ‖(finrank ℝ E + s - p) / p‖ₑ ^ p
      < ENNReal.ofReal ((p / |finrank ℝ E + s - p|) ^ p) *
          ENNReal.ofReal ((|finrank ℝ E + s - p| / p) ^ p) := by
        rw [hA]
        exact ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top hc
    _ = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity),
          hinv]
        simp

/-- **There is no Hardy inequality at the critical exponent.** Let `E` be a nontrivial real inner
product space of finite dimension `n` with an additive Haar measure, and `p > 0` with
`p = n + s`. For every finite `C` there is a smooth real-valued function `u`, supported in a
compact subset of `E \ {0}`, with `C ∫ ‖Du‖^p ‖x‖^s < ∫ ‖u‖^p ‖x‖^(s - p)`. For `n = p = 2` and
`s = 0`, the integral `∫ u² / ‖x‖²` over the plane is not bounded by a multiple of
`∫ ‖Du‖²`. -/
theorem hardy_fderiv_rpow_weight_critical_unbounded {p s : ℝ} (hp : 0 < p)
    (hps : p = finrank ℝ E + s) {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    ∃ u : E → ℝ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ (0 : E) ∉ tsupport u ∧
      C * ∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ p * ENNReal.ofReal (‖x‖ ^ s) ∂μ <
        ∫⁻ x, ‖u x‖ₑ ^ p * ENNReal.ofReal (‖x‖ ^ (s - p)) ∂μ :=
  exists_mul_lintegral_fderiv_rpow_weight_lt μ hp hC <| by
    simp [← hps, hp]

end TauCeti
