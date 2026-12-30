/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.MeasureTheory.Integral.TruncatedMoment
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Basic
import Mathlib.MeasureTheory.Measure.TightNormed
import TauCeti.Analysis.Asymptotics.RegularVariation.Sequence
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.CentralLimitTheorem.SlowVariation
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Norming
import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.TruncatedMoments
import TauCeti.Probability.InfinitelyDivisible.Gaussian

/-!
# The domain of attraction of the Gaussian law

Let `μ` be a law on `ℝ` that is not a point mass, with truncated second moment
`L₀ x = ∫_{[-x, x]} y² dμ` (`TauCeti.truncSecondMoment`). For `v ≠ 0`, normalized sums
`(S n - b n) / a n` of independent draws from `μ` converge in distribution to `N(m, v)`, for some
`a n > 0` and `b n`, iff `L₀` is slowly varying, that is, regularly varying with index `0`. Every
law with finite variance satisfies this condition, and so do some laws with infinite variance.

A point mass at `c ≠ 0` has a slowly varying `L₀`, but its normalized sums are constants, so the
condition that `μ` is not a point mass cannot be omitted. It is not needed for the necessity of
slow variation.

## Main results

* `TauCeti.IsInDomainOfAttraction.isRegularlyVarying_truncSecondMoment`: a law in the domain of
  attraction of `N(m, v)`, `v ≠ 0`, has a slowly varying truncated second moment.
* `TauCeti.isInDomainOfAttraction_gaussianReal_iff`: the characterization.

## Implementation notes

*Necessity.* If the second moment is finite, `L₀` converges to it, and it is positive. Otherwise the
limit theorem gives `n Var(X 1{|X| ≤ a n}) / (a n)² → v`, and the square of the truncated mean is
`o(L₀ (a n))`, so `n L₀ (a n) / (a n)² → v`. The norming constants `a n` are regularly varying with
index `1 / 2`, so the sequence `L₀ (a n)` is slowly varying, and since `L₀` is nondecreasing, `L₀`
itself is (`TauCeti.IsRegularlyVarying.of_monotone_of_natCeil_comp`).

*Sufficiency.* The truncated second moment `L` of the centred law is slowly varying as well.
Choose `a n → ∞` with `n L (a n) / (a n)² → v`
(`TauCeti.exists_tendsto_natCast_mul_truncSecondMoment_div_sq`), and apply the central limit theorem
under slow variation.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, Theorem 6.18, p. 139.
* V. V. Petrov, *Sums of Independent Random Variables*, Springer, 1975, Theorem IV.13, p. 90.
* A. Klenke, *Probability Theory: A Comprehensive Course*, 3rd ed., Universitext, Springer,
  2020, Theorem 16.28, p. 387.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal

namespace TauCeti

/-! ### Truncated means and variances -/

/-- The square of the truncation `y 1{|y| ≤ x}` is integrable against a finite measure. -/
private theorem integrable_sq_truncate (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ] (x : ℝ) :
    Integrable (fun y ↦ truncate x y ^ 2) μ := by
  have h := ((by fun_prop : Continuous fun y : ℝ ↦ y ^ 2).integrableOn_Icc
    (a := -x) (b := x) (μ := μ)).integrable_indicator measurableSet_Icc
  refine h.congr (ae_of_all _ fun y ↦ ?_)
  by_cases hy : y ∈ Icc (-x) x <;> simp [truncate_def, hy]

/-- For `K ≥ 0` and `s > 0`, the truncated mean at `x` is at most
`K μ(ℝ) + s L₀ x + μ {|y| > K} / (4 s)` in absolute value, where `L₀` is the truncated second
moment: if `|y| > K`, then `|y| ≤ s y² + 1 / (4 s)`. -/
private theorem abs_integral_truncate_le (μ : Measure ℝ) [IsFiniteMeasure μ] {x K s : ℝ}
    (hK : 0 ≤ K) (hs : 0 < s) :
    |∫ y, truncate x y ∂μ| ≤
      K * μ.real univ + s * truncSecondMoment μ x + (4 * s)⁻¹ * μ.real {y | K < |y|} := by
  have hms : MeasurableSet {y : ℝ | K < |y|} := measurableSet_lt (by fun_prop) (by fun_prop)
  have hsq := integrable_sq_truncate μ x
  have hind : Integrable ({y : ℝ | K < |y|}.indicator fun _ ↦ (4 * s)⁻¹) μ :=
    (integrable_const _).indicator hms
  have hadd : Integrable (fun y ↦ K + s * truncate x y ^ 2) μ :=
    (integrable_const K).add (hsq.const_mul _)
  have hpt y : |truncate x y| ≤
      K + s * truncate x y ^ 2 + {y : ℝ | K < |y|}.indicator (fun _ ↦ (4 * s)⁻¹) y := by
    rcases le_or_gt |y| K with hy | hy
    · rw [indicator_of_notMem (s := {y : ℝ | K < |y|}) hy.not_gt, add_zero]
      exact ((abs_truncate_le_abs x y).trans hy).trans (le_add_of_nonneg_right (by positivity))
    · rw [indicator_of_mem (s := {y : ℝ | K < |y|}) hy, ← sq_abs (truncate x y)]
      have h : |truncate x y| ≤ s * |truncate x y| ^ 2 + (4 * s)⁻¹ := by
        rw [← sub_nonneg]
        have : s * |truncate x y| ^ 2 + (4 * s)⁻¹ - |truncate x y| =
            (2 * s * |truncate x y| - 1) ^ 2 / (4 * s) := by
          field_simp
          ring
        rw [this]
        positivity
      linarith
  calc |∫ y, truncate x y ∂μ| ≤ ∫ y, |truncate x y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ y, (K + s * truncate x y ^ 2 +
          {y : ℝ | K < |y|}.indicator (fun _ ↦ (4 * s)⁻¹) y) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (hadd.add hind)
          (ae_of_all _ hpt)
    _ = _ := by
        rw [integral_add hadd hind, integral_add (integrable_const K) (hsq.const_mul _),
          integral_const_mul, μ.integral_sq_truncate, integral_indicator hms, setIntegral_const,
          integral_const, smul_eq_mul, smul_eq_mul, mul_comm (μ.real univ),
          mul_comm (μ.real {y | K < |y|})]

/-- If `μ` has infinite second moment, then the square of the truncated mean is negligible with
respect to the truncated second moment. -/
private theorem tendsto_sq_integral_truncate_div {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h2 : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂μ = ∞) :
    Tendsto (fun x ↦ (∫ y, truncate x y ∂μ) ^ 2 / truncSecondMoment μ x) atTop (𝓝 0) := by
  have hs : Tendsto (fun x ↦ √(truncSecondMoment μ x)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_truncSecondMoment_atTop h2)
  suffices h : Tendsto (fun x ↦ (∫ y, truncate x y ∂μ) / √(truncSecondMoment μ x)) atTop (𝓝 0) by
    simpa [div_pow, sq_sqrt, truncSecondMoment_nonneg] using h.pow 2
  refine Metric.tendsto_nhds.2 fun δ hδ ↦ ?_
  -- the mass of `{K < |y|}` is at most `(δ / 2)²` for some `K`
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ μ.real {y | K < |y|} ≤ (δ / 2) ^ 2 := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_measure_norm_gt_of_isTightMeasureSet (isTightMeasureSet_singleton (μ := μ)))
    simp only [iSup_singleton, ENNReal.toReal_zero, Real.norm_eq_abs] at h
    exact ((eventually_ge_atTop 0).and
      (h.eventually_le_const (by positivity : 0 < (δ / 2) ^ 2))).exists
  filter_upwards [hs.eventually_gt_atTop 0,
    (hs.const_div_atTop (K * μ.real univ)).eventually_lt_const (half_pos hδ)]
    with x hr hKx
  set r := √(truncSecondMoment μ x)
  have hr2 : truncSecondMoment μ x = r ^ 2 := (sq_sqrt (truncSecondMoment_nonneg _ _)).symm
  rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hr, div_lt_iff₀ hr]
  rw [div_lt_iff₀ hr] at hKx
  calc |∫ y, truncate x y ∂μ|
      ≤ K * μ.real univ + δ / (4 * r) * r ^ 2 + (4 * (δ / (4 * r)))⁻¹ * μ.real {y | K < |y|} :=
        hr2 ▸ abs_integral_truncate_le μ hK0 (by positivity)
    _ ≤ K * μ.real univ + δ / (4 * r) * r ^ 2 + (4 * (δ / (4 * r)))⁻¹ * (δ / 2) ^ 2 := by gcongr
    _ = K * μ.real univ + δ / 2 * r := by field_simp; ring
    _ < δ * r := by linarith

/-- For a finite measure with infinite second moment and `a n → ∞`, the square of the truncated mean
at `a n` may be omitted from the limit of `n (L₀ (a n) - (∫_{[-a n, a n]} y dμ)²) / (a n)²`, where
`L₀` is the truncated second moment. -/
private theorem tendsto_natCast_mul_truncSecondMoment_div_sq {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h2 : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂μ = ∞) {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) {v : ℝ}
    (hv : Tendsto (fun n : ℕ ↦ n * (truncSecondMoment μ (a n) - (∫ y, truncate (a n) y ∂μ) ^ 2) /
      a n ^ 2) atTop (𝓝 v)) :
    Tendsto (fun n : ℕ ↦ n * truncSecondMoment μ (a n) / a n ^ 2) atTop (𝓝 v) := by
  have hone := ((tendsto_sq_integral_truncate_div h2).comp ha).const_sub 1
  rw [sub_zero] at hone
  have h := hv.div hone one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [ha.eventually ((tendsto_truncSecondMoment_atTop h2).eventually_gt_atTop 0),
    hone.eventually_ne one_ne_zero] with n hn hne
  simp only [Function.comp_apply] at hne
  simp only [Pi.div_apply, Function.comp_apply]
  rw [← mul_div_cancel₀ (_ - _) hn.ne', sub_div, div_self hn.ne', ← mul_assoc, mul_div_right_comm,
    mul_div_cancel_right₀ _ hne]

/-- The variance of the truncation `y 1{|y| ≤ x}` is the truncated second moment minus the square of
the truncated mean. -/
private theorem variance_truncate (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    Var[truncate x; μ] = truncSecondMoment μ x - (∫ y, truncate x y ∂μ) ^ 2 := by
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq
    (measurable_truncate x).aestronglyMeasurable).2 (integrable_sq_truncate μ x)),
    ← μ.integral_sq_truncate]
  simp only [Pi.pow_apply]

/-! ### The Gaussian domain of attraction -/

/-- **Necessity.** The truncated second moment of a law in the domain of attraction of a
nondegenerate Gaussian law is slowly varying. -/
theorem IsInDomainOfAttraction.isRegularlyVarying_truncSecondMoment {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {m : ℝ} {v : ℝ≥0} (h : IsInDomainOfAttraction μ (gaussianReal m v))
    (hv : v ≠ 0) : IsRegularlyVarying 0 (truncSecondMoment μ) := by
  have hν := isStableLawWithIndex_two_gaussianReal m hv
  obtain ⟨a, b, ha, hconv⟩ := isInDomainOfAttraction_iff.1 h
  have hiid := μ.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)
  have hconv' := (hiid.iIndepFun.tendstoInDistribution_pi_sum_sub_div_iff hiid.hasLaw).1 hconv
  have hident i := hiid.identDistrib i 0
  by_cases h2 : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂μ = ∞
  · have harv := hiid.iIndepFun.isRegularlyVarying_norming hident (.of_forall ha) hν hconv'
    have hatop : Tendsto a atTop atTop := harv.tendsto_atTop_of_natCeil (by norm_num)
    have hvar := hiid.iIndepFun.tendsto_natCast_mul_variance_truncate_div_sq hident hν.isStableLaw
      (hasLevyTriplet_gaussianReal m v) hconv'
    rw [LevyTriplet.truncVar_def, LevyTriplet.gaussian_gaussVar, LevyTriplet.gaussian_levyMeasure,
      Measure.restrict_zero, integral_zero_measure, add_zero] at hvar
    have hlim := tendsto_natCast_mul_truncSecondMoment_div_sq h2 hatop (hvar.congr fun n ↦ by
      have := (((hiid.hasLaw 0).identDistrib .id).comp (measurable_truncate |a n|)).variance_eq
      rw [Function.comp_def, Function.comp_id] at this
      rw [this, abs_of_pos (ha n), variance_truncate])
    rw [← zero_div (2⁻¹ : ℝ)]
    refine harv.of_monotone_of_natCeil_comp (by norm_num) monotone_truncSecondMoment ?_
    have hrv := (harv.rpow 2).mul (isRegularlyVarying_natCeil_rpow (-1))
    rw [inv_mul_cancel₀ two_ne_zero, add_neg_cancel] at hrv
    refine hrv.of_tendsto_div ((hlim.comp tendsto_nat_ceil_atTop).congr fun x ↦ ?_)
      (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv))
    simp only [Function.comp_apply, rpow_two, rpow_neg_one]
    field_simp
  · have h0 : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂μ ≠ 0 := fun h0 ↦
      hconv'.not_isDegenerate_map hident hν.not_isDegenerate (isDegenerate_iff.2 ⟨0, by
        rw [hiid.map_eq 0]
        exact lintegral_ofReal_sub_sq_eq_zero_iff.1 (by simpa using h0)⟩)
    exact (isRegularlyVarying_const one_pos).of_tendsto_div
      (by simpa using tendsto_truncSecondMoment_of_lintegral_ne_top h2) (ENNReal.toReal_pos h0 h2)

/-- **The domain of attraction of the Gaussian law** (Lévy, Feller, Khintchine). A law on `ℝ` that
is not a point mass lies in the domain of attraction of `N(m, v)`, `v ≠ 0`, iff its truncated
second moment is slowly varying. -/
theorem isInDomainOfAttraction_gaussianReal_iff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ¬ IsDegenerate μ) {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    IsInDomainOfAttraction μ (gaussianReal m v) ↔ IsRegularlyVarying 0 (truncSecondMoment μ) := by
  refine ⟨fun h ↦ h.isRegularlyVarying_truncSecondMoment hv, fun hL ↦ ?_⟩
  have hiid := μ.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)
  have hident i := hiid.identDistrib i 0
  have hL' := isRegularlyVarying_truncSecondMoment_map_sub hμ hL (∫ y, y ∂μ)
  obtain ⟨a, ha0, ha, hav⟩ := exists_tendsto_natCast_mul_truncSecondMoment_div_sq hL' v.coe_nonneg
  have hint : ∫ ω : ℕ → ℝ, ω 0 ∂Measure.infinitePi (fun _ ↦ μ) = ∫ y, y ∂μ :=
    (hiid.hasLaw 0).integral_eq
  have hmap : (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun ω ↦ ω 0 - ∫ y, y ∂μ) =
      μ.map (· - ∫ y, y ∂μ) :=
    ((hasLaw_map (X := (· - ∫ y, y ∂μ)) (by fun_prop)).fun_comp (hiid.hasLaw 0)).map_eq
  have hclt := hiid.iIndepFun.tendstoInDistribution_gaussianReal_of_truncSecondMoment hident
    (a := a) (v := v) (by rwa [hint, hmap]) ha (by rwa [hint, hmap])
  rw [hint] at hclt
  refine hiid.iIndepFun.isInDomainOfAttraction_of_tendstoInDistribution hiid.hasLaw
    (b := fun n ↦ n * ∫ y, y ∂μ - a n * m) (.of_forall ha0) ?_
  refine (hclt.continuous_comp (continuous_add_const m)).congr_map (fun n ↦ by fun_prop)
    aemeasurable_id (.of_forall fun n ↦ Measure.map_congr (.of_forall fun ω ↦ ?_)) ?_
  · have := (ha0 n).ne'
    simp only [Function.comp_apply]
    field_simp
    ring
  · rw [Function.comp_id, gaussianReal_map_add_const, zero_add, Measure.map_id]

end TauCeti
