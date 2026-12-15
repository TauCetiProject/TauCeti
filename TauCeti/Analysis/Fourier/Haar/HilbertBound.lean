/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.PointwiseTruncation
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.PrincipalValue
public import TauCeti.Analysis.Fourier.Multiplier.Basic
public import TauCeti.MeasureTheory.Function.Lp.Convolution.LogarithmicAverage
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# From dyadic Petermichl convolution bounds to the Hilbert transform

A uniform bound on consecutive sums of dyadic dilates of the Petermichl correlation
implies a bound for the line Hilbert multiplier on complex Banach-valued `Lᵖ`.
The constant is `8 * log 2 / π` times the dyadic bound, and hence at most twice that bound.
The dyadic estimate is the input supplied by averaging Haar shifts; no martingale or UMD
estimate is assumed to follow from this analytic argument.

The proof uses logarithmic averaging, the vanishing cutoff errors, and the principal-value
formula on the full inverse Fourier core. In particular it fixes the sign and normalization
without requiring a Fourier transform of an arbitrary `Lᵖ` function.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1, especially Theorem 5.1.13.
-/

public noncomputable section

open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal NNReal Convolution Topology FourierTransform

namespace TauCeti

section Real

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem integrable_petermichl_scale_pair {a b : ℝ} (ha : 0 < a)
    {f : ℝ → X} (hf : LocallyIntegrable f) (x : ℝ) :
    Integrable (fun z : ℝ × ℝ ↦
      (petermichlCorrelation (z.2 / z.1) / z.1 ^ 2) • f (x - z.2))
      ((volume.restrict (Ioc a b)).prod volume) := by
  let g : ℝ → ℝ := (Icc (-b) b).indicator (fun y ↦ ‖f (x - y)‖)
  have hgn : IntegrableOn (fun y ↦ ‖f (x - y)‖) (Icc (-b) b) :=
    ((hf.comp_sub_left x).integrableOn_isCompact isCompact_Icc).norm
  have hg : Integrable g := hgn.integrable_indicator measurableSet_Icc
  have hdom := (integrable_const ((3 / 4 : ℝ) / a ^ 2)
    (μ := volume.restrict (Ioc a b))).mul_prod hg
  have hm : Measurable (fun z : ℝ × ℝ ↦ petermichlCorrelation (z.2 / z.1) / z.1 ^ 2) :=
    (continuous_petermichlCorrelation.measurable.comp
      (measurable_snd.div measurable_fst)).div (measurable_fst.pow_const 2)
  apply hdom.mono' (hm.aestronglyMeasurable.smul
    (hf.comp_sub_left x).aestronglyMeasurable.comp_snd)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Ioc)] with z hz
  have hr : 0 < z.1 := ha.trans hz.1
  by_cases hy : z.2 ∈ Icc (-b) b
  · simp only [Pi.smul_apply', g, indicator_of_mem hy, norm_smul, norm_div,
      Real.norm_of_nonneg (sq_nonneg _)]
    gcongr
    · exact norm_petermichlCorrelation_le _
    · nlinarith [hz.1]
  · have hφ : petermichlCorrelation (z.2 / z.1) = 0 := by
      apply Function.notMem_support.1
      intro h
      have hs := support_petermichlCorrelation_subset h
      have hlt : |z.2 / z.1| ≤ 1 := abs_le.mpr hs
      have hle : |z.2| ≤ b := by
        rw [abs_div, abs_of_pos hr, div_le_one hr] at hlt
        exact hlt.trans hz.2
      exact hy (abs_le.mp hle)
    simp [hφ, g, indicator_of_notMem hy]

variable [CompleteSpace X]

/-- On locally integrable Banach-valued inputs, integration over a finite positive scale interval
commutes with convolution by the Petermichl correlation. No global `Lᵖ` or boundedness
assumption is needed. -/
theorem integral_inv_smul_convolution_petermichlCorrelation {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {f : ℝ → X} (hf : LocallyIntegrable f) (x : ℝ) :
    (∫ r in a..b, r⁻¹ •
      ((fun y ↦ r⁻¹ * petermichlCorrelation (r⁻¹ * y)) ⋆[lsmul ℝ ℝ] f) x) =
      ((fun y ↦ ∫ r in a..b, petermichlCorrelation (y / r) / r ^ 2) ⋆[lsmul ℝ ℝ] f) x := by
  rw [intervalIntegral.integral_of_le hab, convolution_def]
  simp_rw [convolution_def, lsmul_apply, ← integral_smul, smul_smul]
  have heq (r y : ℝ) : r⁻¹ * (r⁻¹ * petermichlCorrelation (r⁻¹ * y)) =
      petermichlCorrelation (y / r) / r ^ 2 := by
    simp only [div_eq_mul_inv, mul_comm y]
    ring
  simp_rw [heq]
  rw [integral_integral_swap (integrable_petermichl_scale_pair ha hf x)]
  simp_rw [integral_smul_const, intervalIntegral.integral_of_le hab]

omit [CompleteSpace X] in
/-- The integrated Petermichl kernel can be convolved at every point with a locally integrable
normed-space-valued input. -/
theorem convolutionExistsAt_integral_dilate_petermichlCorrelation {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {f : ℝ → X} (hf : LocallyIntegrable f) (x : ℝ) :
    ConvolutionExistsAt (fun y ↦ ∫ r in a..b, petermichlCorrelation (y / r) / r ^ 2)
      f x (lsmul ℝ ℝ) volume := by
  have hi :=
    (integrable_petermichl_scale_pair (b := b) ha (fun y ↦ (hf y).norm) x).integral_prod_right
  have hm : StronglyMeasurable (fun z : ℝ × ℝ ↦
      petermichlCorrelation (z.2 / z.1) / z.1 ^ 2) :=
    ((continuous_petermichlCorrelation.measurable.comp
      (measurable_snd.div measurable_fst)).div (measurable_fst.pow_const 2)).stronglyMeasurable
  have hn : ConvolutionExistsAt
      (fun y ↦ ‖∫ r in a..b, petermichlCorrelation (y / r) / r ^ 2‖)
      (fun y ↦ ‖f y‖) x (mul ℝ ℝ) volume := by
    simpa only [ConvolutionExistsAt, mul_apply', lsmul_apply, integral_smul_const,
      intervalIntegral.integral_of_le hab, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), smul_eq_mul, integral_mul_const, abs_mul] using hi.norm
  apply hn.of_norm (lsmul ℝ ℝ) _ hf.aestronglyMeasurable
  simpa only [intervalIntegral.integral_of_le hab] using
    (hm.integral_prod_left' (μ := volume.restrict (Ioc a b))).aestronglyMeasurable

omit [CompleteSpace X] in
private theorem petermichl_annular_correction {a b : ℝ} (ha : 0 < a)
    {f : ℝ → X} (hf : LocallyIntegrable f) (x : ℝ) :
    Integrable (fun y ↦ (if a ≤ |y| ∧ |y| < b then 1 / (8 * y) else 0) • f (x - y)) ∧
    (∫ y, (if a ≤ |y| ∧ |y| < b then 1 / (8 * y) else 0) • f (x - y)) =
      (Real.pi / 8) • ∫ y in {y | a ≤ |y| ∧ |y| ≤ b},
        (Real.pi * y)⁻¹ • f (x - y) := by
  let S := {y : ℝ | a ≤ |y| ∧ |y| ≤ b}
  have hS : MeasurableSet S := by measurability
  have hi := (integrableOn_hilbertKernel_smul ha
    (((hf.comp_sub_left x).integrableOn_isCompact (isCompact_Icc (a := -b) (b := b))).mono_set
      (fun y hy ↦ abs_le.mp hy.2))).integrable_indicator hS
  have heq : (fun y ↦ (if a ≤ |y| ∧ |y| < b then 1 / (8 * y) else 0) • f (x - y)) =ᵐ[volume]
      fun y ↦ (Real.pi / 8) • S.indicator
        (fun y ↦ (Real.pi * y)⁻¹ • f (x - y)) y := by
    filter_upwards [volume.ae_ne b, volume.ae_ne (-b)] with y hy hy'
    have hb : |y| ≠ b := fun h ↦ (eq_or_eq_neg_of_abs_eq h).elim hy hy'
    simp only [S, Set.indicator_apply, mem_ofPred_eq]
    have hc : Real.pi / 8 * (Real.pi * y)⁻¹ = 1 / (8 * y) := by
      field_simp [Real.pi_ne_zero]
    split_ifs <;> simp_all only [← smul_assoc, smul_eq_mul, zero_smul,
      smul_zero, lt_iff_le_and_ne] <;> grind
  refine ⟨(hi.smul (Real.pi / 8)).congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_smul, integral_indicator hS]

/-- The logarithmic Petermichl average and `π/8` times the annular Hilbert integral add up
to the convolution cutoff error. The two spatial cutoff endpoints have measure zero. -/
theorem integral_inv_smul_convolution_petermichlCorrelation_add_hilbert {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {f : ℝ → X} (hf : LocallyIntegrable f) (x : ℝ) :
    (∫ r in a..b, r⁻¹ •
      ((fun y ↦ r⁻¹ * petermichlCorrelation (r⁻¹ * y)) ⋆[lsmul ℝ ℝ] f) x) +
      (Real.pi / 8) • (∫ y in {y | a ≤ |y| ∧ |y| ≤ b},
        (Real.pi * y)⁻¹ • f (x - y)) =
    ((fun y ↦ (∫ r in a..b, petermichlCorrelation (y / r) / r ^ 2) +
      if a ≤ |y| ∧ |y| < b then 1 / (8 * y) else 0) ⋆[lsmul ℝ ℝ] f) x := by
  rw [integral_inv_smul_convolution_petermichlCorrelation ha hab hf]
  obtain ⟨hi, hI⟩ := petermichl_annular_correction ha hf x
  rw [← hI]
  have hc : ConvolutionExistsAt (fun y ↦ if a ≤ |y| ∧ |y| < b then 1 / (8 * y) else 0)
      f x (lsmul ℝ ℝ) volume := by
    simpa only [ConvolutionExistsAt, lsmul_apply] using hi
  exact ((convolutionExistsAt_integral_dilate_petermichlCorrelation ha hab hf x).add_distrib
    hc).symm

end Real

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞}

/-- On the full inverse Fourier core in finite-exponent `Lᵖ`, the continuous Petermichl
averages converge at every point to `-π/8` times the Hilbert multiplier, with independent
scale cutoffs. No UMD assumption is needed for this identification. -/
theorem tendsto_integral_inv_smul_convolution_petermichlCorrelation_fourierInv
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {a : ℝ → X} (ha : Integrable a)
    (hap : MemLp (𝓕⁻ a) p volume) (x : ℝ) :
    Tendsto (fun q : ℝ × ℝ ↦ ∫ r in q.1..q.2, r⁻¹ •
      ((fun y ↦ r⁻¹ * petermichlCorrelation (r⁻¹ * y)) ⋆[lsmul ℝ ℝ] 𝓕⁻ a) x)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (-(Real.pi / 8) •
        𝓕⁻ (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • a ξ) x)) := by
  have hv : Tendsto (fun r ↦ ⨍ y in Metric.ball x r, ‖𝓕⁻ a y - 𝓕⁻ a x‖)
      (𝓝[>] 0) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp
      ha.continuous_fourierInv.continuousAt (ε / 2) (half_pos hε)
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    rw [dist_zero_right, setAverage_eq, norm_smul]
    have hb := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (s := Metric.ball x r) (f := fun y ↦ ‖𝓕⁻ a y - 𝓕⁻ a x‖) (C := ε / 2) (by finiteness)
      (fun y hy ↦ by simpa only [norm_norm, dist_eq_norm]
        using (hcont ((Metric.mem_ball.mp hy).trans hr.2)).le)
    calc
      _ ≤ ‖(volume.real (Metric.ball x r))⁻¹‖ *
          ((ε / 2) * volume.real (Metric.ball x r)) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = ε / 2 := by
        have hμ : volume.real (Metric.ball x r) ≠ 0 := by
          have hr' : 0 < 2 * r := mul_pos (by norm_num) hr.1
          rw [measureReal_def, Real.volume_ball, ENNReal.toReal_ofReal hr'.le]
          exact hr'.ne'
        rw [norm_inv, Real.norm_of_nonneg (by positivity)]
        field_simp
      _ < ε := half_lt_self hε
  have hx := tendsto_convolution_integral_dilate_petermichlCorrelation_add hp hp_top hap hv
  have hH := ((tendstoUniformly_integral_hilbertKernel_fourierInv ha).tendsto_at x).const_smul
    (Real.pi / 8)
  have ht := hx.sub hH
  simp only [zero_sub, ← neg_smul] at ht
  apply ht.congr'
  filter_upwards [prod_mem_prod
    (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)) (eventually_ge_atTop (1 : ℝ))] with q hq
  have heq := integral_inv_smul_convolution_petermichlCorrelation_add_hilbert
    hq.1.1 (hq.1.2.le.trans hq.2) ha.continuous_fourierInv.locallyIntegrable x
  exact (eq_sub_iff_add_eq.mpr heq).symm

variable [Fact (1 ≤ p)]

open MeasureTheory.Integrable in
private theorem eLpNorm_hilbert_fourierInv_le_of_petermichl_dyadic_sum_le
    (hp : p ≠ ∞) {C : ℝ≥0}
    (hC : ∀ (f : Lp X p (volume : Measure ℝ)) (m n : ℤ) (r : ℝ), r ∈ Ico 1 2 →
      ‖∑ j ∈ Finset.Ico m n, Lp.addConvolutionL volume p
        ((integrable_petermichlCorrelation.inv_pow_finrank_smul_comp_inv_smul
          ((2 : ℝ) ^ j * r)).toL1 _) f‖ ≤ C * ‖f‖)
    {a : ℝ → X} (ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume) :
    eLpNorm (fun x ↦ -(Real.pi / 8) •
      𝓕⁻ (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • a ξ) x) p volume ≤
        ENNReal.ofReal (Real.log 2 * C) * eLpNorm (𝓕⁻ a) p volume := by
  let u : ℕ → ℝ × ℝ := fun n ↦ (((n : ℝ) + 1)⁻¹, (n : ℝ) + 1)
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  have hu : Tendsto u atTop (𝓝[>] 0 ×ˢ atTop) :=
    (tendsto_inv_atTop_nhdsGT_zero.comp hnat).prodMk hnat
  have hpos (n : ℕ) : 0 < (u n).1 := by dsimp [u]; positivity
  have hle (n : ℕ) : (u n).1 ≤ (u n).2 := by
    dsimp [u]
    have hn : (1 : ℝ) ≤ n + 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact (inv_le_one_of_one_le₀ hn).trans hn
  have havg (n : ℕ) :=
    memLp_and_eLpNorm_integral_inv_smul_convolution_le_of_dyadic_sum_le
      integrable_petermichlCorrelation hp (hpos n) (hle n) hap (hC (hap.toLp (𝓕⁻ a)))
  simp only [Module.finrank_self, pow_one, smul_eq_mul] at havg
  have hi : Integrable (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • a ξ) :=
    ha.smul_of_top_right (memLp_rieszSymbol (1 : ℝ) volume)
  refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop) ?_
    (fun n ↦ (havg n).1.aestronglyMeasurable)
    (hi.continuous_fourierInv.const_smul _).aestronglyMeasurable ?_
  · apply Eventually.of_forall
    intro n
    simpa only [← mul_assoc, ENNReal.ofReal_mul
      (by positivity : 0 ≤ Real.log 2 * (C : ℝ)), ofReal_norm, Lp.eNorm_toLp] using (havg n).2
  · exact .of_forall fun x ↦
      (tendsto_integral_inv_smul_convolution_petermichlCorrelation_fourierInv
        Fact.out hp ha hap x).comp hu

/-- A uniform consecutive dyadic Petermichl convolution bound gives a full-core Hilbert
multiplier bound with the exact averaging factor `8 * log 2 / π`. This holds for every
finite exponent at least one and arbitrary complex Banach fibres. -/
theorem fourierMultiplierBound_hilbert_of_petermichl_dyadic_sum_le
    (hp : p ≠ ∞) {C : ℝ≥0}
    (hC : ∀ (f : Lp X p (volume : Measure ℝ)) (m n : ℤ) (r : ℝ), r ∈ Ico 1 2 →
      ‖∑ j ∈ Finset.Ico m n, Lp.addConvolutionL volume p
        ((integrable_petermichlCorrelation.inv_pow_finrank_smul_comp_inv_smul
          ((2 : ℝ) ^ j * r)).toL1 _) f‖ ≤ C * ‖f‖) :
    FourierMultiplierBound p
      (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X)
      (Real.toNNReal (8 * Real.log 2 / Real.pi) * C) := by
  have hm : IsFourierSymbol volume
      (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) := by
    refine isFourierSymbol_iff.mpr ⟨⟨1, .of_forall fun ξ ↦ ?_⟩, fun x ↦ ?_⟩
    · rw [norm_smul]
      calc
        _ ≤ ‖rieszSymbol (1 : ℝ) ξ‖ * 1 := by gcongr; exact norm_id_le
        _ ≤ 1 := by simpa only [mul_one, norm_one] using norm_rieszSymbol_le (1 : ℝ) ξ
    · simpa only [smul_apply, id_apply] using
        (measurable_rieszSymbol (1 : ℝ)).aestronglyMeasurable.smul_const x
  apply FourierMultiplierBound.of_eLpNorm_le (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hm
  intro a ha hap
  have hb := eLpNorm_hilbert_fourierInv_le_of_petermichl_dyadic_sum_le hp hC ha hap
  rw [← Pi.smul_def, eLpNorm_const_smul, eNorm_neg,
    Real.eNorm_eq_ofReal (by positivity : 0 ≤ Real.pi / 8)] at hb
  have heq : ENNReal.ofReal (Real.pi / 8) *
      (Real.toNNReal (8 * Real.log 2 / Real.pi) * C : ℝ≥0) =
        ENNReal.ofReal (Real.log 2 * C) := by
    have hcoef : Real.pi / 8 * (8 * Real.log 2 / Real.pi * C) = Real.log 2 * C := by
      field_simp
    calc
      _ = ENNReal.ofReal (Real.pi / 8) *
          (ENNReal.ofReal (8 * Real.log 2 / Real.pi) * ENNReal.ofReal C) := by
        rw [ENNReal.coe_nnreal_eq, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity),
          ENNReal.ofReal_mul (by positivity : 0 ≤ 8 * Real.log 2 / Real.pi)]
      _ = ENNReal.ofReal (Real.pi / 8 * (8 * Real.log 2 / Real.pi * C)) := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ Real.pi / 8),
          ENNReal.ofReal_mul (by positivity : 0 ≤ 8 * Real.log 2 / Real.pi)]
      _ = _ := congrArg ENNReal.ofReal hcoef
  simpa only [smul_apply, id_apply] using
    (ENNReal.mul_le_mul_iff_right (by positivity : ENNReal.ofReal (Real.pi / 8) ≠ 0)
      ENNReal.ofReal_ne_top).1 (hb.trans_eq (by rw [← heq, mul_assoc]))

/-- The Petermichl dyadic convolution criterion gives the convenient factor two for the
Hilbert multiplier. In particular a dyadic bound by a product of one-sided martingale
constants gives twice that product. -/
theorem fourierMultiplierBound_hilbert_two_mul_of_petermichl_dyadic_sum_le
    (hp : p ≠ ∞) {C : ℝ≥0}
    (hC : ∀ (f : Lp X p (volume : Measure ℝ)) (m n : ℤ) (r : ℝ), r ∈ Ico 1 2 →
      ‖∑ j ∈ Finset.Ico m n, Lp.addConvolutionL volume p
        ((integrable_petermichlCorrelation.inv_pow_finrank_smul_comp_inv_smul
          ((2 : ℝ) ^ j * r)).toL1 _) f‖ ≤ C * ‖f‖) :
    FourierMultiplierBound p
      (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) (2 * C) := by
  apply (fourierMultiplierBound_hilbert_of_petermichl_dyadic_sum_le hp hC).mono
  gcongr
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity), NNReal.coe_ofNat,
    div_le_iff₀ Real.pi_pos]
  nlinarith [Real.log_two_lt_d9, Real.pi_gt_three]

end TauCeti
