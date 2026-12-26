/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lorentz.Space
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Function.Lorentz.Distribution
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Embedding Lebesgue spaces into Lorentz spaces

On a probability space, the normalized Lorentz gauge `‖f‖_{q,1} / q` is bounded by
`lorentzEmbeddingConstant q r * ‖f‖_r` for `1 ≤ q < r < ∞`. This is the quantitative
embedding used to restrict operators bounded on `L^{q,1}` to `L^r`: the inclusion
`MeasureTheory.Lp.toLorentz` of `L^r(μ; E)` into the Lorentz space `L^{q,1}(μ; E)` has norm at
most `q * lorentzEmbeddingConstant q r`. The same bound holds for the tail integral
`∫₀^∞ μ {‖f‖ > t} ^ (1 / q) dt`, the distribution form of the normalized gauge.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Appendix F, §F.3 and Chapter 7, §7.2.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- The sharp probability-space embedding constant from `L^r` to the normalized
Lorentz gauge `‖·‖_{q,1} / q`, for `1 ≤ q < r < ∞`. -/
noncomputable def lorentzEmbeddingConstant (q r : ℝ) : ℝ :=
  (q * (r - 1) / (r - q)) ^ (1 - 1 / r) / q

/-- The formula for the normalized Lorentz embedding constant. -/
theorem lorentzEmbeddingConstant_def (q r : ℝ) :
    lorentzEmbeddingConstant q r = (q * (r - 1) / (r - q)) ^ (1 - 1 / r) / q := (rfl)

/-- At `q = 1`, the normalized Lorentz gauge is the `L¹` norm and the embedding
constant is one. -/
@[simp]
theorem lorentzEmbeddingConstant_one (r : ℝ) : lorentzEmbeddingConstant 1 r = 1 := by
  rcases eq_or_ne r 1 with rfl | hr
  · simp [lorentzEmbeddingConstant]
  · simp [lorentzEmbeddingConstant, sub_ne_zero.mpr hr]

/-- The embedding constant is positive in its admissible range. -/
theorem lorentzEmbeddingConstant_pos {q r : ℝ} (hq : 0 < q) (hqr : q < r) (hr : 1 < r) :
    0 < lorentzEmbeddingConstant q r := by
  unfold lorentzEmbeddingConstant
  positivity

/-- A simpler upper bound for the sharp embedding constant. In particular,
`lorentzEmbeddingConstant q (2 * q) ≤ 2` for `q ≥ 1`. -/
theorem lorentzEmbeddingConstant_le {q r : ℝ} (hq : 1 ≤ q) (hqr : q < r) :
    lorentzEmbeddingConstant q r ≤ (r - 1) / (r - q) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hr0 : 0 < r := hq0.trans hqr
  have hB : 1 ≤ q * (r - 1) / (r - q) := by
    rw [le_div_iff₀ (sub_pos.mpr hqr)]
    nlinarith
  rw [lorentzEmbeddingConstant_def]
  calc _ ≤ (q * (r - 1) / (r - q)) / q :=
        div_le_div_of_nonneg_right
          (Real.rpow_le_self_of_one_le hB (by linarith [one_div_pos.mpr hr0])) hq0.le
    _ = _ := by field_simp

/-- The factor in the Lorentz domination bound for a cotype-`q` target is at most three
once the Lebesgue exponent is at least `2q`. -/
theorem rpow_mul_lorentzEmbeddingConstant_le_three {q r : ℝ} (hq : 1 ≤ q) (hr : 2 * q ≤ r) :
    q ^ (1 / q) * lorentzEmbeddingConstant q r ≤ 3 := by
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hqr : q < r := by linarith
  have hL : lorentzEmbeddingConstant q r ≤ 2 :=
    (lorentzEmbeddingConstant_le hq hqr).trans ((div_le_iff₀ (by linarith)).2 (by linarith))
  -- The tangent to log at 5/2 gives log q ≤ (2/5) q, and 2/5 < log (3/2).
  have hpow : q ^ (1 / q) ≤ 3 / 2 := by
    rw [Real.rpow_def_of_pos hq₀, mul_one_div, ← Real.le_log_iff_exp_le (by norm_num),
      Real.log_div (by norm_num) (by norm_num)]
    refine le_trans ?_ (show 2 / 5 ≤ Real.log 3 - Real.log 2 by
      linarith [Real.log_three_gt_d9, Real.log_two_lt_d9])
    have ht := Real.log_le_sub_one_of_pos (show 0 < q / (5 / 2) by positivity)
    rw [Real.log_div hq₀.ne' (by norm_num)] at ht
    have hc : Real.log (5 / 2) ≤ 1 :=
      (Real.log_le_iff_le_exp (by norm_num)).2 (by linarith [Real.exp_one_gt_d9])
    rw [div_le_iff₀ hq₀]
    linarith
  exact (mul_le_mul hpow hL (lorentzEmbeddingConstant_pos hq₀ hqr (hq.trans_lt hqr)).le
    (by norm_num)).trans (by norm_num)

variable {α ε : Type*} [MeasurableSpace α] [TopologicalSpace ε]
  {μ : Measure α} {f : α → ε}

private theorem weight_integral {q r : ℝ} (hq : 0 < q) (hqr : q < r) (hr : 1 < r) :
    (∫⁻ t in Ioo (0 : ℝ) 1, (ENNReal.ofReal (t ^ (1 / q - 1))) ^ (r / (r - 1))) ^
      (1 / (r / (r - 1))) = ENNReal.ofReal (q * lorentzEmbeddingConstant q r) := by
  have hq0 : q ≠ 0 := hq.ne'
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr).ne'
  have hrm : r - 1 ≠ 0 := (sub_pos.mpr hr).ne'
  have hexp : (1 / q - 1) * (r / (r - 1)) + 1 = (r - q) / (q * (r - 1)) := by
    field_simp
    ring
  have hden : 0 < (1 / q - 1) * (r / (r - 1)) + 1 := by rw [hexp]; positivity
  rw [lintegral_ofReal_rpow_rpow_Ioo (by linarith) zero_le_one, Real.one_rpow, hexp,
    one_div_div, ENNReal.ofReal_rpow_of_pos (by positivity)]
  congr 1
  rw [lorentzEmbeddingConstant, mul_div_cancel₀ _ hq0]
  congr 1
  field_simp

/-- On a probability space, `L^r` embeds into the normalized Lorentz class `L^{q,1}`
with the constant that is sharp for `q ≥ 1`. The estimate also allows positive `q < 1` when `r > 1`.
No measurability or finiteness hypothesis is required: the norms may be infinite. -/
theorem eLorentzNorm_div_le_lorentzEmbeddingConstant_mul_eLpNorm
    [ContinuousENorm ε] [IsProbabilityMeasure μ] {q r : ℝ}
    (hq : 0 < q) (hqr : q < r) (hr : 1 < r) :
    eLorentzNorm f (ENNReal.ofReal q) 1 μ / ENNReal.ofReal q ≤
      ENNReal.ofReal (lorentzEmbeddingConstant q r) * eLpNorm f (ENNReal.ofReal r) μ := by
  by_cases hf : AEStronglyMeasurable f μ; swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hf,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (lorentzEmbeddingConstant_pos hq hqr hr)).ne']
    exact le_top
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hcut : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (1 / q - 1)) *
      μ.decreasingRearrangement (‖f ·‖ₑ) t) =
      ∫⁻ t in Ioo (0 : ℝ) 1, μ.decreasingRearrangement (‖f ·‖ₑ) t *
        ENNReal.ofReal (t ^ (1 / q - 1)) := by
    rw [← lintegral_indicator (μ := volume) measurableSet_Ioo]
    rw [← setLIntegral_eq_of_support_subset (μ := volume) (s := Ioi (0 : ℝ))
      (support_indicator_subset.trans Ioo_subset_Ioi_self)]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    by_cases ht1 : t < 1
    · rw [indicator_of_mem (mem_Ioo.mpr ⟨ht, ht1⟩), mul_comm]
    · simp [ht1, μ.decreasingRearrangement_eq_zero_of_measure_univ_le _
        (by simpa using not_lt.mp ht1 : μ univ ≤ ENNReal.ofReal t)]
  have hR : (∫⁻ t in Ioo (0 : ℝ) 1, μ.decreasingRearrangement (‖f ·‖ₑ) t ^ r) ^ (1 / r) ≤
      eLpNorm f (ENNReal.ofReal r) μ := by
    calc _ ≤ (∫⁻ t in Ioi (0 : ℝ), μ.decreasingRearrangement (‖f ·‖ₑ) t ^ r) ^ (1 / r) :=
          ENNReal.rpow_le_rpow (lintegral_mono_set Ioo_subset_Ioi_self) (by positivity)
      _ = _ := by
        rw [μ.lintegral_rpow_decreasingRearrangement hf.eNorm hr0,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top hf,
          ENNReal.toReal_ofReal hr0.le]
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo (0 : ℝ) 1))
    (Real.HolderConjugate.conjExponent hr)
    (μ.measurable_decreasingRearrangement (‖f ·‖ₑ)).aemeasurable
    ((measurable_id.pow_const (1 / q - 1)).ennreal_ofReal.aemeasurable)
  rw [eLorentzNorm_one_eq_lintegral_decreasingRearrangement hf (by positivity),
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hq.le, ← one_div, hcut]
  apply (ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top).mpr
  calc _ ≤ eLpNorm f (ENNReal.ofReal r) μ * ENNReal.ofReal (q * lorentzEmbeddingConstant q r) :=
        hholder.trans (mul_le_mul' hR (weight_integral hq hqr hr).le)
    _ = _ := by rw [ENNReal.ofReal_mul hq.le]; ring

/-- On a probability space, the tail integral `∫₀^∞ μ {‖f‖ > t} ^ (1 / q) dt`, which is the
normalized Lorentz gauge `‖f‖_{q,1} / q` of an a.e. strongly measurable function, is at most
`lorentzEmbeddingConstant q r * ‖f‖_r`. No measurability or finiteness hypothesis is required. -/
theorem setLIntegral_measure_rpow_le_lorentzEmbeddingConstant_mul_eLpNorm
    [ContinuousENorm ε] [IsProbabilityMeasure μ] {q r : ℝ}
    (hq : 0 < q) (hqr : q < r) (hr : 1 < r) :
    ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < ‖f x‖ₑ} ^ (1 / q) ≤
      ENNReal.ofReal (lorentzEmbeddingConstant q r) * eLpNorm f (ENNReal.ofReal r) μ := by
  by_cases hf : AEStronglyMeasurable f μ; swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hf,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (lorentzEmbeddingConstant_pos hq hqr hr)).ne']
    exact le_top
  rw [(ENNReal.eq_div_iff (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top).2
    (eLorentzNorm_one_eq_lintegral_distribution hf hq).symm]
  exact eLorentzNorm_div_le_lorentzEmbeddingConstant_mul_eLpNorm hq hqr hr

/-- On a probability space, an `L^r` function belongs to `L^{q,1}` for `0 < q < r` and `r > 1`. -/
theorem _root_.MeasureTheory.MemLp.memLorentz_one [ContinuousENorm ε] [IsProbabilityMeasure μ]
    {q r : ℝ} (hf : MemLp f (ENNReal.ofReal r) μ) (hq : 0 < q) (hqr : q < r) (hr : 1 < r) :
    MemLorentz f (ENNReal.ofReal q) 1 μ := by
  apply memLorentz_iff.mpr
  have h := (ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top).mp
    (eLorentzNorm_div_le_lorentzEmbeddingConstant_mul_eLpNorm (f := f) (μ := μ) hq hqr hr)
  exact h.trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top) ENNReal.ofReal_lt_top)

/-- The probability-space `L^∞` embedding into the normalized Lorentz gauge has constant one. -/
theorem eLorentzNorm_div_le_eLpNorm_top [ContinuousENorm ε] [IsProbabilityMeasure μ]
    {q : ℝ} (hq : 0 < q) :
    eLorentzNorm f (ENNReal.ofReal q) 1 μ / ENNReal.ofReal q ≤ eLpNorm f ∞ μ := by
  by_cases hf : AEStronglyMeasurable f μ; swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hf]; exact le_top
  have hconst := eLorentzNorm_indicator_const (μ := μ) (p := ENNReal.ofReal q) (q := 1)
    (A := univ) MeasurableSet.univ.nullMeasurableSet (eLpNorm f ∞ μ)
    (by positivity) ENNReal.ofReal_ne_top one_ne_zero
  simp only [indicator_univ, eNorm_eq_self, ENNReal.toReal_one, div_one, inv_one,
    Real.rpow_one, ENNReal.toReal_ofReal hq.le, measure_univ, ENNReal.one_rpow, mul_one] at hconst
  apply (ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top).mpr
  refine (eLorentzNorm_mono_eNorm_ae (g := fun _ ↦ eLpNorm f ∞ μ) hf ?_).trans_eq hconst
  simpa only [eLpNorm_exponent_top hf, eNorm_eq_self] using eNorm_ae_le_eLpNormEssSup f μ

private theorem extremizer_lorentz {q r : ℝ} (hq : 1 ≤ q) (hqr : q < r) :
    eLorentzNorm (fun t : ℝ ↦ t ^ (-(q - 1) / (q * (r - 1)))) (ENNReal.ofReal q) 1
      (volume.restrict (Ioo (0 : ℝ) 1)) = ENNReal.ofReal (q * (r - 1) / (r - q)) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hr : 1 < r := hq.trans_lt hqr
  set a := -(q - 1) / (q * (r - 1))
  have ha : a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have he : a + (1 / q - 1) = (r - q) / (q * (r - 1)) - 1 := by
    dsimp [a]
    field_simp
    ring
  have hepos : -1 < a + (1 / q - 1) := by
    rw [he]
    have : 0 < (r - q) / (q * (r - 1)) := by positivity
    linarith
  have hf : AEStronglyMeasurable (fun t : ℝ ↦ t ^ a)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by fun_prop
  rw [eLorentzNorm_one_eq_lintegral_decreasingRearrangement hf (by positivity),
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hq0.le]
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), (Iio (1 : ℝ)).indicator
        (fun t ↦ ENNReal.ofReal (t ^ (a + (1 / q - 1)))) t := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [Measure.decreasingRearrangement_eNorm_rpow_Ioo ha ht]
      by_cases ht1 : t < 1
      · simp only [indicator_of_mem (mem_Iio.mpr ht1)]
        rw [mul_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le a), ← Real.rpow_add ht,
          one_div]
      · simp [ht1]
    _ = _ := by
      rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        Iio_inter_Ioi, lintegral_ofReal_rpow_Ioo hepos zero_le_one, Real.one_rpow, he]
      simp only [sub_add_cancel, one_div_div]

/-- The sharp finite-exponent constant is attained on the Lebesgue unit interval by the
power `t ↦ t ^ (-(q - 1) / (q * (r - 1)))`: its `L^r` norm `N` is positive and finite, and its
normalized Lorentz gauge `‖·‖_{q,1} / q` equals `lorentzEmbeddingConstant q r * N`. -/
theorem eLorentzNorm_rpow_div_eq_lorentzEmbeddingConstant_mul_eLpNorm {q r : ℝ} (hq : 1 ≤ q)
    (hqr : q < r) :
    0 < eLpNorm (fun t : ℝ ↦ t ^ (-(q - 1) / (q * (r - 1)))) (ENNReal.ofReal r)
        (volume.restrict (Ioo (0 : ℝ) 1)) ∧
      eLpNorm (fun t : ℝ ↦ t ^ (-(q - 1) / (q * (r - 1)))) (ENNReal.ofReal r)
        (volume.restrict (Ioo (0 : ℝ) 1)) < ∞ ∧
      eLorentzNorm (fun t : ℝ ↦ t ^ (-(q - 1) / (q * (r - 1)))) (ENNReal.ofReal q) 1
          (volume.restrict (Ioo (0 : ℝ) 1)) / ENNReal.ofReal q =
        ENNReal.ofReal (lorentzEmbeddingConstant q r) *
          eLpNorm (fun t : ℝ ↦ t ^ (-(q - 1) / (q * (r - 1)))) (ENNReal.ofReal r)
            (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hr : 1 < r := hq.trans_lt hqr
  have hr0 : 0 < r := zero_lt_one.trans hr
  set B := q * (r - 1) / (r - q) with hB_def
  have hB : 0 < B := by dsimp [B]; positivity
  have hLp : eLpNorm (fun t : ℝ ↦ t ^ (-(q - 1) / (q * (r - 1)))) (ENNReal.ofReal r)
      (volume.restrict (Ioo (0 : ℝ) 1)) = ENNReal.ofReal (B ^ (1 / r)) := by
    set a := -(q - 1) / (q * (r - 1))
    have he : a * r + 1 = (r - q) / (q * (r - 1)) := by dsimp [a]; field_simp; ring
    have hepos : -1 < a * r := by
      have : 0 < a * r + 1 := by rw [he]; positivity
      linarith
    have hf : AEStronglyMeasurable (fun t : ℝ ↦ t ^ a)
        (volume.restrict (Ioo (0 : ℝ) 1)) := by fun_prop
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top hf,
      ENNReal.toReal_ofReal hr0.le]
    have hint : (∫⁻ t in Ioo (0 : ℝ) 1, ‖t ^ a‖ₑ ^ r) = ENNReal.ofReal B := by
      calc _ = ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ a) ^ r := by
            apply setLIntegral_congr_fun measurableSet_Ioo
            intro t ht
            dsimp only
            rw [Real.eNorm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
        _ = _ := by
          rw [lintegral_ofReal_rpow_rpow_Ioo hepos zero_le_one, Real.one_rpow, he, one_div_div,
            hB_def]
    rw [hint, ENNReal.ofReal_rpow_of_pos hB]
  refine ⟨?_, ?_, ?_⟩
  · rw [hLp]; exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hB _)
  · rw [hLp]; exact ENNReal.ofReal_lt_top
  · rw [extremizer_lorentz hq hqr, hLp, ← ENNReal.ofReal_mul
      (lorentzEmbeddingConstant_pos hq0 hqr hr).le, ← ENNReal.ofReal_div_of_pos hq0]
    congr 1
    rw [lorentzEmbeddingConstant_def, ← hB_def]
    simp [div_mul_eq_mul_div, ← Real.rpow_add hB]

end TauCeti

namespace MeasureTheory.Lp

open TauCeti

variable {α E : Type*} {m : MeasurableSpace α} [NormedAddCommGroup E] {μ : Measure α}
  [IsProbabilityMeasure μ] {p r : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The real exponents of an admissible pair `1 ≤ p < r < ∞`. -/
private theorem toReal_pos_lt_one_lt (hpr : p < r) (hr : r ≠ ∞) :
    0 < p.toReal ∧ p.toReal < r.toReal ∧ 1 < r.toReal := by
  have hp1 : 1 ≤ p := Fact.out
  have hqr : p.toReal < r.toReal := ENNReal.toReal_strict_mono hr hpr
  have hq1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpr.ne_top hp1
  exact ⟨zero_lt_one.trans_le hq1, hqr, hq1.trans_lt hqr⟩

/-- `eLorentzNorm_div_le_lorentzEmbeddingConstant_mul_eLpNorm` with extended real exponents. -/
private theorem eLorentzNorm_le_mul_eLpNorm {f : α → E} (hpr : p < r) (hr : r ≠ ∞) :
    eLorentzNorm f p 1 μ ≤
      ENNReal.ofReal (p.toReal * lorentzEmbeddingConstant p.toReal r.toReal) * eLpNorm f r μ := by
  obtain ⟨hq, hqr, hr1⟩ := toReal_pos_lt_one_lt hpr hr
  have hp : p ≠ ∞ := hpr.ne_top
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have h := eLorentzNorm_div_le_lorentzEmbeddingConstant_mul_eLpNorm (f := f) (μ := μ) hq hqr hr1
  rw [ENNReal.ofReal_toReal hp, ENNReal.ofReal_toReal hr, ENNReal.div_le_iff hp0 hp] at h
  rw [ENNReal.ofReal_mul hq.le, ENNReal.ofReal_toReal hp]
  exact h.trans_eq (by ring)

theorem memLorentz_one (f : Lp E r μ) (hpr : p < r) (hr : r ≠ ∞) : MemLorentz f p 1 μ :=
  memLorentz_iff.2 <| (eLorentzNorm_le_mul_eLpNorm hpr hr).trans_lt <|
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top f)

private theorem norm_toLorentz_le_aux (hpr : p < r) (hr : r ≠ ∞) (f : Lp E r μ) :
    ‖(Lp.memLorentz_one f hpr hr).toLorentz f‖ ≤
      p.toReal * lorentzEmbeddingConstant p.toReal r.toReal * ‖f‖ := by
  obtain ⟨hq, hqr, hr1⟩ := toReal_pos_lt_one_lt hpr hr
  have hL : 0 ≤ p.toReal * lorentzEmbeddingConstant p.toReal r.toReal :=
    mul_nonneg hq.le (lorentzEmbeddingConstant_pos hq hqr hr1).le
  rw [Lorentz.norm_toLorentz, Lp.norm_def, ← ENNReal.toReal_ofReal hL, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f))
    (eLorentzNorm_le_mul_eLpNorm hpr hr)

variable [Fact (1 ≤ r)] (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 E]

/-- On a probability space, the inclusion of `L^r(μ; E)` into the Lorentz space
`L^{p, 1}(μ; E)` for `1 ≤ p < r < ∞`, a bounded linear map of norm at most
`p * lorentzEmbeddingConstant p r`. -/
noncomputable def toLorentz (hpr : p < r) (hr : r ≠ ∞) : Lp E r μ →L[𝕜] Lorentz E p 1 μ :=
  LinearMap.mkContinuous
    { toFun f := (Lp.memLorentz_one f hpr hr).toLorentz f
      map_add' f g := by
        rw [← MemLorentz.toLorentz_add]
        exact (MemLorentz.toLorentz_eq_toLorentz_iff _ _).2 (Lp.coeFn_add f g)
      map_smul' c f := by
        rw [← MemLorentz.toLorentz_const_smul]
        exact (MemLorentz.toLorentz_eq_toLorentz_iff _ _).2 (Lp.coeFn_smul c f) }
    (p.toReal * lorentzEmbeddingConstant p.toReal r.toReal) (norm_toLorentz_le_aux hpr hr)

variable {𝕜}

theorem coeFn_toLorentz (hpr : p < r) (hr : r ≠ ∞) (f : Lp E r μ) :
    toLorentz 𝕜 hpr hr f =ᵐ[μ] f :=
  (Lp.memLorentz_one f hpr hr).coeFn_toLorentz

/-- The inclusion `L^r ⊆ L^{p, 1}` has norm at most `p * lorentzEmbeddingConstant p r`. -/
theorem norm_toLorentz_le (hpr : p < r) (hr : r ≠ ∞) (f : Lp E r μ) :
    ‖toLorentz 𝕜 hpr hr f‖ ≤ p.toReal * lorentzEmbeddingConstant p.toReal r.toReal * ‖f‖ :=
  norm_toLorentz_le_aux hpr hr f

end MeasureTheory.Lp
