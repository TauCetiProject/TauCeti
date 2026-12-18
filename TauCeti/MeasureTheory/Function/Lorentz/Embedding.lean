/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lorentz
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Embedding Lebesgue spaces into Lorentz spaces

On a probability space, the normalized Lorentz gauge `‖f‖_{q,1} / q` is bounded by
`lorentzEmbeddingConstant q r * ‖f‖_r` for `1 ≤ q < r < ∞`. This is the quantitative
embedding used to restrict operators bounded on `L^{q,1}` to `L^r`.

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
theorem lorentzEmbeddingConstant_one {r : ℝ} (hr : 1 < r) :
    lorentzEmbeddingConstant 1 r = 1 := by
  simp [lorentzEmbeddingConstant, ne_of_gt (sub_pos.mpr hr)]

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

variable {α ε : Type*} [MeasurableSpace α] [TopologicalSpace ε]
  {μ : Measure α} {f : α → ε}

/-- At secondary exponent one the Lorentz gauge is the weighted integral of the
decreasing rearrangement. -/
theorem eLorentzNorm_one_eq_lintegral_rearrangement [ENorm ε] {p : ℝ≥0∞}
    (hf : AEStronglyMeasurable f μ) (hp : p ≠ 0) :
    eLorentzNorm f p 1 μ =
      ∫⁻ t in Ioi 0, μ.decreasingRearrangement (‖f ·‖ₑ) t *
        ENNReal.ofReal (t ^ ((p⁻¹).toReal - 1)) := by
  rw [eLorentzNorm_eq_eLpNorm hf hp]
  simpa using eLpNorm_rpow_mul_multHaar_rpow_eq_setLIntegral one_pos (p⁻¹).toReal
    (μ.measurable_decreasingRearrangement _).aemeasurable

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
  have hint : (∫⁻ t in Ioo (0 : ℝ) 1,
      (ENNReal.ofReal (t ^ (1 / q - 1))) ^ (r / (r - 1))) =
      ENNReal.ofReal (q * (r - 1) / (r - q)) := by
    calc _ = ∫⁻ t in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (t ^ ((1 / q - 1) * (r / (r - 1)))) := by
            apply setLIntegral_congr_fun measurableSet_Ioo
            intro t ht
            dsimp only
            rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht.1 _),
              ← Real.rpow_mul ht.1.le]
      _ = _ := by
        rw [lintegral_ofReal_rpow_Ioo (by linarith :
          -1 < (1 / q - 1) * (r / (r - 1))) zero_le_one, Real.one_rpow, hexp, one_div_div]
  rw [hint, ENNReal.ofReal_rpow_of_pos (by positivity)]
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
  have hzero (t : ℝ) (ht : 1 ≤ t) : μ.decreasingRearrangement (‖f ·‖ₑ) t = 0 := by
    apply le_antisymm ?_ zero_le
    apply μ.decreasingRearrangement_le_iff.mpr
    exact (measure_mono (subset_univ _)).trans (by simpa using ENNReal.ofReal_le_ofReal ht)
  have hcut : (∫⁻ t in Ioi (0 : ℝ), μ.decreasingRearrangement (‖f ·‖ₑ) t *
      ENNReal.ofReal (t ^ (1 / q - 1))) =
      ∫⁻ t in Ioo (0 : ℝ) 1, μ.decreasingRearrangement (‖f ·‖ₑ) t *
        ENNReal.ofReal (t ^ (1 / q - 1)) := by
    rw [← lintegral_indicator (μ := volume) measurableSet_Ioo]
    rw [← setLIntegral_eq_of_support_subset (μ := volume) (s := Ioi (0 : ℝ))
      (support_indicator_subset.trans Ioo_subset_Ioi_self)]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    by_cases ht1 : t < 1
    · rw [indicator_of_mem (mem_Ioo.mpr ⟨ht, ht1⟩)]
    · simp [ht1, hzero t (not_lt.mp ht1)]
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
  rw [eLorentzNorm_one_eq_lintegral_rearrangement hf (by positivity),
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hq.le, ← one_div, hcut]
  apply (ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top).mpr
  calc _ ≤ eLpNorm f (ENNReal.ofReal r) μ * ENNReal.ofReal (q * lorentzEmbeddingConstant q r) :=
        hholder.trans (mul_le_mul' hR (weight_integral hq hqr hr).le)
    _ = _ := by rw [ENNReal.ofReal_mul hq.le]; ring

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

private theorem extremizer_rearrangement {q r : ℝ} (hq : 1 ≤ q) (hr : 1 < r)
    {s : ℝ} (hs : 0 < s) :
    (volume.restrict (Ioo (0 : ℝ) 1)).decreasingRearrangement
      (fun t ↦ ENNReal.ofReal (t ^ (-(q - 1) / (q * (r - 1))))) s =
      (Iio (1 : ℝ)).indicator
        (fun t ↦ ENNReal.ofReal (t ^ (-(q - 1) / (q * (r - 1))))) s := by
  let a := -(q - 1) / (q * (r - 1))
  let φ : ℝ → ℝ≥0∞ := (Iio 1).indicator fun t ↦ ENNReal.ofReal (t ^ a)
  have ha : a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hanti : AntitoneOn φ (Ioi 0) := by
    intro x hx y _ hxy
    by_cases hy1 : y < 1
    · have hx1 : x < 1 := hxy.trans_lt hy1
      simp only [φ, indicator_of_mem (mem_Iio.mpr hy1),
        indicator_of_mem (mem_Iio.mpr hx1)]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hx hxy ha)
    · simp [φ, hy1]
  have hcont : ∀ t > 0, ContinuousWithinAt φ (Ici t) t := by
    intro t ht
    by_cases ht1 : t < 1
    · refine (ENNReal.continuous_ofReal.continuousAt.comp
        (Real.continuousAt_rpow_const t a (.inl ht.ne'))).continuousWithinAt.congr_of_eventuallyEq
        ?_ (indicator_of_mem ht1 _)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht1)] with x hx
      exact indicator_of_mem hx _
    · refine continuousWithinAt_const.congr ?_ (indicator_of_notMem ht1 _)
      intro x hx
      exact indicator_of_notMem (not_lt.mpr ((not_lt.mp ht1).trans hx)) _
  have heq : (volume.restrict (Ioo (0 : ℝ) 1)).decreasingRearrangement
      (fun t ↦ ENNReal.ofReal (t ^ a)) s =
      (volume.restrict (Ioi (0 : ℝ))).decreasingRearrangement φ s := by
    apply eq_of_forall_lt_iff
    intro c
    rw [Measure.lt_decreasingRearrangement_iff, Measure.lt_decreasingRearrangement_iff,
      Measure.restrict_apply' measurableSet_Ioo, Measure.restrict_apply' measurableSet_Ioi]
    suffices h : {y | c < ENNReal.ofReal (y ^ a)} ∩ Ioo (0 : ℝ) 1 =
        {y | c < φ y} ∩ Ioi 0 by rw [h]
    ext x
    by_cases hx : x < 1
    · simp [φ, hx, and_comm]
    · simp [φ, hx]
  exact heq.trans (Measure.decreasingRearrangement_eq_of_antitoneOn hanti hcont hs)

private theorem extremizer_lorentz {q r : ℝ} (hq : 1 ≤ q) (hqr : q < r) :
    eLorentzNorm (fun t : ℝ ↦ t ^ (-(q - 1) / (q * (r - 1)))) (ENNReal.ofReal q) 1
      (volume.restrict (Ioo (0 : ℝ) 1)) = ENNReal.ofReal (q * (r - 1) / (r - q)) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hr : 1 < r := hq.trans_lt hqr
  let a := -(q - 1) / (q * (r - 1))
  have he : a + (1 / q - 1) = (r - q) / (q * (r - 1)) - 1 := by
    dsimp [a]
    field_simp
    ring
  have hepos : -1 < a + (1 / q - 1) := by
    rw [he]
    have : 0 < (r - q) / (q * (r - 1)) := by positivity
    linarith
  have hnorm : (fun t : ℝ ↦ ‖t ^ a‖ₑ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t ↦ ENNReal.ofReal (t ^ a) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact Real.eNorm_of_nonneg (Real.rpow_nonneg ht.1.le _)
  have hf : AEStronglyMeasurable (fun t : ℝ ↦ t ^ a)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by fun_prop
  rw [eLorentzNorm_one_eq_lintegral_rearrangement hf (by positivity),
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hq0.le]
  simp_rw [Measure.decreasingRearrangement_congr_ae _ hnorm]
  have hrearr := fun t ht ↦ extremizer_rearrangement hq hr (s := t) ht
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), (Iio (1 : ℝ)).indicator
        (fun t ↦ ENNReal.ofReal (t ^ (a + (1 / q - 1)))) t := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [hrearr t ht]
      by_cases ht1 : t < 1
      · simp only [indicator_of_mem (mem_Iio.mpr ht1)]
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le a), ← Real.rpow_add ht, one_div]
      · simp [ht1]
    _ = _ := by
      rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        Iio_inter_Ioi, lintegral_ofReal_rpow_Ioo hepos zero_le_one, Real.one_rpow, he]
      simp only [sub_add_cancel, one_div_div]

/-- The sharp finite-exponent constant is attained by a nonzero `L^r` function on the
Lebesgue unit interval. An extremizer is `t ↦ t ^ (-(q - 1) / (q * (r - 1)))`. -/
theorem exists_eq_lorentzEmbeddingConstant_mul_eLpNorm {q r : ℝ} (hq : 1 ≤ q) (hqr : q < r) :
    ∃ f : ℝ → ℝ, MemLp f (ENNReal.ofReal r) (volume.restrict (Ioo (0 : ℝ) 1)) ∧
      eLpNorm f (ENNReal.ofReal r) (volume.restrict (Ioo (0 : ℝ) 1)) ≠ 0 ∧
      eLorentzNorm f (ENNReal.ofReal q) 1 (volume.restrict (Ioo (0 : ℝ) 1)) /
          ENNReal.ofReal q = ENNReal.ofReal (lorentzEmbeddingConstant q r) *
            eLpNorm f (ENNReal.ofReal r) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hr : 1 < r := hq.trans_lt hqr
  have hr0 : 0 < r := zero_lt_one.trans hr
  let a := -(q - 1) / (q * (r - 1))
  let B := q * (r - 1) / (r - q)
  have hB : 0 < B := by dsimp [B]; positivity
  have he : a * r + 1 = (r - q) / (q * (r - 1)) := by dsimp [a]; field_simp; ring
  have hepos : -1 < a * r := by
    have : 0 < a * r + 1 := by rw [he]; positivity
    linarith
  have hf : AEStronglyMeasurable (fun t : ℝ ↦ t ^ a)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by fun_prop
  have hLp : eLpNorm (fun t : ℝ ↦ t ^ a) (ENNReal.ofReal r)
      (volume.restrict (Ioo (0 : ℝ) 1)) = ENNReal.ofReal (B ^ (1 / r)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top hf,
      ENNReal.toReal_ofReal hr0.le]
    have hint : (∫⁻ t in Ioo (0 : ℝ) 1, ‖t ^ a‖ₑ ^ r) = ENNReal.ofReal B := by
      calc _ = ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (a * r)) := by
              apply setLIntegral_congr_fun measurableSet_Ioo
              intro t ht
              dsimp only
              rw [Real.eNorm_of_nonneg (Real.rpow_nonneg ht.1.le _),
                ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht.1 _), ← Real.rpow_mul ht.1.le]
        _ = _ := by
          rw [lintegral_ofReal_rpow_Ioo hepos zero_le_one, Real.one_rpow, he]
          rw [one_div_div]
    rw [hint, ENNReal.ofReal_rpow_of_pos hB]
  refine ⟨fun t ↦ t ^ a, (memLp_iff_eLpNorm_of_ne_zero (by positivity)).mpr ?_, ?_, ?_⟩
  · rw [hLp]; exact ENNReal.ofReal_lt_top
  · rw [hLp]; exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hB _)).ne'
  · rw [extremizer_lorentz hq hqr, hLp, ← ENNReal.ofReal_mul
      (lorentzEmbeddingConstant_pos hq0 hqr hr).le, lorentzEmbeddingConstant_def]
    rw [div_mul_eq_mul_div, ← Real.rpow_add hB]
    simp [B, ENNReal.ofReal_div_of_pos hq0]

end TauCeti
