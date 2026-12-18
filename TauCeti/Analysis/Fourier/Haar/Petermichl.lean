/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Indicator
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Order.Module.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The odd Petermichl correlation kernel

Petermichl's shift uses the generator `k(x) = h(2x) - h(2x - 1)`, where `h` is the
mean-zero Haar step. Its correlation `φ(t) = ∫ h(u) k(t + u) du` is an odd, continuous,
compactly supported piecewise affine function. Its integral on the positive half-line is
`-1/8`. This fixes the sign and factor `-8/π` when continuous dilation averages of the
shift kernel represent the Hilbert kernel `1/(πt)`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1 (Petermichl's dyadic representation).
-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti

/-- The generator of the odd Petermichl shift. -/
def petermichlGenerator (x : ℝ) : ℝ := haarStep (2 * x) - haarStep (2 * x - 1)

/-- The Petermichl generator is the difference of the two child Haar steps. -/
theorem petermichlGenerator_def (x : ℝ) :
    petermichlGenerator x = haarStep (2 * x) - haarStep (2 * x - 1) := (rfl)

/-- The Petermichl generator has the values `1, -1, 1` on successive intervals of
lengths `1/4, 1/2, 1/4`. -/
theorem petermichlGenerator_eq_indicator (x : ℝ) : petermichlGenerator x =
    (Ico (0 : ℝ) (1 / 4)).indicator (fun _ ↦ 1) x -
      (Ico (1 / 4 : ℝ) (3 / 4)).indicator (fun _ ↦ 1) x +
      (Ico (3 / 4 : ℝ) 1).indicator (fun _ ↦ 1) x := by
  simp only [petermichlGenerator, haarStep_apply, indicator, mem_Ico]
  split_ifs <;> norm_num at * <;> grind

/-- The Petermichl generator is integrable. -/
theorem integrable_petermichlGenerator : Integrable petermichlGenerator := by
  rw [funext petermichlGenerator_eq_indicator]
  exact ((integrable_indicator_Ico_one 0 (1 / 4)).sub
    (integrable_indicator_Ico_one (1 / 4) (3 / 4))).add (integrable_indicator_Ico_one (3 / 4) 1)

/-- The Petermichl generator is measurable. -/
@[fun_prop]
theorem measurable_petermichlGenerator : Measurable petermichlGenerator := by
  rw [funext petermichlGenerator_def]
  fun_prop

/-- The Petermichl generator is supported in the half-open unit interval. -/
theorem support_petermichlGenerator_subset : Function.support petermichlGenerator ⊆ Ico 0 1 := by
  intro x hx
  rw [Function.mem_support, petermichlGenerator_eq_indicator] at hx
  simp only [indicator, mem_Ico] at hx ⊢
  split_ifs at hx <;> grind

/-- The Petermichl generator takes values of modulus at most one. -/
theorem norm_petermichlGenerator_le (x : ℝ) : ‖petermichlGenerator x‖ ≤ 1 := by
  rw [petermichlGenerator_eq_indicator]
  simp only [indicator, mem_Ico]
  split_ifs <;> norm_num
  -- Only the impossible overlap of the first and last pieces is left.
  grind

/-- The Petermichl generator is the combination of the two Haar steps of depth one with
coefficients `1` and `-1`. -/
theorem petermichlGenerator_eq_sum (x : ℝ) : petermichlGenerator x =
    ∑ i ∈ Finset.range (2 ^ 1), (-1 : ℝ) ^ i * haarStep (2 ^ 1 * x - i) := by
  simp [Finset.sum_range_succ, petermichlGenerator_def, sub_eq_add_neg]

/-- A representation by half-line indicators, useful for integrating over finite intervals. -/
private theorem petermichlGenerator_eq_Iio (x : ℝ) : petermichlGenerator x =
    2 * (Iio (1 / 4 : ℝ)).indicator (fun _ ↦ 1) x -
      2 * (Iio (3 / 4 : ℝ)).indicator (fun _ ↦ 1) x +
      (Iio (1 : ℝ)).indicator (fun _ ↦ 1) x -
      (Iio (0 : ℝ)).indicator (fun _ ↦ 1) x := by
  rw [petermichlGenerator_eq_indicator]
  simp only [indicator, mem_Ico, mem_Iio]
  split_ifs <;> norm_num at * <;> grind

/-- Integrating the Petermichl generator clips the endpoints at its four break points. -/
theorem integral_petermichlGenerator (a b : ℝ) :
    (∫ x in a..b, petermichlGenerator x) =
      2 * (min b (1 / 4) - min a (1 / 4)) -
      2 * (min b (3 / 4) - min a (3 / 4)) +
      (min b 1 - min a 1) - (min b 0 - min a 0) := by
  have hi (c : ℝ) : IntervalIntegrable ((Iio c).indicator (fun _ ↦ (1 : ℝ))) volume a b :=
    intervalIntegrable_indicator_const measurableSet_Iio.nullMeasurableSet 1 a b
  simp_rw [petermichlGenerator_eq_Iio]
  simp (disch := solve_by_elim (maxDepth := 12) [hi, IntervalIntegrable.sub,
    IntervalIntegrable.add, IntervalIntegrable.const_mul]) only [intervalIntegral.integral_sub,
    intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_indicator_Iio_const, smul_eq_mul, mul_one]

/-- The correlation kernel of the odd Petermichl shift. -/
def petermichlCorrelation : ℝ → ℝ := shiftCorrelation petermichlGenerator

/-- The Petermichl correlation is the Haar correlation of its shift generator. -/
theorem petermichlCorrelation_def :
    petermichlCorrelation = shiftCorrelation petermichlGenerator := (rfl)

/-- A formula for the Petermichl correlation using only minima of affine functions. -/
private theorem petermichlCorrelation_eq_min (t : ℝ) : petermichlCorrelation t =
    2 * (2 * min (t + 1 / 2) (1 / 4) - min t (1 / 4) - min (t + 1) (1 / 4)) -
    2 * (2 * min (t + 1 / 2) (3 / 4) - min t (3 / 4) - min (t + 1) (3 / 4)) +
    (2 * min (t + 1 / 2) 1 - min t 1 - min (t + 1) 1) -
    (2 * min (t + 1 / 2) 0 - min t 0 - min (t + 1) 0) := by
  rw [petermichlCorrelation, shiftCorrelation_eq_intervalIntegral t
    (integrable_petermichlGenerator.comp_add_left t).intervalIntegrable]
  simp only [intervalIntegral.integral_comp_add_left, integral_petermichlGenerator, add_zero]
  ring

/-- The Petermichl correlation is continuous, including at the break points. -/
@[fun_prop]
theorem continuous_petermichlCorrelation : Continuous petermichlCorrelation := by
  simp_rw [funext petermichlCorrelation_eq_min]
  fun_prop

/-- The first affine piece of the Petermichl correlation. -/
theorem petermichlCorrelation_of_mem_Icc_zero_quarter {t : ℝ} (ht : t ∈ Icc 0 (1 / 4)) :
    petermichlCorrelation t = -3 * t := by
  rw [petermichlCorrelation_eq_min]
  grind

/-- The second affine piece of the Petermichl correlation. -/
theorem petermichlCorrelation_of_mem_Icc_quarter_half {t : ℝ} (ht : t ∈ Icc (1 / 4) (1 / 2)) :
    petermichlCorrelation t = 3 * t - 3 / 2 := by
  rw [petermichlCorrelation_eq_min]
  grind

/-- The third affine piece of the Petermichl correlation. -/
theorem petermichlCorrelation_of_mem_Icc_half_three_quarters {t : ℝ}
    (ht : t ∈ Icc (1 / 2) (3 / 4)) : petermichlCorrelation t = t - 1 / 2 := by
  rw [petermichlCorrelation_eq_min]
  grind

/-- The fourth affine piece of the Petermichl correlation. -/
theorem petermichlCorrelation_of_mem_Icc_three_quarters_one {t : ℝ}
    (ht : t ∈ Icc (3 / 4) 1) : petermichlCorrelation t = 1 - t := by
  rw [petermichlCorrelation_eq_min]
  grind

/-- The Petermichl correlation as a linear combination of absolute values. -/
private theorem petermichlCorrelation_eq_abs (t : ℝ) : petermichlCorrelation t =
    3 * (|t - 1 / 4| - |t + 1 / 4|) + (|t + 3 / 4| - |t - 3 / 4|) +
      (|t + 1 / 2| - |t - 1 / 2|) + (|t - 1| - |t + 1|) / 2 := by
  rw [petermichlCorrelation_eq_min]
  have habs (a b : ℝ) : |a - (t + b)| = |t - (a - b)| := by
    rw [abs_sub_comm]
    congr 1
    ring
  simp only [inf_eq_half_smul_add_sub_abs_sub' ℝ, smul_eq_mul, habs,
    abs_sub_comm (1 / 4) t, abs_sub_comm (3 / 4) t, abs_sub_comm 1 t, abs_sub_comm 0 t]
  norm_num
  ring

/-- The Petermichl correlation is odd. -/
@[simp]
theorem petermichlCorrelation_neg (t : ℝ) :
    petermichlCorrelation (-t) = -petermichlCorrelation t := by
  have hm (a : ℝ) : |-t - a| = |t + a| := by rw [sub_eq_add_neg, ← neg_add, abs_neg]
  have hp (a : ℝ) : |-t + a| = |t - a| := by rw [neg_add_eq_sub, abs_sub_comm]
  simp only [petermichlCorrelation_eq_abs, hm, hp]
  ring

/-- The correlation vanishes at zero. -/
@[simp]
theorem petermichlCorrelation_zero : petermichlCorrelation 0 = 0 := by
  have h := petermichlCorrelation_neg 0
  simp only [neg_zero] at h
  linarith

/-- The correlation vanishes at and beyond the positive endpoint of its support. -/
theorem petermichlCorrelation_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    petermichlCorrelation t = 0 := by
  rw [petermichlCorrelation_eq_min]
  grind

/-- The norm of the Petermichl correlation is bounded by `3/4`. -/
theorem norm_petermichlCorrelation_le (t : ℝ) : ‖petermichlCorrelation t‖ ≤ 3 / 4 := by
  have hpos (s : ℝ) (hs : 0 ≤ s) : ‖petermichlCorrelation s‖ ≤ 3 / 4 := by
    rcases le_or_gt s (1 / 4) with h | h
    · rw [petermichlCorrelation_of_mem_Icc_zero_quarter ⟨hs, h⟩, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rcases le_or_gt s (1 / 2) with h' | h'
    · rw [petermichlCorrelation_of_mem_Icc_quarter_half ⟨h.le, h'⟩, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rcases le_or_gt s (3 / 4) with h'' | h''
    · rw [petermichlCorrelation_of_mem_Icc_half_three_quarters ⟨h'.le, h''⟩,
        Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rcases le_or_gt s 1 with h₁ | h₁
    · rw [petermichlCorrelation_of_mem_Icc_three_quarters_one ⟨h''.le, h₁⟩,
        Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    norm_num [petermichlCorrelation_eq_zero_of_one_le h₁.le]
  rcases le_or_gt 0 t with ht | ht
  · exact hpos t ht
  · simpa using hpos (-t) (by linarith)

/-- The correlation is supported in the closed interval `[-1, 1]`. -/
theorem support_petermichlCorrelation_subset :
    Function.support petermichlCorrelation ⊆ Icc (-1) 1 := by
  intro t ht
  by_contra h
  rcases not_and_or.mp h with h | h
  · have hz := petermichlCorrelation_eq_zero_of_one_le (t := -t) (by linarith)
    rw [petermichlCorrelation_neg] at hz
    exact ht (neg_eq_zero.mp hz)
  · exact ht (petermichlCorrelation_eq_zero_of_one_le (by simpa using le_of_not_ge h))

/-- The correlation has compact support. -/
theorem hasCompactSupport_petermichlCorrelation : HasCompactSupport petermichlCorrelation :=
  HasCompactSupport.intro isCompact_Icc fun _x hx ↦
    Function.notMem_support.mp (fun hs ↦ hx (support_petermichlCorrelation_subset hs))

/-- The Petermichl correlation is integrable. -/
theorem integrable_petermichlCorrelation : Integrable petermichlCorrelation :=
  continuous_petermichlCorrelation.integrable_of_hasCompactSupport
    hasCompactSupport_petermichlCorrelation

/-- Cancellation of the odd Petermichl kernel on the whole line. -/
@[simp]
theorem integral_petermichlCorrelation : ∫ t, petermichlCorrelation t = 0 := by
  have h := integral_neg_eq_self petermichlCorrelation volume
  simp only [petermichlCorrelation_neg, integral_neg] at h
  linarith

/-- The integral of the Petermichl correlation over the positive unit interval. -/
theorem integral_petermichlCorrelation_zero_one :
    (∫ t in (0 : ℝ)..1, petermichlCorrelation t) = -1 / 8 := by
  have hi (a b : ℝ) := continuous_petermichlCorrelation.intervalIntegrable (μ := volume) a b
  have hl (c a b : ℝ) : IntervalIntegrable (fun t : ℝ ↦ c * t) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  have hid (a b : ℝ) : IntervalIntegrable (fun t : ℝ ↦ t) volume a b :=
    continuous_id.intervalIntegrable a b
  have h₁ : (∫ t in (0 : ℝ)..(1 / 4), petermichlCorrelation t) = -3 / 32 := by
    rw [intervalIntegral.integral_congr (fun t ht ↦
      petermichlCorrelation_of_mem_Icc_zero_quarter (by norm_num [uIcc] at ht ⊢; exact ht)),
      intervalIntegral.integral_const_mul, integral_id]
    norm_num
  have h₂ : (∫ t in (1 / 4 : ℝ)..(1 / 2), petermichlCorrelation t) = -3 / 32 := by
    rw [intervalIntegral.integral_congr (fun t ht ↦
      petermichlCorrelation_of_mem_Icc_quarter_half (by norm_num [uIcc] at ht ⊢; exact ht)),
      intervalIntegral.integral_sub (hl 3 _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
    norm_num
  have h₃ : (∫ t in (1 / 2 : ℝ)..(3 / 4), petermichlCorrelation t) = 1 / 32 := by
    rw [intervalIntegral.integral_congr (fun t ht ↦
      petermichlCorrelation_of_mem_Icc_half_three_quarters (by norm_num [uIcc] at ht ⊢; exact ht)),
      intervalIntegral.integral_sub (hid _ _) intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const]
    norm_num
  have h₄ : (∫ t in (3 / 4 : ℝ)..1, petermichlCorrelation t) = 1 / 32 := by
    rw [intervalIntegral.integral_congr (fun t ht ↦
      petermichlCorrelation_of_mem_Icc_three_quarters_one (by norm_num [uIcc] at ht ⊢; exact ht)),
      intervalIntegral.integral_sub intervalIntegrable_const (hid _ _),
      integral_id, intervalIntegral.integral_const]
    norm_num
  have ha := intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 / 4))
    (hi (1 / 4) (1 / 2))
  have hb := intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 / 2))
    (hi (1 / 2) (3 / 4))
  have hc := intervalIntegral.integral_add_adjacent_intervals (hi 0 (3 / 4)) (hi (3 / 4) 1)
  linarith

/-- The half-line integral fixes the sign and magnitude of the Hilbert-kernel normalization. -/
theorem integral_Ioi_petermichlCorrelation :
    (∫ t in Ioi (0 : ℝ), petermichlCorrelation t) = -1 / 8 := by
  rw [← integral_petermichlCorrelation_zero_one, intervalIntegral.integral_of_le zero_le_one]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Ioc_subset_Ioi_self)
  intro t ht
  exact petermichlCorrelation_eq_zero_of_one_le (by
    simp only [mem_sdiff, mem_Ioi, mem_Ioc, not_and] at ht
    exact (not_le.mp (ht.2 ht.1)).le)

/-- The continuous dilation average of the Petermichl kernel on the positive half-line. -/
private theorem integral_Ioi_dilate_petermichlCorrelation_of_pos {x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi (0 : ℝ), petermichlCorrelation (x / t) / t ^ 2) = -1 / (8 * x) := by
  have hsub : (∫ t in Ioi (0 : ℝ), petermichlCorrelation (x / t) / t ^ 2) =
      ∫ s in Ioi (0 : ℝ), petermichlCorrelation (x * s) := by
    rw [← integral_comp_rpow_Ioi (fun s ↦ petermichlCorrelation (x * s))
      (p := -1) (by norm_num)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _ht
    -- Inversion has Jacobian t⁻²; express its real powers using natural powers.
    have hp : (-1 : ℝ) - 1 = -((2 : ℕ) : ℝ) := by norm_num
    simp only [abs_neg, abs_one, hp, Real.rpow_neg_natCast, Real.rpow_neg_one,
      one_mul, smul_eq_mul, div_eq_mul_inv]
    exact mul_comm _ _
  rw [hsub, integral_comp_mul_left_Ioi petermichlCorrelation 0 hx, mul_zero,
    integral_Ioi_petermichlCorrelation, smul_eq_mul]
  ring

/-- The continuous dilation average of the odd Petermichl correlation is `-1/(8x)`.
The formula also holds at zero, with the usual convention for division by zero. -/
theorem integral_Ioi_dilate_petermichlCorrelation (x : ℝ) :
    (∫ t in Ioi (0 : ℝ), petermichlCorrelation (x / t) / t ^ 2) = -1 / (8 * x) := by
  rcases lt_trichotomy 0 x with hx | rfl | hx
  · exact integral_Ioi_dilate_petermichlCorrelation_of_pos hx
  · simp
  · have h := integral_Ioi_dilate_petermichlCorrelation_of_pos (neg_pos.mpr hx)
    simp only [neg_div, petermichlCorrelation_neg, integral_neg] at h
    have he := neg_eq_iff_eq_neg.mp h
    rw [he]
    ring

/-- The dilation average is an absolutely convergent Bochner integral. -/
theorem integrableOn_Ioi_dilate_petermichlCorrelation (x : ℝ) :
    IntegrableOn (fun t ↦ petermichlCorrelation (x / t) / t ^ 2) (Ioi 0) := by
  by_cases hx : x = 0
  · subst x
    simp
  · apply Integrable.of_integral_ne_zero
    rw [integral_Ioi_dilate_petermichlCorrelation]
    exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hx)

/-- Multiplication by `-8/π` converts the continuous scale average into the Hilbert kernel. -/
theorem integral_Ioi_dilate_petermichlCorrelation_normalized (x : ℝ) :
    (∫ t in Ioi (0 : ℝ), (-8 / Real.pi) *
      (petermichlCorrelation (x / t) / t ^ 2)) = 1 / (Real.pi * x) := by
  rw [integral_const_mul, integral_Ioi_dilate_petermichlCorrelation]
  ring

end TauCeti
