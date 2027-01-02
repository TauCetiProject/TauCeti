/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.InformationTheory.ChiSquaredDivergence.KullbackLeibler
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Integral.Entropy.Duality
import TauCeti.MeasureTheory.Integral.Entropy.RelativeEntropy

/-!
# Entropy and the second moment

The entropy of a nonnegative square-integrable function `g` is at most
`(∫ g) * log ((∫ g ^ 2) / (∫ g) ^ 2)`. Under a probability measure `μ` this is the bound
`KL(ν ‖ μ) ≤ log (1 + χ²(ν ‖ μ))` for the measure `ν` with density `g / ∫ g`, from which it is
derived. Together with the entropy inequality it bounds `∫ W * g` by the exponential integral of `W`
and the first two moments of `g`.

## Main results

* `MeasureTheory.Measure.entropy_le_integral_mul_log_integral_sq_div`: the bound on the entropy.
* `MeasureTheory.Measure.integral_mul_le_integral_mul_log_integral_exp_mul`:
  `∫ W g ≤ (∫ g) log ((∫ exp W) (∫ g²) / (∫ g)²)`.
-/

public section

open Real TauCeti
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α]

namespace Measure

/-- The entropy bound under a probability measure: it is the bound of the Kullback–Leibler
divergence of `(g / ∫ g) μ` from `μ` by the chi-squared divergence. -/
private theorem entropy_le_integral_mul_log_of_isProbabilityMeasure (μ : Measure α)
    [IsProbabilityMeasure μ] {g : α → ℝ} (hg : 0 ≤ᵐ[μ] g) (hg2 : MemLp g 2 μ)
    (hm : 0 < ∫ x, g x ∂μ) :
    entropy μ g ≤ (∫ x, g x ∂μ) * log ((∫ x, g x ^ 2 ∂μ) / (∫ x, g x ∂μ) ^ 2) := by
  have hgi : Integrable g μ := hg2.integrable one_le_two
  rw [entropy_eq_mul_toReal_klDiv μ hg hgi hg2.integrable_mul_log]
  set m := ∫ x, g x ∂μ with hm_def
  have hg0 : 0 ≤ᵐ[μ] fun x ↦ g x / m := hg.mono fun x hx ↦ div_nonneg hx hm.le
  have : IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (g x / m)) :=
    TauCeti.MeasureTheory.isProbabilityMeasure_withDensity_ofReal hg0
      (by rw [integral_div, ← hm_def, div_self hm.ne'])
  have hχ : 1 + chiSqDiv (μ.withDensity fun x ↦ ENNReal.ofReal (g x / m)) μ =
      ENNReal.ofReal ((∫ x, g x ^ 2 ∂μ) / m ^ 2) := by
    rw [one_add_chiSqDiv_of_absolutelyContinuous (withDensity_absolutelyContinuous μ _),
      ← integral_div, ofReal_integral_eq_lintegral_ofReal (hg2.integrable_sq.div_const _)
        (.of_forall fun x ↦ by positivity)]
    refine lintegral_congr_ae ?_
    filter_upwards [rnDeriv_withDensity₀ μ (hgi.div_const m).aemeasurable.ennreal_ofReal, hg0]
      with x hx hx0
    rw [hx, ← ENNReal.ofReal_pow hx0, div_pow]
  have hfin := (ENNReal.add_ne_top.1 (hχ.trans_ne ENNReal.ofReal_ne_top)).2
  have hχ' := congrArg ENNReal.toReal hχ
  rw [ENNReal.toReal_add ENNReal.one_ne_top hfin, ENNReal.toReal_one,
    ENNReal.toReal_ofReal (by positivity)] at hχ'
  rw [← hχ']
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal
    (log_nonneg (le_add_of_nonneg_right ENNReal.toReal_nonneg))
    (klDiv_le_log_one_add_chiSqDiv _ μ hfin)) hm.le

/-- The entropy of a nonnegative square-integrable function is at most
`(∫ g) * log ((∫ g ^ 2) / (∫ g) ^ 2)`. -/
theorem entropy_le_integral_mul_log_integral_sq_div (μ : Measure α) [IsFiniteMeasure μ]
    {g : α → ℝ} (hg : 0 ≤ᵐ[μ] g) (hg2 : MemLp g 2 μ) :
    entropy μ g ≤ (∫ x, g x ∂μ) * log ((∫ x, g x ^ 2 ∂μ) / (∫ x, g x ∂μ) ^ 2) := by
  rcases (integral_nonneg_of_ae hg).eq_or_lt with hm | hm
  · have h0 : entropy μ g = entropy μ fun _ ↦ 0 := entropy_congr_ae μ
      ((integral_eq_zero_iff_of_nonneg_ae hg (hg2.integrable one_le_two)).1 hm.symm)
    rw [h0, entropy_zero, ← hm, zero_mul]
  have : NeZero μ := ⟨fun h ↦ by simp [h] at hm⟩
  have hE : 0 < ∫ x, g x ^ 2 ∂μ := hg2.integral_sq_pos_of_integral_ne_zero hm.ne'
  -- Both sides change in the same way when `μ` is normalized.
  have hc : (μ Set.univ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (NeZero.ne _)
  have hc0 : 0 < (μ Set.univ)⁻¹.toReal :=
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 (measure_ne_top μ _)) hc
  have h := entropy_le_integral_mul_log_of_isProbabilityMeasure ((μ Set.univ)⁻¹ • μ)
    (ae_smul_measure hg _) (hg2.smul_measure hc)
    (by rw [integral_smul_measure]; exact mul_pos hc0 hm)
  simp only [entropy_smul_measure, integral_smul_measure, smul_eq_mul] at h
  set c := (μ Set.univ)⁻¹.toReal
  have hlog : log (c * (∫ x, g x ^ 2 ∂μ) / (c * ∫ x, g x ∂μ) ^ 2) =
      log ((∫ x, g x ^ 2 ∂μ) / (∫ x, g x ∂μ) ^ 2) - log c := by
    rw [← log_div (by positivity) hc0.ne']
    congr 1
    field_simp
  rw [hlog] at h
  exact le_of_mul_le_mul_left (by linarith) hc0

/-- **The entropy inequality with second moments.** For a nonnegative square-integrable `g` and
every `W` with `exp W` and `W g` integrable,
`∫ W g ≤ (∫ g) * log ((∫ exp W) * (∫ g ^ 2) / (∫ g) ^ 2)`. -/
theorem integral_mul_le_integral_mul_log_integral_exp_mul (μ : Measure α) [IsFiniteMeasure μ]
    {g W : α → ℝ} (hg : 0 ≤ᵐ[μ] g) (hg2 : MemLp g 2 μ)
    (hW : Integrable (fun x ↦ exp (W x)) μ) (hWg : Integrable (fun x ↦ W x * g x) μ) :
    ∫ x, W x * g x ∂μ ≤
      (∫ x, g x ∂μ) *
        log ((∫ x, exp (W x) ∂μ) * (∫ x, g x ^ 2 ∂μ) / (∫ x, g x ∂μ) ^ 2) := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp
  have hgi : Integrable g μ := hg2.integrable one_le_two
  have h := (integral_mul_le_entropy_add_mul_log_integral_exp μ hg hgi
    hg2.integrable_mul_log hW hWg).trans
    (add_le_add_left (entropy_le_integral_mul_log_integral_sq_div μ hg hg2) _)
  rcases eq_or_ne (∫ x, g x ∂μ) 0 with hm | hm
  · simpa [hm] using h
  have hE := (hg2.integral_sq_pos_of_integral_ne_zero hm).ne'
  rw [mul_div_assoc, log_mul (integral_exp_pos hW).ne' (div_ne_zero hE (pow_ne_zero 2 hm))]
  linarith

end Measure

end MeasureTheory
