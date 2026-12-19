/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Arcsine.Basic
public import Mathlib.Probability.HasLaw
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Beta.Symmetric

/-!
# The elementary arcsine density

The arcsine law has density `1 / (π * √(x * (1 - x)))` on the open unit interval,
and zero elsewhere. Identifying it with the beta density supplies the density,
`HasPDF`, and Radon–Nikodym interfaces without another normalization argument.
The assigned endpoint values are zero; the density is unbounded near both endpoints.
Transported to `[-1, 1]` by `t ↦ 2 * t - 1`, the law has density `π⁻¹ * √(1 - x²)⁻¹` on
`(-1, 1)` (`TauCeti.Probability.arcsineMeasure_map_two_mul_sub_one_eq_withDensity`), and
transported to `[-2, 2]` by `t ↦ 4 * t - 2` it has density `π⁻¹ * √(4 - x²)⁻¹` on `(-2, 2)`
(`TauCeti.Probability.arcsineMeasure_map_four_mul_sub_two_eq_withDensity`).

## References

* N. L. Johnson, S. Kotz, N. Balakrishnan, *Continuous Univariate Distributions*, vol. 2,
  2nd ed., Wiley, 1995, Chapter 25.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace TauCeti.Probability

/-- The real arcsine density, with value zero outside the open unit interval. -/
def arcsinePDFReal (x : ℝ) : ℝ :=
  if x ∈ Ioo 0 1 then 1 / (π * √(x * (1 - x))) else 0

/-- The extended nonnegative arcsine density. -/
def arcsinePDF (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (arcsinePDFReal x)

/-- The elementary formula for the real arcsine density, including its endpoint convention. -/
theorem arcsinePDFReal_def (x : ℝ) :
    arcsinePDFReal x = if x ∈ Ioo 0 1 then 1 / (π * √(x * (1 - x))) else 0 := (rfl)

/-- On the open unit interval the arcsine density is the reciprocal square-root formula. -/
@[simp]
theorem arcsinePDFReal_of_mem {x : ℝ} (hx : x ∈ Ioo 0 1) :
    arcsinePDFReal x = 1 / (π * √(x * (1 - x))) := by
  simp [arcsinePDFReal_def, hx]

/-- The chosen arcsine density vanishes outside the open unit interval. -/
@[simp]
theorem arcsinePDFReal_of_notMem {x : ℝ} (hx : x ∉ Ioo 0 1) : arcsinePDFReal x = 0 := by
  simp [arcsinePDFReal_def, hx]

/-- The extended arcsine density is the nonnegative embedding of the real density. -/
theorem arcsinePDF_eq_ofReal (x : ℝ) : arcsinePDF x = ENNReal.ofReal (arcsinePDFReal x) := (rfl)

/-- The elementary arcsine density agrees pointwise with the symmetric half-shape beta density. -/
theorem arcsinePDFReal_eq_betaPDFReal (x : ℝ) :
    arcsinePDFReal x = betaPDFReal (1 / 2) (1 / 2) x := by
  have hhalf : (1 : ℝ) / 2 - 1 = -(1 / 2) := by norm_num
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · rw [arcsinePDFReal_of_mem hx, betaPDFReal, ite_eq_left ⟨hx.1, hx.2⟩, beta_one_half_one_half,
      hhalf, rpow_neg hx.1.le, rpow_neg (sub_nonneg.mpr hx.2.le),
      ← sqrt_eq_rpow, ← sqrt_eq_rpow, sqrt_mul hx.1.le]
    ring
  · simp only [mem_Ioo] at hx
    simp [betaPDFReal, hx]

/-- The arcsine density is nonnegative everywhere. -/
theorem arcsinePDFReal_nonneg (x : ℝ) : 0 ≤ arcsinePDFReal x := by
  rw [arcsinePDFReal_def]
  split_ifs <;> positivity

/-- The density is strictly positive exactly on the open unit interval. -/
@[simp]
theorem arcsinePDFReal_pos_iff (x : ℝ) : 0 < arcsinePDFReal x ↔ x ∈ Ioo 0 1 := by
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · simp only [arcsinePDFReal_of_mem hx, hx, iff_true]
    exact one_div_pos.mpr (mul_pos pi_pos (sqrt_pos.mpr (mul_pos hx.1 (sub_pos.mpr hx.2))))
  · simp [hx]

/-- Converting the extended arcsine density to a real recovers the named real density. -/
@[simp]
theorem toReal_arcsinePDF (x : ℝ) : (arcsinePDF x).toReal = arcsinePDFReal x := by
  rw [arcsinePDF_eq_ofReal, ENNReal.toReal_ofReal (arcsinePDFReal_nonneg x)]

/-- The real arcsine density is measurable. -/
@[fun_prop]
theorem measurable_arcsinePDFReal : Measurable arcsinePDFReal := by
  rw [funext arcsinePDFReal_eq_betaPDFReal]
  exact measurable_betaPDFReal _ _

/-- The extended arcsine density is measurable. -/
@[fun_prop]
theorem measurable_arcsinePDF : Measurable arcsinePDF :=
  measurable_arcsinePDFReal.ennreal_ofReal

/-- The arcsine law is Lebesgue measure weighted by its elementary density. -/
theorem arcsineMeasure_eq_withDensity : arcsineMeasure = volume.withDensity arcsinePDF := by
  rw [arcsineMeasure_eq_betaMeasure, betaMeasure]
  congr 1
  funext x
  rw [arcsinePDF_eq_ofReal, arcsinePDFReal_eq_betaPDFReal, betaPDF]

/-- Transported to `[-1, 1]` by `t ↦ 2 * t - 1`, the arcsine law has density
`π⁻¹ * √(1 - x²)⁻¹` on `(-1, 1)`: it is the centred beta law of shape `1 / 2`. -/
theorem arcsineMeasure_map_two_mul_sub_one_eq_withDensity :
    arcsineMeasure.map (fun t ↦ 2 * t - 1) =
      (volume.restrict (Ioo (-1) 1)).withDensity
        fun x ↦ ENNReal.ofReal (π⁻¹ * √(1 - x ^ 2)⁻¹) := by
  rw [arcsineMeasure_eq_betaMeasure, show (fun t : ℝ ↦ 2 * t - 1) = fun t ↦ -1 + 2 * t by
      funext t; ring, betaMeasure_map_centered_eq_withDensity,
    withDensity_indicator measurableSet_Ioo]
  refine withDensity_congr_ae
    ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx ↦ ?_))
  have hx : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  dsimp only
  rw [beta_one_half_one_half, show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, rpow_neg hx,
    ← sqrt_eq_rpow, ← sqrt_inv, div_eq_inv_mul]

/-- Transported to `[-2, 2]` by `t ↦ 4 * t - 2`, the arcsine law has density
`π⁻¹ * √(4 - x²)⁻¹` on `(-2, 2)`. -/
theorem arcsineMeasure_map_four_mul_sub_two_eq_withDensity :
    arcsineMeasure.map (fun t ↦ 4 * t - 2) =
      (volume.restrict (Ioo (-2) 2)).withDensity
        fun x ↦ ENNReal.ofReal (π⁻¹ * √(4 - x ^ 2)⁻¹) := by
  have hcomp : (fun t : ℝ ↦ 4 * t - 2) = (fun x ↦ 0 + 2 * x) ∘ fun t ↦ 2 * t - 1 := by
    funext t
    simp only [Function.comp_apply]
    ring
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    arcsineMeasure_map_two_mul_sub_one_eq_withDensity, ← withDensity_indicator measurableSet_Ioo,
    map_affine_withDensity_volume _ two_ne_zero, ← withDensity_indicator measurableSet_Ioo]
  congr 1
  funext y
  rw [affineDensity_apply, sub_zero]
  by_cases hy : y ∈ Ioo (-2 : ℝ) 2
  · have hy' : y / 2 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hval : |(2 : ℝ)|⁻¹ * (π⁻¹ * √(1 - (y / 2) ^ 2)⁻¹) = π⁻¹ * √(4 - y ^ 2)⁻¹ := by
      -- Extract the squared dilation `2 ^ 2` from the radicand, so that `Real.sqrt_mul` splits
      -- off a factor `2` cancelling the Jacobian factor `|2|⁻¹`.
      rw [show 4 - y ^ 2 = 2 ^ 2 * (1 - (y / 2) ^ 2) by ring,
        Real.sqrt_inv, Real.sqrt_inv, Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two,
        abs_two, mul_inv]
      ring
    rw [indicator_of_mem hy, indicator_of_mem hy', ← ENNReal.ofReal_mul (by positivity), hval]
  · have hy' : y / 2 ∉ Ioo (-1 : ℝ) 1 := fun h ↦ hy ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [indicator_of_notMem hy, indicator_of_notMem hy', mul_zero]

/-- An arcsine random variable has a probability density. -/
theorem hasPDF_of_hasLaw_arcsineMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasLaw X arcsineMeasure P) : HasPDF X P :=
  HasLaw.hasPDF (arcsineMeasure_eq_withDensity ▸ hX)
    measurable_arcsinePDF.aemeasurable

/-- The density of an arcsine random variable is the named elementary density. -/
theorem pdf_eq_arcsinePDF_of_hasLaw_arcsineMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasLaw X arcsineMeasure P) :
    pdf X P =ᵐ[volume] arcsinePDF :=
  HasLaw.pdf_eq (arcsineMeasure_eq_withDensity ▸ hX)
    measurable_arcsinePDF.aemeasurable

/-- The Radon–Nikodym derivative of the arcsine law is its named elementary density. -/
theorem rnDeriv_arcsineMeasure : arcsineMeasure.rnDeriv volume =ᵐ[volume] arcsinePDF := by
  rw [arcsineMeasure_eq_withDensity]
  exact Measure.rnDeriv_withDensity volume measurable_arcsinePDF

end TauCeti.Probability
