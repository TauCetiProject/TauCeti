/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Stable.LevyMeasure
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# The intensity of the Poisson–Dirichlet point process

For `0 < ζ < 1`, the Poisson–Dirichlet law `PD(ζ)` is the law of the ranked and normalized points of
a Poisson process on `(0, ∞)` with intensity `ζ x ^ (-1 - ζ) dx`. This file defines the intensity
and computes its masses and moments. There is infinite mass near `0`, and mass `t ^ (-ζ)` above each
`t > 0`.

The definition makes sense for every real `ζ`, and gives the zero measure for `ζ ≤ 0`. Hypotheses on
`ζ` are assumed only where they are needed.

## Main definitions

* `TauCeti.Probability.zetaIntensity`: the measure `ζ x ^ (-1 - ζ) dx` on `(0, ∞)`.

## Main results

* `TauCeti.Probability.zetaIntensity_Ioi`, `TauCeti.Probability.zetaIntensity_Ici`: the mass above
  `t > 0` is `t ^ (-ζ)`;
* `TauCeti.Probability.zetaIntensity_univ`: the total mass is infinite;
* `TauCeti.Probability.setLIntegral_Ioi_rpow_zetaIntensity`,
  `TauCeti.Probability.setLIntegral_Ioo_rpow_zetaIntensity`: the moments above and below a cutoff;
* `TauCeti.Probability.zetaIntensity_restrict_Ici`: above a cutoff, the intensity is a multiple of a
  Pareto law;
* `TauCeti.Probability.stableLevyMeasure_one_eq_smul_zetaIntensity`: the Lévy measure of a totally
  skewed stable law is a multiple of the intensity.

## References

* D. Panchenko, *The Sherrington–Kirkpatrick Model*, Springer, 2013, Section 2.2.
* Adapted from LML (https://github.com/anhhuyalex/LML at commit
  f5adb9c714b7b0527d02aa8de8c77786ab12a332, Apache 2.0), file
  `LeanMachineLearning/ForMathlib/Probability/PointProcess/PoissonDirichlet/Basic.lean`
  (`ProbabilityTheory.zetaPoissonMeasure`, `ProbabilityTheory.zetaPoissonMeasure_Ioi`,
  `ProbabilityTheory.lintegral_zetaPoissonMeasure_Ici_rpow`,
  `ProbabilityTheory.lintegral_zetaPoissonMeasure_Ioo_one`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti.Probability

variable {ζ a t : ℝ}

/-- The measure `ζ x ^ (-1 - ζ) dx` on the positive half-line. -/
def zetaIntensity (ζ : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun x ↦ ENNReal.ofReal (ζ * x ^ (-1 - ζ))

/-- The defining formula of `zetaIntensity`. -/
theorem zetaIntensity_def (ζ : ℝ) : zetaIntensity ζ =
    (volume.restrict (Ioi 0)).withDensity fun x ↦ ENNReal.ofReal (ζ * x ^ (-1 - ζ)) := (rfl)

/-- `zetaIntensity ζ` is the zero measure for `ζ ≤ 0`. -/
theorem zetaIntensity_of_nonpos (hζ : ζ ≤ 0) : zetaIntensity ζ = 0 := by
  rw [zetaIntensity_def, ← withDensity_zero (μ := volume.restrict (Ioi 0))]
  refine withDensity_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 0 < x) ↦ ?_)
  exact ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hζ (by positivity))

instance (ζ : ℝ) : NullSingletonClass (zetaIntensity ζ) := by
  rw [zetaIntensity_def]
  infer_instance

instance (ζ : ℝ) : SigmaFinite (zetaIntensity ζ) := by
  rw [zetaIntensity_def]
  infer_instance

/-- Integrals against `zetaIntensity ζ` are weighted Lebesgue integrals over the positive
half-line. -/
theorem lintegral_zetaIntensity (ζ : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂zetaIntensity ζ = ∫⁻ x in Ioi 0, ENNReal.ofReal (ζ * x ^ (-1 - ζ)) * f x := by
  rw [zetaIntensity_def, lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [Pi.mul_apply]

/-- `zetaIntensity ζ` is carried by the positive half-line. -/
theorem ae_pos_zetaIntensity (ζ : ℝ) : ∀ᵐ x ∂zetaIntensity ζ, 0 < x := by
  rw [zetaIntensity_def]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

/-- `zetaIntensity ζ` does not charge the nonpositive half-line. -/
@[simp]
theorem zetaIntensity_Iic_zero (ζ : ℝ) : zetaIntensity ζ (Iic 0) = 0 := by
  simpa [ae_iff, Iic] using ae_pos_zetaIntensity ζ

/-- Integrals of powers over a set of positive reals. -/
theorem setLIntegral_rpow_zetaIntensity (ζ a : ℝ) {s : Set ℝ} (hs : s ⊆ Ioi 0) :
    ∫⁻ x in s, ENNReal.ofReal (x ^ a) ∂zetaIntensity ζ =
      ENNReal.ofReal ζ * ∫⁻ x in s, ENNReal.ofReal (x ^ (a - 1 - ζ)) := by
  rw [zetaIntensity_def, setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀' _ _
    (by fun_prop) _ (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    Measure.restrict_restrict' measurableSet_Ioi, inter_eq_left.2 hs,
    ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset hs
    ((ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 0 < x) ↦ ?_))
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul' (by positivity), ← ENNReal.ofReal_mul' (by positivity), mul_assoc,
    ← Real.rpow_add hx]
  ring_nf

/-- Moments above a cutoff: `∫_{(t, ∞)} x ^ a = ζ / (ζ - a) * t ^ (a - ζ)` for `a < ζ`. -/
theorem setLIntegral_Ioi_rpow_zetaIntensity (ha : a < ζ) (ht : 0 < t) :
    ∫⁻ x in Ioi t, ENNReal.ofReal (x ^ a) ∂zetaIntensity ζ =
      ENNReal.ofReal (ζ / (ζ - a) * t ^ (a - ζ)) := by
  rw [setLIntegral_rpow_zetaIntensity ζ a (Ioi_subset_Ioi ht.le),
    lintegral_ofReal_rpow_Ioi_of_lt (by linarith) ht, show a - 1 - ζ + 1 = a - ζ by ring,
    ← neg_sub ζ a, neg_div_neg_eq,
    ← ENNReal.ofReal_mul' (div_nonneg (Real.rpow_nonneg ht.le _) (sub_pos.2 ha).le)]
  congr 1
  ring

/-- Moments below a cutoff: `∫_{(0, t)} x ^ a = ζ / (a - ζ) * t ^ (a - ζ)` for `ζ < a`. -/
theorem setLIntegral_Ioo_rpow_zetaIntensity (ha : ζ < a) (ht : 0 ≤ t) :
    ∫⁻ x in Ioo 0 t, ENNReal.ofReal (x ^ a) ∂zetaIntensity ζ =
      ENNReal.ofReal (ζ / (a - ζ) * t ^ (a - ζ)) := by
  rw [setLIntegral_rpow_zetaIntensity ζ a Ioo_subset_Ioi_self,
    lintegral_ofReal_rpow_Ioo (by linarith) ht, show a - 1 - ζ + 1 = a - ζ by ring,
    ← ENNReal.ofReal_mul' (div_nonneg (Real.rpow_nonneg ht _) (sub_pos.2 ha).le)]
  congr 1
  ring

/-- The mass above `t > 0` is `t ^ (-ζ)`. -/
theorem zetaIntensity_Ioi (hζ : 0 < ζ) (ht : 0 < t) :
    zetaIntensity ζ (Ioi t) = ENNReal.ofReal (t ^ (-ζ)) := by
  simpa [hζ.ne'] using setLIntegral_Ioi_rpow_zetaIntensity hζ ht

/-- The mass of `[t, ∞)` is `t ^ (-ζ)`. -/
theorem zetaIntensity_Ici (hζ : 0 < ζ) (ht : 0 < t) :
    zetaIntensity ζ (Ici t) = ENNReal.ofReal (t ^ (-ζ)) := by
  rw [← measure_congr Ioi_ae_eq_Ici, zetaIntensity_Ioi hζ ht]

/-- The total mass is infinite. -/
@[simp]
theorem zetaIntensity_univ (hζ : 0 < ζ) : zetaIntensity ζ univ = ∞ := by
  have h := setLIntegral_rpow_zetaIntensity ζ 0 (Subset.refl (Ioi 0))
  rw [lintegral_ofReal_rpow_Ioi, ENNReal.mul_top (by simpa using hζ)] at h
  exact measure_mono_top (subset_univ _) (by simpa using h)

/-- Above a cutoff, `zetaIntensity ζ` is a multiple of a Pareto law. -/
theorem zetaIntensity_restrict_Ici (ζ : ℝ) (ht : 0 < t) :
    (zetaIntensity ζ).restrict (Ici t) =
      ENNReal.ofReal (t ^ (-ζ)) • paretoMeasure t ζ := by
  rw [zetaIntensity_def, restrict_withDensity measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici, inter_eq_left.2 (Ici_subset_Ioi.2 ht),
    ← withDensity_indicator measurableSet_Ici, paretoMeasure,
    ← withDensity_smul _ (measurable_paretoPDF t ζ)]
  congr 1 with x
  by_cases hx : t ≤ x
  · rw [indicator_of_mem (mem_Ici.2 hx), Pi.smul_apply, paretoPDF_of_le hx, smul_eq_mul,
      ← ENNReal.ofReal_mul (by positivity), Real.rpow_neg ht.le,
      show -(ζ + 1) = -1 - ζ by ring]
    congr 1
    field
  · rw [indicator_of_notMem (by simpa using hx), Pi.smul_apply,
      paretoPDF_of_lt (not_le.1 hx), smul_zero]

/-- The Lévy measure of a stable law with skewness `1` is a multiple of `zetaIntensity α`. -/
theorem stableLevyMeasure_one_eq_smul_zetaIntensity {α : ℝ} (hα₂ : α ≤ 2) :
    stableLevyMeasure α 1 =
      ENNReal.ofReal (2 * Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2) / (Real.pi * α)) •
        zetaIntensity α := by
  rcases le_or_gt α 0 with hα₀ | hα₀
  · rw [zetaIntensity_of_nonpos hα₀, smul_zero, stableLevyMeasure_eq_zero_of_not (by grind)]
  rcases hα₂.eq_or_lt with rfl | hα₂
  · rw [stableLevyMeasure_eq_zero_of_not (by grind)]
    simp
  have hα : α ∈ Ioo 0 2 := ⟨hα₀, hα₂⟩
  rw [stableLevyMeasure_def, zetaIntensity_def, ← withDensity_indicator measurableSet_Ioi,
    ← withDensity_smul _ (Measurable.indicator (by fun_prop) measurableSet_Ioi)]
  congr 1 with x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [stableLevyDensity_of_ne_zero (β := 1) hα (by simp) hx.ne, hx.not_gt]
  · simp
  · rw [stableLevyDensity_of_ne_zero hα (by simp) hx.ne', Pi.smul_apply,
      indicator_of_mem (mem_Ioi.2 hx), smul_eq_mul, ite_eq_left hx, abs_of_pos hx,
      ← ENNReal.ofReal_mul' (mul_nonneg hα₀.le (Real.rpow_nonneg hx.le _)),
      show -(α + 1) = -1 - α by ring]
    congr 1
    field

end TauCeti.Probability
