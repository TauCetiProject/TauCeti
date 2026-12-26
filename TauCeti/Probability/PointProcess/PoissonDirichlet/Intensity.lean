/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Pareto
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Probability.Distributions.Pareto.PDF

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
* `TauCeti.Probability.map_const_mul_zetaIntensity`: dilation by `s > 0` multiplies the intensity by
  `s ^ ζ`;
* `TauCeti.Probability.zetaIntensity_restrict_Ici`: above a cutoff, the intensity is a multiple of a
  Pareto law.

The Lévy measure of a stable law with skewness `1` is a multiple of the intensity
(`TauCeti.Probability.stableLevyMeasure_one_eq_smul_zetaIntensity`).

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
@[simp]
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
@[simp]
theorem zetaIntensity_Ioi (hζ : 0 < ζ) (ht : 0 < t) :
    zetaIntensity ζ (Ioi t) = ENNReal.ofReal (t ^ (-ζ)) := by
  simpa [hζ.ne'] using setLIntegral_Ioi_rpow_zetaIntensity hζ ht

/-- The mass of `[t, ∞)` is `t ^ (-ζ)`. -/
@[simp]
theorem zetaIntensity_Ici (hζ : 0 < ζ) (ht : 0 < t) :
    zetaIntensity ζ (Ici t) = ENNReal.ofReal (t ^ (-ζ)) := by
  rw [← measure_congr Ioi_ae_eq_Ici, zetaIntensity_Ioi hζ ht]

/-- The total mass is infinite. -/
@[simp]
theorem zetaIntensity_univ (hζ : 0 < ζ) : zetaIntensity ζ univ = ∞ := by
  have h := setLIntegral_rpow_zetaIntensity ζ 0 (Subset.refl (Ioi 0))
  rw [lintegral_ofReal_rpow_Ioi, ENNReal.mul_top (by simpa using hζ)] at h
  exact measure_mono_top (subset_univ _) (by simpa using h)

/-- **Scaling law.** Dilation by `s > 0` multiplies `zetaIntensity ζ` by `s ^ ζ`. This holds for
every real `ζ`, since the measure is zero for `ζ ≤ 0`. -/
theorem map_const_mul_zetaIntensity (ζ : ℝ) {s : ℝ} (hs : 0 < s) :
    (zetaIntensity ζ).map (s * ·) = ENNReal.ofReal (s ^ ζ) • zetaIntensity ζ := by
  rcases le_or_gt ζ 0 with hζ | hζ
  · simp [hζ]
  -- Both measures vanish on `(-∞, 0]`, so it is enough to compare the masses of `(x, ∞)`, `x > 0`.
  have hIic : (zetaIntensity ζ).map (s * ·) (Iic 0) = 0 := by
    rw [Measure.map_apply (by fun_prop) measurableSet_Iic, preimage_const_mul_Iic₀ _ hs, zero_div,
      zetaIntensity_Iic_zero]
  have hIio {x : ℝ} (hx : x < 0) : zetaIntensity ζ (Iio x) = 0 :=
    measure_mono_null (Iio_subset_Iic hx.le) (zetaIntensity_Iic_zero ζ)
  have hIio' {x : ℝ} (hx : x < 0) : (zetaIntensity ζ).map (s * ·) (Iio x) = 0 :=
    measure_mono_null (Iio_subset_Iic hx.le) hIic
  have hIoi {x : ℝ} (hx : 0 < x) :
      (zetaIntensity ζ).map (s * ·) (Ioi x) = ENNReal.ofReal (s ^ ζ * x ^ (-ζ)) := by
    rw [Measure.map_apply (by fun_prop) measurableSet_Ioi, preimage_const_mul_Ioi₀ _ hs,
      zetaIntensity_Ioi hζ (div_pos hx hs), Real.div_rpow hx.le hs.le, Real.rpow_neg hs.le,
      div_inv_eq_mul, mul_comm]
  refine Measure.ext_of_Iio_of_Ioi 0 ?_ (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    fun x hx ↦ ?_
  · simp [measure_mono_null (singleton_subset_iff.2 self_mem_Iic) hIic]
  · simp [hIio' hx]
  · simp [hIoi hx]
  · simp [hIio' hx, hIio hx]
  · rw [hIoi hx, smul_apply, zetaIntensity_Ioi hζ hx, smul_eq_mul,
      ENNReal.ofReal_mul (by positivity)]

/-- Above a cutoff, `zetaIntensity ζ` is a multiple of a Pareto law. -/
theorem zetaIntensity_restrict_Ici (ζ : ℝ) (ht : 0 < t) :
    (zetaIntensity ζ).restrict (Ici t) =
      ENNReal.ofReal (t ^ (-ζ)) • paretoMeasure t ζ := by
  rw [zetaIntensity_def, restrict_withDensity measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici, inter_eq_left.2 (Ici_subset_Ioi.2 ht),
    smul_paretoMeasure (by positivity)]
  congr 1 with x
  rw [Real.rpow_neg ht.le, show -(ζ + 1) = -1 - ζ by ring]
  congr 2
  field

end TauCeti.Probability
