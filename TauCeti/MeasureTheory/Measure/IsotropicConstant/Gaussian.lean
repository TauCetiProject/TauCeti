/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.MeasureTheory.Measure.IsotropicConstant.Basic
import TauCeti.MeasureTheory.Function.EssSup.Basic
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# The isotropic constant of the Gaussian measure

The standard Gaussian measure of a real inner product space is in isotropic position, and its
density `(2π) ^ (-n / 2) * exp (-‖x‖ ^ 2 / 2)` is maximal at `0`. So its isotropic constant is
`1 / √(2π)` in every positive dimension `n` (`TauCeti.isotropicConstant_stdGaussian`).
-/

public section

open MeasureTheory ProbabilityTheory Module Real
open scoped ENNReal

namespace TauCeti

/-- **The isotropic constant of the standard Gaussian measure** is `1 / √(2π)` in every positive
dimension. -/
theorem isotropicConstant_stdGaussian (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    (stdGaussian E).isotropicConstant = (√(2 * π))⁻¹ := by
  have hn : (finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  set a : ℝ := (2 * π) ^ (-(finrank ℝ E : ℝ) / 2)
  have ha : 0 ≤ a := by positivity
  -- The density is continuous and maximal at `0`, so its essential supremum is its value there.
  set g : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (a * Real.exp (-‖x‖ ^ 2 / 2))
  have hg : Continuous g := ENNReal.continuous_ofReal.comp (by fun_prop)
  have hsup : essSup g volume = ENNReal.ofReal a := by
    refine le_antisymm (essSup_le_of_ae_le _ (.of_forall fun x ↦ ENNReal.ofReal_le_ofReal ?_)) ?_
    · exact mul_le_of_le_one_right ha (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖x‖]))
    · have h := le_essSup_of_lowerSemicontinuousAt (μ := volume) (x := (0 : E))
        (hg.lowerSemicontinuous.lowerSemicontinuousAt 0) (by simp [Measure.support_eq_univ])
      simpa [g] using h
  have hid : IsCenteredWithCovariance id LinearMap.id (stdGaussian E) :=
    (HasLaw.id (μ := stdGaussian E)).isCenteredWithCovariance_stdGaussian
  rw [hid.isotropicConstant_eq, Probability.stdGaussian_eq_withDensity_norm,
    essSup_congr_ae (Measure.rnDeriv_withDensity volume hg.measurable), hsup,
    ENNReal.toReal_ofReal ha, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow,
    ← Real.rpow_neg (by positivity)]
  congr 1
  field_simp

end TauCeti
