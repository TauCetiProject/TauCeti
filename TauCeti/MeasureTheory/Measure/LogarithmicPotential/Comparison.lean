/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Basic
public import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Potential
import TauCeti.Analysis.SpecialFunctions.Integrability.Log

/-!
# Comparison of extended-real and planar logarithmic potentials on `ℂ`

Relates the extended-real logarithmic potential `MeasureTheory.ProbabilityMeasure.logPotential`
defined on pseudo-extended metric spaces to the planar Bochner-integral potential
`MeasureTheory.Measure.logarithmicPotential` on `ℂ`.

## Main statements

* `MeasureTheory.ProbabilityMeasure.logPotential_eq_neg_measure_logarithmicPotential`: when
  `y ↦ Real.log ‖x - y‖` is `μ`-integrable and `μ {x} = 0`, `μ.logPotential x` equals
  `-(μ : Measure ℂ).logarithmicPotential x`.
* `MeasureTheory.ProbabilityMeasure.logPotential_eq_neg_measure_logarithmicPotential_of_notMem`
  gives the same equality outside a compact carrier of the measure.
-/

public section

open MeasureTheory

namespace MeasureTheory.ProbabilityMeasure

/-- On `ℂ`, when `y ↦ log ‖x - y‖` is integrable and `μ` has no atom at `x`, `μ.logPotential x`
equals `-(μ : Measure ℂ).logarithmicPotential x`. -/
theorem logPotential_eq_neg_measure_logarithmicPotential (μ : ProbabilityMeasure ℂ) (x : ℂ)
    (hint : Integrable (fun y ↦ Real.log ‖x - y‖) (μ : Measure ℂ))
    (hx : (μ : Measure ℂ) {x} = 0) :
    μ.logPotential x = ((-(μ : Measure ℂ).logarithmicPotential x : ℝ) : EReal) := by
  have hne : ∀ᵐ y ∂(μ : Measure ℂ), dist x y ≠ 0 := by
    have hne' : ∀ᵐ y ∂(μ : Measure ℂ), y ≠ x := ae_iff.mpr (by simpa using hx)
    filter_upwards [hne'] with y hy
    exact dist_ne_zero.mpr (Ne.symm hy)
  have hint' : Integrable (fun y ↦ Real.log (dist x y)) (μ : Measure ℂ) := by
    simpa only [Complex.dist_eq] using hint
  rw [μ.logPotential_eq_integral x hint' hne, Measure.logarithmicPotential_def, integral_neg]
  simp only [Complex.dist_eq]

/-- Outside a compact carrier the extended potential is finite and equals the negative
of the planar Bochner potential. -/
theorem logPotential_eq_neg_measure_logarithmicPotential_of_notMem
    {μ : ProbabilityMeasure ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hμ : (μ : Measure ℂ) Kᶜ = 0) {z : ℂ} (hz : z ∉ K) :
    μ.logPotential z = ↑(-(μ : Measure ℂ).logarithmicPotential z) :=
  μ.logPotential_eq_neg_measure_logarithmicPotential z
    (TauCeti.integrable_log_norm_sub_of_notMem hK hμ hz)
    (measure_mono_null (Set.singleton_subset_iff.mpr hz) hμ)

/-- Off a compact carrier the potential is finite. -/
theorem logPotential_eq_coe_toReal_of_notMem {μ : ProbabilityMeasure ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hμ : (μ : Measure ℂ) Kᶜ = 0) {z : ℂ}
    (hz : z ∉ K) : μ.logPotential z = (μ.logPotential z).toReal := by
  simp [logPotential_eq_neg_measure_logarithmicPotential_of_notMem hK hμ hz]

end MeasureTheory.ProbabilityMeasure
