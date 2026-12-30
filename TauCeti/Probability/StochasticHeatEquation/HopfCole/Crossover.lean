/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.CDF
public import TauCeti.Analysis.PDE.HeatKernel.Basic

/-!
# The KPZ crossover distribution

Take `μ` to be the law of the narrow-wedge stochastic heat solution at time `T` and position
zero. Its CDF is the KPZ one-point distribution. The crossover variable of Amir, Corwin and
Quastel is the logarithm of the ratio of the solution to the deterministic heat profile,
shifted by `T / 24`. The kernel here solves the heat equation
with generator Δ, so the profile for generator Δ/2 uses time `T / 2`.

The change of law only requires positivity almost surely. We prove the CDF formula and recover
the original law by exponentiation, without assuming that the solution has a density.

## References

* G. Amir, I. Corwin, J. Quastel, *Probability distribution of the free energy of the continuum
  directed random polymer in 1+1 dimensions*, (1.9)–(1.13).
-/

public section

open MeasureTheory ProbabilityTheory Real Set

namespace TauCeti

/-- The crossover law at time `T` from the one-point law `μ` of the stochastic heat solution. -/
noncomputable def kpzCrossoverLaw (T : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  μ.map fun z ↦ log (z / heatKernel (T / 2) (0 : ℝ)) + T / 24

instance (T : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (kpzCrossoverLaw T μ) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

variable {T : ℝ} {μ : Measure ℝ}

/-- Undoing the shift and the heat normalization recovers the full one-point law. -/
theorem map_exp_kpzCrossoverLaw (hT : 0 < T) (hμ : ∀ᵐ z ∂μ, 0 < z) :
    (kpzCrossoverLaw T μ).map (fun s ↦ heatKernel (T / 2) (0 : ℝ) * exp (s - T / 24)) = μ := by
  have hp := heatKernel_pos (half_pos hT) (0 : ℝ)
  rw [kpzCrossoverLaw, Measure.map_map (by fun_prop) (by fun_prop)]
  refine (Measure.map_congr ?_).trans (Measure.map_id (μ := μ))
  filter_upwards [hμ] with z hz
  simp only [Function.comp_apply, add_sub_cancel_right, exp_log (div_pos hz hp), id_eq]
  exact mul_div_cancel₀ _ hp.ne'

/-- The crossover CDF is the KPZ one-point CDF at the exponentially transformed threshold. -/
theorem cdf_kpzCrossoverLaw [IsProbabilityMeasure μ] (hT : 0 < T) (hμ : ∀ᵐ z ∂μ, 0 < z)
    (s : ℝ) :
    cdf (kpzCrossoverLaw T μ) s = cdf μ (heatKernel (T / 2) (0 : ℝ) * exp (s - T / 24)) := by
  have hp := heatKernel_pos (half_pos hT) (0 : ℝ)
  rw [cdf_eq_real, cdf_eq_real, kpzCrossoverLaw,
    map_measureReal_apply (by fun_prop) measurableSet_Iic]
  apply measureReal_congr
  filter_upwards [hμ] with z hz
  simp only [mem_preimage, mem_Iic, ← le_sub_iff_add_le, log_le_iff_le_exp (div_pos hz hp),
    div_le_iff₀ hp, mul_comm (exp _)]

/-- At unit time the threshold uses the exact factor `1 / √(2π)`. -/
theorem cdf_kpzCrossoverLaw_one [IsProbabilityMeasure μ] (hμ : ∀ᵐ z ∂μ, 0 < z) (s : ℝ) :
    cdf (kpzCrossoverLaw 1 μ) s = cdf μ ((√(2 * π))⁻¹ * exp (s - 1 / 24)) := by
  rw [cdf_kpzCrossoverLaw one_pos hμ, heatKernel_real_zero,
    show 4 * π * (1 / 2) = 2 * π by ring]

end TauCeti
