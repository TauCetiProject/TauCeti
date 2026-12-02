/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.PhaseMeasure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The invariant measure of the phase cylinder: checks

Checks for `TauCeti.phaseMeasure`:

* `μ_A(A) = ℓ · ∫₀^π sin δ dδ = 2ℓ` for the phase cylinder `A = AddCircle ℓ × (0, π)`;
* the states leaving at an angle `δ ∈ (0, π/2)` carry half of the mass, `ℓ`.
-/

public section

noncomputable section

open Set MeasureTheory TauCeti

namespace TauCeti.Examples.PhaseMeasure

variable (ℓ : ℝ) [Fact (0 < ℓ)]

/-- `μ_A(A) = 2ℓ`. -/
example : phaseMeasure ℓ (univ ×ˢ Ioo 0 Real.pi) = ENNReal.ofReal (2 * ℓ) := by
  rw [← phaseMeasure_univ ℓ]
  refine measure_congr ?_
  rw [ae_eq_univ]
  exact phaseMeasure_compl_phaseCylinder ℓ

/-- The states leaving at an angle `δ ∈ (0, π/2)` have mass `ℓ`: `∫₀^{π/2} sin δ dδ = 1`. -/
example : phaseMeasure ℓ (univ ×ˢ Ioo 0 (Real.pi / 2)) = ENNReal.ofReal ℓ := by
  have hpi : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  rw [phaseMeasure_def, Measure.prod_prod, AddCircle.measure_univ,
    sinAngleMeasure_apply measurableSet_Ioo, Ioo_inter_Ioo, max_self, min_eq_left hpi,
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity),
      integral_sin, Real.cos_zero, Real.cos_pi_div_two]
    simp
  · exact (Real.continuous_sin.integrableOn_Icc (a := 0) (b := Real.pi / 2)).mono_set
      Ioo_subset_Icc_self
  · exact (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun δ hδ =>
      (Real.sin_pos_of_pos_of_lt_pi hδ.1 (by linarith [hδ.2])).le)

end TauCeti.Examples.PhaseMeasure
