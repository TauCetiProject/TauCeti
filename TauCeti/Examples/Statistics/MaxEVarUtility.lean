/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Statistics.EValue.Utility.Maximal
public import TauCeti.Topology.UnitInterval.Half
public import TauCeti.Topology.UnitInterval.Quarter
import TauCeti.Examples.MeasureTheory.Integral.EReal.Jensen
import TauCeti.Examples.Statistics.EValue

/-!
# Checks of the maximal expected utility

* For the null `{Ber (1/4)}` and the alternative `Ber (1/2)`, the maximal expected logarithm is
  `log (4 / 3) / 2`.
* Merging the two points gives the value `0`, so the data processing inequality can be strict.
* Exchanging the two points, which preserves the alternative `Ber (1/2)`, gives the same value for
  the null `{Ber (3/4)}`.
* For the set of all probability measures, the maximal expected logarithm is `0`; for the empty
  null and a probability measure, it is `∞`.
-/

public section

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal

namespace TauCeti.Examples.MaxEVarUtility

/-- The maximal expected logarithm for the null `{Ber (1/4)}` and the alternative `Ber (1/2)`. -/
theorem maxEVarUtility_log_quarter_half :
    maxEVarUtility Ber(true, false, half) {Ber(true, false, quarter)} .log =
      ((Real.log (4 / 3) / 2 : ℝ) : EReal) := by
  rw [← ERealJensenExample.iSup_erealIntegral_log_coin, maxEVarUtility_def]
  refine iSup_congr fun X ↦ iSup_congr_Prop ?_ fun _ ↦ by simp
  rw [EValue.isEVar_bernoulliMeasure_quarter_iff]
  simp [lintegral_add_measure, lintegral_smul_measure, div_eq_mul_inv, mul_comm, mul_assoc]

/-- After the two points are merged, the null and the alternative are the same Dirac mass, and the
maximal expected logarithm is smaller than for the null `{Ber (1/4)}` and the alternative
`Ber (1/2)`. -/
theorem maxEVarUtility_log_map_unit_lt :
    maxEVarUtility (Ber(true, false, half).map fun _ ↦ ())
        (Measure.map (fun _ ↦ ()) '' {Ber(true, false, quarter)}) .log <
      maxEVarUtility Ber(true, false, half) {Ber(true, false, quarter)} .log := by
  have h : maxEVarUtility (Ber(true, false, half).map fun _ ↦ ())
      (Measure.map (fun _ ↦ ()) '' {Ber(true, false, quarter)}) .log = 0 := by
    rw [maxEVarUtility_eq_of_dirac_mem] <;> simp [Measure.map_const]
  rw [h, maxEVarUtility_log_quarter_half, EReal.coe_pos]
  exact half_pos (Real.log_pos (by norm_num))

/-- By symmetry, the maximal expected logarithm for the alternative `Ber (1/2)` is the same for the
null `{Ber (3/4)}` as for the null `{Ber (1/4)}`. -/
theorem maxEVarUtility_log_symm_quarter_half :
    maxEVarUtility Ber(true, false, half) {Ber(true, false, σ quarter)} .log =
      ((Real.log (4 / 3) / 2 : ℝ) : EReal) := by
  -- The negation maps the law of parameter `p` to the law of parameter `1 - p`.
  have h (p : I) : Ber(true, false, p).map not = Ber(true, false, σ p) := by
    rw [map_bernoulliMeasure' _ _ .of_discrete, bernoulliMeasure_def, bernoulliMeasure_def,
      add_comm]
    simp
  rw [← maxEVarUtility_log_quarter_half, ← h, ← image_singleton,
    ← Bool.involutive_not.maxEVarUtility_map .of_discrete, h, symm_half]

section Extreme

variable {𝓧 : Type*} [MeasurableSpace 𝓧] (P : Measure 𝓧) [IsProbabilityMeasure P]

/-- No e-variable for the set of all probability measures has positive expected logarithm. -/
example : maxEVarUtility P {μ | IsProbabilityMeasure μ} .log = 0 := by
  rw [maxEVarUtility_eq_of_dirac_mem P _ (fun _ (hμ : IsProbabilityMeasure _) ↦
    hμ.measure_univ.le) fun _ ↦ Measure.dirac.isProbabilityMeasure]
  simp

example : maxEVarUtility P ∅ .log = ⊤ := by
  simp

end Extreme

end TauCeti.Examples.MaxEVarUtility
