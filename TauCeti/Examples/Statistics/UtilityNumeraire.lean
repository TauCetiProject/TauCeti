/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Examples.Statistics.EVarUtility
public import TauCeti.Examples.Statistics.ProductNumeraire
public import TauCeti.Statistics.EValue.Numeraire.Basic
public import TauCeti.Topology.UnitInterval.Quarter

/-!
# Examples of numeraires for a utility

* For the null `{Ber (1/4)}` and the alternative `Ber (1/2)`, the numeraire e-variable has the
  values `2` at `true` and `2/3` at `false`. This is the likelihood ratio.
* For the empty null, the constant `∞` is a numeraire e-variable.
* For the utility `0`, every element of every set of functions is a numeraire. So the
  uniqueness of numeraires needs a hypothesis on the derivative of the utility.
-/

public section

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal

namespace TauCeti.Examples.UtilityNumeraire

/-! ### One Bernoulli law -/

/-- The numeraire e-variable for the null `{Ber (1/4)}` and the alternative `Ber (1/2)` is the
likelihood ratio, with value `2` at `true` and `2/3` at `false`. -/
theorem isNumeraire_bernoulliMeasure_quarter :
    IsNumeraire ProductNumeraireExamples.ratio {Ber(true, false, quarter)}
      Ber(true, false, half) :=
  isNumeraire_iff.2 ⟨isEVar_singleton_iff.2
    ⟨measurable_of_finite _, ProductNumeraireExamples.lintegral_ratio_le_one⟩,
    fun _ hY ↦ ProductNumeraireExamples.lintegral_div_ratio_le (hY.lintegral_le_one rfl)⟩

/-! ### The empty null -/

example {𝓧 : Type*} [MeasurableSpace 𝓧] (P : Measure 𝓧) : IsNumeraire (fun _ ↦ ∞) ∅ P :=
  isNumeraireFor_of_ae_eq_top (by simp) (isEVar_empty_iff.2 measurable_const) (by simp)

/-! ### The zero utility -/

/-- Every element of every set of functions is a numeraire for the utility `0`. -/
theorem isNumeraireFor_zero {𝓧 : Type*} [MeasurableSpace 𝓧] (P : Measure 𝓧)
    {𝓔 : Set (𝓧 → ℝ≥0∞)} {X : 𝓧 → ℝ≥0∞} (hX : X ∈ 𝓔) :
    IsNumeraireFor EVarUtility.zero X 𝓔 P := by
  refine ⟨hX, fun Y _ ↦ ?_, fun Y _ ↦ ?_⟩ <;> simp [EVarUtility.deriv_zero, erealIntegral_def]

end TauCeti.Examples.UtilityNumeraire
