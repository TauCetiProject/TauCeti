/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Statistics.EValue.Numeraire.Basic
public import TauCeti.Topology.UnitInterval.Quarter
import TauCeti.Examples.Statistics.EValue
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Examples of numeraires for a utility

* For the null `{Ber (1/4)}` and the alternative `Ber (1/2)`, the numeraire e-variable has the
  values `2` at `true` and `2/3` at `false`. This is the likelihood ratio.
* For the empty null, the constant `∞` is a numeraire e-variable.
* The constant `0` is a utility, for which every element of every set of functions is a numeraire.
  So the uniqueness of numeraires needs a hypothesis on the derivative of the utility.
-/

public section

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal

namespace TauCeti.Examples.UtilityNumeraire

/-! ### One Bernoulli law -/

/-- The numeraire e-variable for the null `{Ber (1/4)}` and the alternative `Ber (1/2)`. -/
theorem isNumeraire_bernoulliMeasure_quarter :
    IsNumeraire (fun b ↦ cond b 2 (2 / 3)) {Ber(true, false, quarter)}
      Ber(true, false, half) := by
  have h₁ : toNNReal half = 2⁻¹ := by ext; simp
  have h₂ : toNNReal (σ half) = 2⁻¹ := by ext; norm_num
  have h_univ : {b | cond b (2 : ℝ≥0∞) (2 / 3) ≠ 0 ∧ cond b (2 : ℝ≥0∞) (2 / 3) ≠ ∞} = univ := by
    ext b
    cases b <;> simp
  refine isNumeraire_iff.2 ⟨EValue.isEVar_bernoulliMeasure_quarter_cond, fun Y hY ↦ ?_⟩
  rw [EValue.isEVar_bernoulliMeasure_quarter_iff] at hY
  rw [h_univ, measure_univ, Probability.lintegral_bernoulliMeasure, h₁, h₂]
  refine le_trans (le_of_eq ?_) hY
  simp only [Bool.cond_true, Bool.cond_false, ENNReal.smul_def, smul_eq_mul, div_eq_mul_inv]
  rw [ENNReal.mul_inv (by simp) (by simp), inv_inv, ENNReal.coe_inv two_ne_zero,
    show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp)]
  push_cast
  ring

/-! ### The empty null -/

example {𝓧 : Type*} [MeasurableSpace 𝓧] (P : Measure 𝓧) : IsNumeraire (fun _ ↦ ∞) ∅ P :=
  isNumeraireFor_of_ae_eq_top (by simp) (isEVar_empty_iff.2 measurable_const) (by simp)

/-! ### A constant utility -/

/-- The constant `0`, as a utility. -/
noncomputable def zeroUtility : EVarUtility :=
  .ofConcaveOn (fun _ ↦ 0) (fun _ ↦ 0) continuous_const (fun _ _ ↦ EReal.coe_zero.symm)
    monotoneOn_const (concaveOn_const 0 (convex_Ioi 0)) (differentiableOn_const 0)

/-- The derivative of the constant utility vanishes. -/
theorem deriv_zeroUtility : zeroUtility.deriv = fun _ ↦ 0 :=
  zeroUtility.deriv_eq_of_hasDerivAt (g := fun _ ↦ 0) (g' := fun _ ↦ 0) continuous_const
    (fun _ _ ↦ by rw [zeroUtility, EVarUtility.ofConcaveOn_apply, EReal.coe_zero])
    (fun x _ ↦ hasDerivAt_const x 0) (by simp)

/-- Every element of every set of functions is a numeraire for the constant utility. -/
theorem isNumeraireFor_zeroUtility {𝓧 : Type*} [MeasurableSpace 𝓧] (P : Measure 𝓧)
    {𝓔 : Set (𝓧 → ℝ≥0∞)} {X : 𝓧 → ℝ≥0∞} (hX : X ∈ 𝓔) : IsNumeraireFor zeroUtility X 𝓔 P := by
  refine ⟨hX, fun Y _ ↦ ?_, fun Y _ ↦ ?_⟩ <;> simp [deriv_zeroUtility, erealIntegral_def]

end TauCeti.Examples.UtilityNumeraire
