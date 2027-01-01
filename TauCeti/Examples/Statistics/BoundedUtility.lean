/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.EValue.Numeraire.Bounded
public import TauCeti.Statistics.EValue.Utility.Log
import TauCeti.Examples.Statistics.EValue

/-!
# Checks of the first-order condition for a bounded utility

* For the bounded logarithms, the e-variables for a set of measures of mass at most `1` have an
  element which satisfies the first-order condition.
* The e-variables for an arbitrary set of measures, for which `1` may not be an e-variable, have an
  element of greatest expected bounded logarithm.
* For the null `{δ_false}` on `Bool` and an alternative which charges `true`, an e-variable of
  greatest expected bounded logarithm is infinite at `true`, an observation which is impossible
  under the null.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.Examples.BoundedUtility

variable {N : ℝ}

example {𝓧 : Type*} [MeasurableSpace 𝓧] (P : Measure 𝓧) [IsFiniteMeasure P] {S : Set (Measure 𝓧)}
    (hS : ∀ μ ∈ S, μ univ ≤ 1) (hN : 0 < N) :
    ∃ X, IsEVar X S ∧ ∀ Y, IsEVar Y S →
      erealIntegral P (fun ω ↦ (EVarUtility.boundedLog N hN).deriv (X ω) * ((Y ω : EReal) - X ω))
        ≠ ⊥ ∧
      erealIntegral P (fun ω ↦ (EVarUtility.boundedLog N hN).deriv (X ω) * ((Y ω : EReal) - X ω))
        ≤ 0 :=
  (isEVarClass_isEVar S hS).exists_forall_erealIntegral_deriv_mul_sub (by simp) P

example {𝓧 : Type*} [MeasurableSpace 𝓧] (P : Measure 𝓧) [IsFiniteMeasure P] (S : Set (Measure 𝓧))
    (hN : 0 < N) :
    ∃ X, IsEVar X S ∧ IsMaxOn (fun Y : 𝓧 → ℝ≥0∞ ↦
      erealIntegral P fun ω ↦ EVarUtility.boundedLog N hN (Y ω)) {Y | IsEVar Y S} X :=
  EVarUtility.exists_isMaxOn_erealIntegral (by simp) (convex_isEVar S)
    ⟨0, isEVar_zero⟩ (fun _ hY ↦ hY.measurable.aemeasurable) fun _ hY ↦
      isEVar_liminf hY

/-- For the null `{δ_false}`, an e-variable of greatest expected bounded logarithm is infinite at
`true`, if the alternative charges `true`. -/
theorem eq_top_of_isMaxOn_boundedLog (hN : 0 < N) {P : Measure Bool} [IsFiniteMeasure P]
    (hP : P {true} ≠ 0) {X : Bool → ℝ≥0∞} (hX : IsEVar X {Measure.dirac false})
    (hmax : IsMaxOn (fun Y : Bool → ℝ≥0∞ ↦
      erealIntegral P fun ω ↦ EVarUtility.boundedLog N hN (Y ω))
      {Y | IsEVar Y {Measure.dirac false}} X) : X true = ∞ := by
  have h_one : IsEVar 1 {Measure.dirac false} := isEVar_one_iff.2 (by simp)
  have h_meas ⦃Y : Bool → ℝ≥0∞⦄ (_ : Y ∈ {Y | IsEVar Y {Measure.dirac false}}) :
      AEMeasurable Y P := (measurable_of_finite Y).aemeasurable
  -- The e-variable with value `∞` at `true` gives a finite integral only if `U'(X true) = 0`.
  have h := ne_top_of_le_ne_top
    (EVarUtility.lintegral_deriv_mul_self_ne_top_of_isMaxOn (by simp)
      (convex_isEVar _) h_one h_meas hX hmax)
    (EVarUtility.lintegral_deriv_mul_le_of_isMaxOn (by simp)
      (convex_isEVar _) h_one h_meas hX hmax EValue.isEVar_dirac_false)
  by_contra hX_top
  have hpos := (EVarUtility.strictAnti_deriv_boundedLog hN) (lt_top_iff_ne_top.2 hX_top)
  rw [EVarUtility.deriv_boundedLog_top] at hpos
  refine h (top_unique ?_)
  calc ∞ = ∫⁻ ω in {true},
        ((EVarUtility.boundedLog N hN).deriv (X ω)).toENNReal * cond ω ∞ 1 ∂P := by
        have hD : ((EVarUtility.boundedLog N hN).deriv (X true)).toENNReal ≠ 0 := by
          simpa [EReal.toENNReal_eq_zero_iff] using hpos
        simp [ENNReal.mul_top hD, ENNReal.mul_top hP]
    _ ≤ _ := setLIntegral_le_lintegral _ _

end TauCeti.Examples.BoundedUtility
