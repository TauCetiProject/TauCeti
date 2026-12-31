/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Finance.RiskMeasure.AverageValueAtRisk
public import TauCeti.Probability.Finance.RiskMeasure.MinimalPenalty

/-!
# Risk measures of the law of a position

On a discrete space Value at Risk is monetary and positively homogeneous. On a finite
discrete space every position is integrable, so the dual representation of Average Value
at Risk gives coherence by the Artzner–Delbaen–Eber–Heath representation (with level one
identified with expected loss by `TauCeti.Finance.averageValueAtRisk_map_one`). Its set of
probability measures is exactly the set of measures with nonpositive minimal penalty.
For necessity, test the Rockafellar–Uryasev bound at zero on negative indicators.

## References

* P. Artzner, F. Delbaen, J.-M. Eber, D. Heath, *Coherent measures of risk*, Math. Finance 9
  (1999), 203–228, Propositions 3.1 and 4.1.
* H. Föllmer, A. Schied, *Convex and coherent risk measures*, in Encyclopedia of Quantitative
  Finance, Wiley, 2010, equation (5.5), p. 6.
-/

public section

open MeasureTheory Set

namespace TauCeti.Finance

variable {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] {t : ℝ}

/-- Value at Risk of the law is a monetary risk measure on a discrete space. -/
theorem isMonetaryRiskMeasure_valueAtRisk (h0 : 0 < t) (h1 : t < 1) :
    IsMonetaryRiskMeasure (fun X ↦ valueAtRisk (P.map X) t) :=
  isMonetaryRiskMeasure_iff.2
    ⟨fun _ _ h ↦ valueAtRisk_map_le_of_ae_le h0 Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable (ae_of_all _ h),
      fun _ ↦ valueAtRisk_map_add_const h0 h1 Measurable.of_discrete.aemeasurable⟩

/-- Value at Risk of the law is monetary and positively homogeneous on a discrete space. -/
theorem isMonetaryRiskMeasure_valueAtRisk_and_homogeneous (h0 : 0 < t) (h1 : t < 1) :
    IsMonetaryRiskMeasure (fun X ↦ valueAtRisk (P.map X) t) ∧
      ∀ c : ℝ, 0 ≤ c → ∀ X : Ω → ℝ, valueAtRisk (P.map (c • X)) t =
        c * valueAtRisk (P.map X) t :=
  ⟨isMonetaryRiskMeasure_valueAtRisk P h0 h1,
    fun _ hc _ ↦ valueAtRisk_map_smul h0 Measurable.of_discrete.aemeasurable hc⟩

variable [Finite Ω]

/-- Average Value at Risk of the law is coherent, including at level one. -/
theorem isCoherentRiskMeasure_averageValueAtRisk (h0 : 0 < t) (h1 : t ≤ 1) :
    IsCoherentRiskMeasure (fun X ↦ averageValueAtRisk (P.map X) t) := by
  let S := {Q : ProbabilityMeasure Ω | ENNReal.ofReal t • (Q : Measure Ω) ≤ P}
  have hS : S.Nonempty := by
    refine ⟨⟨P, inferInstance⟩, Measure.le_iff.mpr fun s _ ↦ ?_⟩
    simpa [smul_apply] using mul_le_mul_left (ENNReal.ofReal_le_one.mpr h1) (P s)
  convert isCoherent_sSup_integral S hS using 1
  exact funext fun X ↦ (isGreatest_integral_averageValueAtRisk P
    (X := X) .of_finite h0 h1).csSup_eq.symm

/-- The probability measures with nonpositive minimal penalty for Average Value at Risk
are exactly those dominated by the reference measure after scaling by the level. -/
theorem minimalPenalty_averageValueAtRisk_nonpos_iff (h0 : 0 < t) (h1 : t ≤ 1)
    (Q : ProbabilityMeasure Ω) :
    minimalPenalty (fun X ↦ averageValueAtRisk (P.map X) t) Q ≤ 0 ↔
      ENNReal.ofReal t • (Q : Measure Ω) ≤ P := by
  have hρ := (isCoherentRiskMeasure_averageValueAtRisk P h0 h1).isMonetaryRiskMeasure
  rw [hρ.minimalPenalty_nonpos_iff]
  refine ⟨fun h ↦ Measure.le_iff.mpr fun s hs ↦ ?_,
    fun h Y ↦ integral_neg_le_averageValueAtRisk (Q := Q) (X := Y) .of_finite h0 h⟩
  let Y := -(s.indicator (1 : Ω → ℝ))
  have he (R : Measure Ω) : ∫ ω, -Y ω ∂R = R.real s := by
    simpa [Y] using integral_indicator_one (μ := R) hs
  have hY : Integrable Y P := .of_finite
  have hb : averageValueAtRisk (P.map Y) t ≤ t⁻¹ * P.real s := by
    rcases h1.eq_or_lt with rfl | ht
    · simp [averageValueAtRisk_map_one hY.aemeasurable, he]
    have hi : Integrable (fun x : ℝ ↦ max (-x) 0) (P.map Y) :=
      (integrable_map_measure (by fun_prop) hY.aemeasurable).mpr .of_finite
    refine ((isLeast_averageValueAtRisk _ hi h0 ht).1.2 ⟨0, rfl⟩).trans_eq ?_
    have hn (ω) : 0 ≤ -Y ω := by simp [Y, indicator_nonneg]
    dsimp only
    rw [integral_map hY.aemeasurable (by fun_prop)]
    simp_rw [sub_zero, max_eq_left (hn _), zero_add, he]
  have hle := (h Y).trans hb
  rw [he, le_inv_mul_iff₀ h0] at hle
  simpa [smul_apply, ENNReal.ofReal_mul h0.le] using ENNReal.ofReal_le_ofReal hle

end TauCeti.Finance
