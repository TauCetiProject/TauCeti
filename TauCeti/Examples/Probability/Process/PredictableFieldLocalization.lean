/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Predictable.EnergyLocalization
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.HasLaw
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# A predictable field that has finite mean energy only after localization

Let `Y` be a random variable known at the time `0` and let `0 < ν A < ∞`, for instance `ν A = 1`.
The field `Y 1_{(0, 1] × A}` has energy `Y² (T ∧ 1) ν(A)` on `(0, T] × E`, which is finite. If `Y`
has the standard Cauchy law, the mean energy is infinite for every `T > 0`, so an integral defined
by an `L²` isometry does not reach this field. The field stopped along a localizing sequence has
finite mean energy.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.2.D.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Examples.PredictableFieldLocalization

variable {E Ω : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {ν : Measure E} {A : Set E} {Y : Ω → ℝ}

/-- The field `Y 1_{(0, 1] × A}` is predictable if `Y` is known at the time `0`. -/
theorem isPredictableField_mul_indicator (hY : Measurable[ℱ 0] Y) (hA : MeasurableSet A) :
    IsPredictableField ℱ fun s y ω ↦ Y ω * (Ioc (0 : ℝ≥0) 1 ×ˢ A).indicator 1 (s, y) :=
  (IsPredictableField.of_measurable_zero hY).mul
    (.of_measurable (f := fun s y ↦ (Ioc (0 : ℝ≥0) 1 ×ˢ A).indicator 1 (s, y))
      (measurable_one.indicator (measurableSet_Ioc.prod hA)))

/-- The energy of `Y 1_{(0, 1] × A}` on `(0, T] × E` is `Y² (T ∧ 1) ν(A)`. -/
theorem fieldEnergy_mul_indicator [SFinite ν] (hA : MeasurableSet A) (T : ℝ≥0) (ω : Ω) :
    ν.fieldEnergy (fun s y ω ↦ Y ω * (Ioc (0 : ℝ≥0) 1 ×ˢ A).indicator 1 (s, y)) T ω =
      ‖Y ω‖ₑ ^ 2 * ((min T 1 : ℝ≥0) * ν A) := by
  have h (z : ℝ≥0 × E) : ‖Y ω * (Ioc (0 : ℝ≥0) 1 ×ˢ A).indicator 1 (z.1, z.2)‖ₑ ^ 2 =
      (Ioc (0 : ℝ≥0) 1 ×ˢ A).indicator (fun _ ↦ ‖Y ω‖ₑ ^ 2) z := by
    by_cases hz : z ∈ Ioc (0 : ℝ≥0) 1 ×ˢ A <;> simp [hz]
  simp only [Measure.fieldEnergy_def, h]
  rw [lintegral_indicator_const (measurableSet_Ioc.prod hA), Measure.prod_prod,
    Probability.timeMeasure_Ioc, NNReal.coe_zero, sub_zero, ENNReal.ofReal_coe_nnreal, min_comm]

/-- If `Y` has the standard Cauchy law and `ν A ≠ 0`, the mean energy of `Y 1_{(0, 1] × A}` is
infinite at every positive horizon. -/
theorem lintegral_fieldEnergy_mul_indicator_eq_top [SFinite ν] {P : Measure Ω}
    (hY : HasLaw Y (cauchyMeasure 0 1) P) (hA : MeasurableSet A) (hνA : ν A ≠ 0) {T : ℝ≥0}
    (hT : 0 < T) :
    ∫⁻ ω, ν.fieldEnergy
      (fun s y ω ↦ Y ω * (Ioc (0 : ℝ≥0) 1 ×ˢ A).indicator 1 (s, y)) T ω ∂P = ∞ := by
  have hY₂ : ∫⁻ ω, ‖Y ω‖ₑ ^ 2 ∂P = ∞ := by
    by_contra h
    have hYm : AEStronglyMeasurable Y P := hY.aemeasurable.aestronglyMeasurable
    have hm : MemLp Y 2 P :=
      hYm.memLp_two_iff_lintegral_enorm_sq_lt_top.2 (lt_top_iff_ne_top.2 h)
    have := hY.isProbabilityMeasure
    exact hY.not_integrable_cauchyMeasure one_ne_zero (hm.integrable one_le_two)
  simp only [fieldEnergy_mul_indicator hA]
  rw [lintegral_mul_const'' _ (hY.aemeasurable.eNorm.pow_const 2), hY₂, ENNReal.top_mul]
  exact mul_ne_zero (by exact_mod_cast (lt_min hT one_pos).ne') hνA

/-- If `Y` is known at the time `0` and `ν A` is finite, the field `Y 1_{(0, 1] × A}` stopped along
some localizing sequence has finite mean energy at every horizon, whatever the law of `Y`. The set
`A` need not be measurable. -/
theorem exists_isLocalizingSequence_lintegral_fieldEnergy_lt_top {P : Measure Ω}
    [IsFiniteMeasure P] (hY : Measurable[ℱ 0] Y) (hνA : ν A ≠ ∞) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence ℱ τ P ∧ ∀ n T, ∫⁻ ω, ν.fieldEnergy
      (fun s y ω ↦ if (s : WithTop ℝ≥0) ≤ τ n ω then
        Y ω * (Ioc (0 : ℝ≥0) 1 ×ˢ A).indicator 1 (s, y) else 0) T ω ∂P < ∞ := by
  -- a measurable set `B` containing `A` with the same measure gives a predictable field
  obtain ⟨B, hAB, hB, hνB⟩ := exists_measurable_superset ν A
  have hfin (T : ℝ≥0) (ω : Ω) : ν.fieldEnergy
      (fun s y ω ↦ Y ω * (Ioc (0 : ℝ≥0) 1 ×ˢ B).indicator 1 (s, y)) T ω < ∞ := by
    by_cases hν : SFinite ν
    · rw [fieldEnergy_mul_indicator hB, hνB]
      finiteness
    · simp [Measure.fieldEnergy_of_not_sfinite hν]
  obtain ⟨τ, hτ, hτfin⟩ := (isPredictableField_mul_indicator hY hB)
    |>.ae_fieldEnergy_lt_top_iff_exists_isLocalizingSequence (P := P)
    |>.1 fun T ↦ .of_forall (hfin T)
  -- its energy bounds the energy of the field of `A`
  refine ⟨τ, hτ, fun n T ↦ (lintegral_mono fun ω ↦ ?_).trans_lt (hτfin n T)⟩
  simp only [Measure.fieldEnergy_def]
  refine lintegral_mono fun z ↦ ?_
  dsimp only
  split_ifs
  · by_cases hz : z ∈ Ioc (0 : ℝ≥0) 1 ×ˢ A
    · simp [hz, prod_mono_right hAB hz]
    · simp [hz]
  · exact le_rfl

end TauCeti.Examples.PredictableFieldLocalization
