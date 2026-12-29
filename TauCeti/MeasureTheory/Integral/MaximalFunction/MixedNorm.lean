/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction.FeffermanStein
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Fefferman–Stein with an infinite sequence exponent

The pointwise supremum of the centred maximal functions is bounded by the maximal function
of the pointwise supremum of the extended norms. Thus at sequence exponent infinity the
scalar maximal inequality suffices, with no loss in the constant.

* `MeasureTheory.Measure.eLpNorm_iSup_maximalFunction_le` covers arbitrary families.
* `MeasureTheory.Measure.eLpNorm_count_maximalFunction_le` covers `1 < r ≤ ∞` for
  countable families by taking the inner `Lʳ` seminorm against counting measure. This lets
  estimates for sequences of frequency blocks include the supremum case directly.

## References

* C. Fefferman and E. M. Stein, *Some maximal inequalities*, Amer. J. Math. **93** (1971),
  107–115, Theorem 1.
-/

public section

namespace MeasureTheory.Measure

open Module TauCeti
open scoped ENNReal

variable {E F κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] {p r : ℝ≥0∞}

/-- The `Lᵖ(ℓ^∞)` maximal inequality with the scalar constant. Only the supremum of the
extended norms needs to be almost everywhere measurable. -/
theorem eLpNorm_iSup_maximalFunction_le [ENorm F] (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : κ → E → F} (hf : AEMeasurable (fun x => ⨆ i, ‖f i x‖ₑ) μ)
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    eLpNorm (fun x => ⨆ i, maximalFunction μ (f i) x) p μ ≤
      maximalFunctionConst (finrank ℝ E) p.toReal ^ (1 / p.toReal) *
        eLpNorm (fun x => ⨆ i, ‖f i x‖ₑ) p μ := by
  have hm :=
    (lowerSemicontinuous_iSup fun i => lowerSemicontinuous_maximalFunction μ (f i)).measurable
  refine le_trans (eLpNorm_mono_eNorm hm.aestronglyMeasurable ?_)
    (eLpNorm_maximalFunction_le μ (f := fun x => ⨆ i, ‖f i x‖ₑ) (by simpa using hf) hp hp_top)
  intro x
  simp only [eNorm_eq_self]
  refine iSup_le fun i => maximalFunction_mono_ae (.of_forall fun y => ?_)
  rw [eNorm_eq_self]
  exact le_iSup (fun j => ‖f j y‖ₑ) i

/-- **Fefferman–Stein maximal inequality** on `Lᵖ(ℓʳ)` for `1 < p < ∞` and `1 < r ≤ ∞`.
The constant depends only on dimension and the two exponents. At `r = ∞` it is the diagonal
constant, which reduces to the scalar one by `vectorMaximalFunctionConst_self`. -/
theorem eLpNorm_count_maximalFunction_le [Countable κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ]
    [TopologicalSpace F] [ENorm F] (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : κ → E → F} (hf : ∀ i, AEMeasurable (fun x => ‖f i x‖ₑ) μ)
    (hp : 1 < p) (hp_top : p ≠ ∞) (hr : 1 < r) :
    eLpNorm (fun x => eLpNorm (fun i => maximalFunction μ (f i) x) r count) p μ ≤
      vectorMaximalFunctionConst (finrank ℝ E) p.toReal (if r = ∞ then p else r).toReal ^
        (1 / p.toReal) * eLpNorm (fun x => eLpNorm (fun i => f i x) r count) p μ := by
  -- On a countable discrete domain both families are strongly measurable, even if
  -- the extended norm on F is discontinuous.
  have hnorm (x : E) : eLpNorm (fun i => f i x) r count =
      eLpNorm (fun i => ‖f i x‖ₑ) r count :=
    eLpNorm_congr_eNorm_ae .of_discrete .of_discrete (.of_forall fun _ => by simp)
  simp_rw [hnorm]
  rcases eq_or_ne r ∞ with rfl | hr_top
  · simpa only [eLpNorm_count_top, eNorm_eq_self, ite_true, vectorMaximalFunctionConst_self]
      using eLpNorm_iSup_maximalFunction_le μ (f := f) (AEMeasurable.iSup hf) hp hp_top
  · have hr' : 1 < r.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hr_top).2 hr
    simpa only [ite_eq_right hr_top, eLpNorm_count_eq_tsum (zero_lt_one.trans hr).ne' hr_top,
      eNorm_eq_self, one_div]
      using eLpNorm_tsum_maximalFunction_rpow_rpow_inv_le μ hf hp hp_top hr'

end MeasureTheory.Measure
