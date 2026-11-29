/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.MeasureTheory.VectorMeasure.ExtendOfTrim

/-!
# The Radon–Nikodým property passes to sub-σ-algebras

Let `m ≤ m0` be a sub-σ-algebra and `μ` a measure on `m0`. If a real Banach space `X` has the
Radon–Nikodým property with respect to `μ`, then it has the Radon–Nikodým property with respect to
the trimmed measure `μ.trim hm`, provided that `μ.trim hm` is σ-finite; this holds in particular
for every finite measure `μ`. This stability is an ingredient of the separable determination of
the Radon–Nikodým property.

For a finite measure, let `ν` be an `X`-valued vector measure on `m` of finite variation with
`|ν| ≪ μ.trim hm`. Its extension `ν' A = ∫ μ[𝟙_A | m] dν` to `m0`
(`MeasureTheory.VectorMeasure.extendOfTrim`) has finite variation, satisfies `|ν'| ≪ μ` and
agrees with `ν` on `m`-measurable sets. If `ν' = μ.withDensityᵥ f`, then the conditional
expectation `μ[f | m]` is an `m`-measurable density of `ν` with respect to `μ.trim hm`.

The σ-finite case reduces to the finite one: an `m`-measurable positive weight `w` with finite
integral makes `μ.withDensity w` a finite measure equivalent to `μ` whose trim is equivalent to
`μ.trim hm`. Equivalent σ-finite measures carry the same Radon–Nikodým property.

## Main declarations

* `TauCeti.HasRNPWith.trim`: the Radon–Nikodým property with respect to `μ` gives the
  Radon–Nikodým property with respect to `μ.trim hm` when the latter is σ-finite.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Lemma 1.3.17.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {S X : Type*} {m m0 : MeasurableSpace S} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {μ : Measure[m0] S}

/-- **The Radon–Nikodým property passes to sub-σ-algebras of a finite measure space.** -/
private theorem HasRNPWith.trim_of_isFiniteMeasure [CompleteSpace X] [IsFiniteMeasure μ]
    (hm : m ≤ m0) (h : HasRNPWith X μ) : @HasRNPWith S m X _ _ (μ.trim hm) := by
  refine (@hasRNPWith_def S m X _ _ (μ.trim hm)).2 fun ν _ hac => ?_
  obtain ⟨f, hf, hfν⟩ := h.exists_density (ν.extendOfTrim hac)
    (VectorMeasure.variation_extendOfTrim_absolutelyContinuous ν hac)
  have hfi : Integrable (μ[f | m]) (μ.trim hm) :=
    integrable_condExp.trim hm stronglyMeasurable_condExp
  refine ⟨μ[f | m], hfi, ?_⟩
  ext B hB
  rw [← VectorMeasure.extendOfTrim_measurableSet_eq ν hac hB, hfν,
    withDensityᵥ_apply hf (hm B hB), withDensityᵥ_apply hfi hB, ← setIntegral_condExp hm hf hB,
    setIntegral_trim hm stronglyMeasurable_condExp hB]

/-- **The Radon–Nikodým property passes to sub-σ-algebras.** If a real Banach space `X` has the
Radon–Nikodým property with respect to `μ`, it has the Radon–Nikodým property with respect to the
trim of `μ` to a sub-σ-algebra `m`, provided that this trim is σ-finite. This is the case for
every finite measure `μ`. -/
theorem HasRNPWith.trim [CompleteSpace X] (h : HasRNPWith X μ) (hm : m ≤ m0)
    [SigmaFinite (μ.trim hm)] : @HasRNPWith S m X _ _ (μ.trim hm) := by
  have : SigmaFinite μ := SigmaFinite.of_trim hm
  -- A positive `m`-measurable weight of finite integral gives an equivalent finite measure.
  obtain ⟨w, hw_pos, hw_meas, hw_int⟩ :=
    @exists_pos_lintegral_lt_of_sigmaFinite S m (μ.trim hm) _ 1 one_ne_zero
  have hwm : Measurable[m] fun x => (w x : ℝ≥0∞) := hw_meas.coe_nnreal_ennreal
  have hw0 : ∀ x, (w x : ℝ≥0∞) ≠ 0 := fun x => ENNReal.coe_ne_zero.2 (hw_pos x).ne'
  have : IsFiniteMeasure (μ.withDensity fun x => (w x : ℝ≥0∞)) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← lintegral_trim hm hwm]
    exact hw_int.trans ENNReal.one_lt_top⟩
  have : IsFiniteMeasure ((μ.trim hm).withDensity fun x => (w x : ℝ≥0∞)) := by
    rw [← trim_withDensity hm hwm]
    infer_instance
  have h' : HasRNPWith X (μ.withDensity fun x => (w x : ℝ≥0∞)) :=
    (hasRNPWith_congr_ac (withDensity_absolutelyContinuous' (hwm.mono hm le_rfl).aemeasurable
      (ae_of_all _ hw0)) (withDensity_absolutelyContinuous _ _)).1 h
  have h'' := HasRNPWith.trim_of_isFiniteMeasure hm h'
  rw [trim_withDensity hm hwm] at h''
  exact (@hasRNPWith_congr_ac S m X _ _ _ _ _ _ (withDensity_absolutelyContinuous _ _)
    (withDensity_absolutelyContinuous' hwm.aemeasurable (ae_of_all _ hw0))).1 h''

end TauCeti
