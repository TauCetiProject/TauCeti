/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic
import TauCeti.MeasureTheory.VectorMeasure.ExtendOfTrim

/-!
# The Radon–Nikodým property passes to sub-σ-algebras

Let `m ≤ m0` be a sub-σ-algebra and `μ` a measure on `m0`. If a real normed space `X` has the
Radon–Nikodým property with respect to `μ`, then it has the Radon–Nikodým property with respect to
the trimmed measure `μ.trim hm`, provided that `μ.trim hm` is σ-finite; this holds in particular
for every finite measure `μ`. This stability is an ingredient of the separable determination of
the Radon–Nikodým property.

For a finite measure and a Banach space `X`, let `ν` be an `X`-valued vector measure on `m` of
finite variation with `|ν| ≪ μ.trim hm`. The vector measure `ν' A = ∫ μ[𝟙_A | m] dν` on `m0`
(`MeasureTheory.VectorMeasure.ofCondExpIndicator`), defined for `m0`-measurable `A`, has finite
variation, satisfies `|ν'| ≪ μ` and agrees with `ν` on `m`-measurable sets. If
`ν' = μ.withDensityᵥ f`, then the conditional expectation `μ[f | m]` is an `m`-measurable density
of `ν` with respect to `μ.trim hm`. If `X` is not complete, every integral valued in `X` is `0`,
so the Radon–Nikodým property with respect to a finite measure forces the measure to be `0`.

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

/-- In an incomplete space, the Radon–Nikodým property with respect to a finite measure forces
the measure to be `0`: every integral valued in `X` is `0`, so for `x ≠ 0` the vector measure
`A ↦ μ(A) • x` has a density only if `μ univ = 0`. -/
private theorem HasRNPWith.eq_zero_of_not_completeSpace [IsFiniteMeasure μ] (h : HasRNPWith X μ)
    (hX : ¬CompleteSpace X) : μ = 0 := by
  obtain ⟨x, hx⟩ : ∃ x : X, x ≠ 0 := by
    by_contra! H
    have : Subsingleton X := ⟨fun a b => by rw [H a, H b]⟩
    exact hX inferInstance
  let V := VectorMeasure.mapRangeL ((ContinuousLinearMap.id ℝ ℝ).smulRight x) μ.toSignedMeasure
  obtain ⟨f, hf, hV⟩ := h.exists_density V
    ((VectorMeasure.variation_mapRangeL_absolutelyContinuous _ _).trans
      (by rw [Measure.variation_toSignedMeasure]))
  have huniv := congrArg (fun v : VectorMeasure S X => v univ) hV
  simp only [V, VectorMeasure.mapRangeL_apply, withDensityᵥ_apply hf MeasurableSet.univ,
    integral_of_not_completeSpace hX, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,
    smul_eq_zero, hx, or_false] at huniv
  exact Measure.measure_univ_eq_zero.1 ((measureReal_eq_zero_iff (measure_ne_top μ univ)).1 huniv)

/-- **The Radon–Nikodým property passes to sub-σ-algebras of a finite measure space.** -/
private theorem HasRNPWith.trim_of_isFiniteMeasure [IsFiniteMeasure μ] (hm : m ≤ m0)
    (h : HasRNPWith X μ) : @HasRNPWith S m X _ _ (μ.trim hm) := by
  refine (@hasRNPWith_def S m X _ _ (μ.trim hm)).2 fun ν _ hac => ?_
  by_cases hX : CompleteSpace X
  swap
  · -- In an incomplete space `μ = 0`, so `ν = 0` has the density `0`.
    obtain rfl := h.eq_zero_of_not_completeSpace hX
    rw [zero_trim, Measure.absolutelyContinuous_zero_iff, VectorMeasure.variation_eq_zero] at hac
    exact ⟨0, integrable_zero _ _ _, by rw [hac, withDensityᵥ_zero]⟩
  obtain ⟨f, hf, hfν⟩ := h.exists_density (ν.ofCondExpIndicator hac)
    (VectorMeasure.variation_ofCondExpIndicator_absolutelyContinuous ν hac)
  have hfi : Integrable (μ[f | m]) (μ.trim hm) :=
    integrable_condExp.trim hm stronglyMeasurable_condExp
  refine ⟨μ[f | m], hfi, ?_⟩
  ext B hB
  calc ν B = ν.ofCondExpIndicator hac B :=
        (VectorMeasure.ofCondExpIndicator_measurableSet_eq ν hac hB).symm
    _ = ∫ x in B, f x ∂μ := by rw [hfν, withDensityᵥ_apply hf (hm B hB)]
    _ = ∫ x in B, μ[f | m] x ∂μ := (setIntegral_condExp hm hf hB).symm
    _ = ∫ x in B, μ[f | m] x ∂μ.trim hm := setIntegral_trim hm stronglyMeasurable_condExp hB
    _ = (μ.trim hm).withDensityᵥ (μ[f | m]) B := (withDensityᵥ_apply hfi hB).symm

/-- **The Radon–Nikodým property passes to sub-σ-algebras.** If a real normed space `X` has the
Radon–Nikodým property with respect to `μ`, it has the Radon–Nikodým property with respect to the
trim of `μ` to a sub-σ-algebra `m`, provided that this trim is σ-finite. This is the case for
every finite measure `μ`. -/
theorem HasRNPWith.trim (h : HasRNPWith X μ) (hm : m ≤ m0) [SigmaFinite (μ.trim hm)] :
    @HasRNPWith S m X _ _ (μ.trim hm) := by
  have : SigmaFinite μ := SigmaFinite.of_trim hm
  -- A positive `m`-measurable weight of finite integral gives an equivalent finite measure.
  obtain ⟨w, hw_pos, hw_meas, hw_int⟩ :=
    @exists_pos_lintegral_lt_of_sigmaFinite S m (μ.trim hm) _ 1 one_ne_zero
  have hwm : Measurable[m] fun x => (w x : ℝ≥0∞) := hw_meas.coe_nnreal_ennreal
  have hw0 : ∀ x, (w x : ℝ≥0∞) ≠ 0 := fun x => ENNReal.coe_ne_zero.2 (hw_pos x).ne'
  set μw := μ.withDensity fun x => (w x : ℝ≥0∞)
  have : IsFiniteMeasure μw := isFiniteMeasure_withDensity <| by
    rw [← lintegral_trim hm hwm]
    exact (hw_int.trans ENNReal.one_lt_top).ne
  have hμw : μ ≪ μw :=
    withDensity_absolutelyContinuous' (hwm.mono hm le_rfl).aemeasurable (ae_of_all _ hw0)
  have hwμ : μw ≪ μ := withDensity_absolutelyContinuous _ _
  exact (@hasRNPWith_congr_ac S m X _ _ _ _ _ _ (hwμ.trim hm) (hμw.trim hm)).1
    (((hasRNPWith_congr_ac hμw hwμ).1 h).trim_of_isFiniteMeasure hm)

end TauCeti
