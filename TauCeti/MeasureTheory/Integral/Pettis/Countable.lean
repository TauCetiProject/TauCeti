/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.MeasureTheory.Integral.Pettis.VectorMeasure
import Mathlib.Analysis.PSeries
import TauCeti.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Pettis vector measures on countable spaces and an infinite total variation

On a countable measurable space with measurable singletons every set is a countable disjoint union
of points, so the vector measure `m = TauCeti.pettisVectorMeasure f μ hf` of Pettis set integrals
of a Pettis integrable function `f` is determined by its values on points,
`m {i} = μ {i} • f i` (`TauCeti.pettisVectorMeasure_apply_singleton`). Its variation is then the
measure with density `‖f‖`, `|m| = μ.withDensity ‖f‖ₑ`, so `m` has finite total variation exactly
when `f` is Bochner integrable.

In infinite dimensions Pettis integrability is strictly weaker. An unconditionally summable
function `f` with values in a Banach space is Pettis integrable for counting measure: its scalar
tests are summable, hence absolutely summable, and its set integral over `A` is the subseries
`∑_{i ∈ A} f i`. For an orthonormal family `(eᵢ)` in a Hilbert space and square-summable
coefficients `(cᵢ)` the orthogonal series `∑ cᵢ eᵢ` is unconditionally summable, so
`i ↦ cᵢ eᵢ` is Pettis integrable for counting measure. It is Bochner integrable only when
`∑ |cᵢ| < ∞`. For `cₙ = (n + 1)⁻¹` on `ℕ`, the Pettis vector measure in `ℓ²(ℕ)` therefore has
infinite total variation.

## Main results

* `TauCeti.variation_pettisVectorMeasure_eq_withDensity`: on a countable space the variation of
  the Pettis vector measure is the measure with density `‖f‖ₑ`.
* `TauCeti.variation_pettisVectorMeasure_univ_lt_top_iff`: on a countable space the Pettis vector
  measure has finite total variation exactly when `f` is Bochner integrable.
* `Summable.pettisIntegrable_count`: an unconditionally summable function with values in a Banach
  space is Pettis integrable for counting measure.
* `Orthonormal.pettisIntegrable_smul_count`: an orthonormal series with square-summable
  coefficients is Pettis integrable for counting measure.
* `TauCeti.exists_pettisIntegrable_variation_pettisVectorMeasure_univ_eq_top`: a Pettis integrable
  function on `ℕ` with values in `ℓ²(ℕ)` whose Pettis vector measure has infinite total variation.

## References

* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys 15, American
  Mathematical Society, 1977, Chapter I, §1 (variation), and Chapter II, §3 (Pettis integrals).
* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces*, Vol. I,
  Springer, 2016, Definition 1.2.35.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal lp

namespace TauCeti

section Countable

variable {𝕜 ι X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [MeasurableSpace ι] [MeasurableSingletonClass ι] {μ : Measure ι} {f : ι → X}
  {hf : PettisIntegrable 𝕜 f μ}

/-- On a countable space with measurable singletons, the variation of the Pettis vector measure of
`f` is the measure with density `‖f‖ₑ`. -/
theorem variation_pettisVectorMeasure_eq_withDensity [Countable ι] :
    (pettisVectorMeasure f μ hf).variation = μ.withDensity fun i ↦ ‖f i‖ₑ :=
  Measure.ext_of_singleton fun i ↦ by
    rw [VectorMeasure.variation_apply_singleton, eNorm_pettisVectorMeasure_apply_singleton,
      withDensity_apply _ (measurableSet_singleton i), lintegral_singleton]

/-- On a countable space with measurable singletons, the Pettis vector measure of `f` has finite
total variation if and only if `f` is Bochner integrable. -/
theorem variation_pettisVectorMeasure_univ_lt_top_iff [Countable ι] :
    (pettisVectorMeasure f μ hf).variation univ < ∞ ↔ Integrable f μ := by
  rw [variation_pettisVectorMeasure_eq_withDensity, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  exact ⟨fun h ↦ ⟨StronglyMeasurable.of_discrete.aestronglyMeasurable, h⟩,
    fun h ↦ h.hasFiniteIntegral⟩

end Countable

end TauCeti

section Summable

variable {𝕜 ι X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [MeasurableSpace ι] [MeasurableSingletonClass ι] {f : ι → X}

/-- An unconditionally summable function with values in a Banach space is Pettis integrable for
counting measure. Its scalar tests are summable in `𝕜`, hence absolutely summable, and its set
integral over a measurable set `A` is the subseries `∑' i, A.indicator f i`. -/
theorem Summable.pettisIntegrable_count (hf : Summable f) :
    TauCeti.PettisIntegrable 𝕜 f Measure.count := by
  have hw : TauCeti.WeaklyIntegrable 𝕜 f Measure.count := TauCeti.weaklyIntegrable_iff.2 fun x' ↦
    integrable_count_iff.2 (summable_norm_iff.2 (x'.summable hf))
  refine TauCeti.pettisIntegrable_iff.2 ⟨hw, fun A hA ↦ ⟨∑' i, A.indicator f i, fun x' ↦ ?_⟩⟩
  rw [x'.map_tsum (hf.indicator A), ← integral_indicator hA,
    integral_count_eq_tsum ((hw.integrable_apply x').indicator hA)]
  exact tsum_congr fun i ↦ (congrFun (A.indicator_comp_of_zero (map_zero x')) i).symm

end Summable

section Orthonormal

variable {𝕜 ι E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [MeasurableSpace ι] [MeasurableSingletonClass ι] {e : ι → E} {c : ι → 𝕜}

/-- An orthonormal series `i ↦ cᵢ eᵢ` in a Hilbert space with square-summable coefficients is
Pettis integrable for counting measure. -/
theorem Orthonormal.pettisIntegrable_smul_count (he : Orthonormal 𝕜 e)
    (hc : Summable fun i ↦ ‖c i‖ ^ 2) :
    TauCeti.PettisIntegrable 𝕜 (fun i ↦ c i • e i) Measure.count := by
  refine Summable.pettisIntegrable_count ?_
  simpa using (he.orthogonalFamily.summable_iff_norm_sq_summable c).2 hc

end Orthonormal

namespace TauCeti

/-- The total variation of a Pettis vector measure can be infinite: the function
`n ↦ (n + 1)⁻¹ eₙ` from `ℕ` to `ℓ²(ℕ, 𝕜)`, with `eₙ` the standard orthonormal basis, is Pettis
integrable for counting measure, but its Pettis vector measure has infinite total variation. By
`TauCeti.variation_pettisVectorMeasure_univ_lt_top_iff` this function is not Bochner integrable. -/
theorem exists_pettisIntegrable_variation_pettisVectorMeasure_univ_eq_top (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (f : ℕ → ℓ²(ℕ, 𝕜)) (hf : PettisIntegrable 𝕜 f Measure.count),
      (pettisVectorMeasure f Measure.count hf).variation univ = ∞ := by
  set e := (default : HilbertBasis ℕ 𝕜 ℓ²(ℕ, 𝕜))
  have hnorm (n : ℕ) : ‖((n : 𝕜) + 1)⁻¹‖ = 1 / ((n + 1 : ℕ) : ℝ) := by
    rw [norm_inv, ← Nat.cast_succ, RCLike.norm_natCast, one_div]
  have hc : Summable fun n : ℕ ↦ ‖((n : 𝕜) + 1)⁻¹‖ ^ 2 := by
    simpa [hnorm, div_pow] using
      (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  refine ⟨_, e.orthonormal.pettisIntegrable_smul_count hc, ?_⟩
  rw [← not_lt_top_iff, variation_pettisVectorMeasure_univ_lt_top_iff, integrable_count_iff]
  simpa [norm_smul, e.orthonormal.1, hnorm] using
    mt (summable_nat_add_iff 1).1 Real.not_summable_one_div_natCast

end TauCeti
