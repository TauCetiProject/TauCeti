/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
public import TauCeti.MeasureTheory.Integral.Pettis.VectorMeasure
import Mathlib.Analysis.PSeries

/-!
# Pettis vector measures on countable spaces and an infinite total variation

On a countable measurable space with measurable singletons every set is a countable disjoint union
of points, so the vector measure `m = TauCeti.pettisVectorMeasure f μ hf` of Pettis set integrals
of a Pettis integrable function `f` is determined by its values on points,
`m {i} = μ {i} • f i`. Its variation is then the measure with density `‖f‖`,
`|m| = μ.withDensity ‖f‖ₑ`, so `m` has finite total variation exactly when `f` is Bochner
integrable.

In infinite dimensions Pettis integrability is strictly weaker. For an orthonormal family `(eᵢ)`
in a Hilbert space and square-summable coefficients `(cᵢ)`, the function `i ↦ cᵢ eᵢ` is Pettis
integrable for counting measure: its scalar tests `i ↦ cᵢ ⟪y, eᵢ⟫` are summable by Bessel's
inequality, and its set integrals are the unconditionally convergent orthogonal series
`∑_{i ∈ A} cᵢ eᵢ`. It is Bochner integrable only when `∑ |cᵢ| < ∞`. For `cₙ = (n + 1)⁻¹` on `ℕ`,
the Pettis vector measure in `ℓ²(ℕ)` therefore has infinite total variation.

## Main results

* `TauCeti.pettisVectorMeasure_apply_singleton`: the value of the Pettis vector measure on a point.
* `TauCeti.variation_pettisVectorMeasure_eq_withDensity`: on a countable space the variation of
  the Pettis vector measure is the measure with density `‖f‖ₑ`.
* `TauCeti.variation_pettisVectorMeasure_univ_lt_top_iff`: on a countable space the Pettis vector
  measure has finite total variation exactly when `f` is Bochner integrable.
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
open scoped ENNReal InnerProductSpace lp

namespace TauCeti

section Countable

variable {𝕜 ι X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [MeasurableSpace ι] [MeasurableSingletonClass ι] {μ : Measure ι} {f : ι → X}
  {hf : PettisIntegrable 𝕜 f μ}

/-- The value of the Pettis vector measure on a point `i` is `μ {i} • f i`. -/
@[simp]
theorem pettisVectorMeasure_apply_singleton (i : ι) :
    pettisVectorMeasure f μ hf {i} = (μ.real {i} : 𝕜) • f i :=
  (measurableSet_singleton i).pettisVectorMeasure_apply_eq_iff.2 fun x' ↦ by
    rw [integral_singleton, map_smul, RCLike.real_smul_eq_coe_mul, smul_eq_mul]

/-- The norm of the value of the Pettis vector measure on a point `i` is `‖f i‖ μ {i}`. If
`μ {i} = ∞` then `f i = 0`, since every scalar test of `f` is integrable on `{i}`. -/
theorem eNorm_pettisVectorMeasure_apply_singleton (i : ι) :
    ‖pettisVectorMeasure f μ hf {i}‖ₑ = ‖f i‖ₑ * μ {i} := by
  by_cases hμ : μ {i} = ∞
  · have hfi : f i = 0 := SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := 𝕜) fun x' ↦ by
      have h := (hf.weaklyIntegrable.integrable_apply x').integrableOn (s := {i})
      rw [integrableOn_singleton_iff] at h
      simpa [hμ] using h
    simp [pettisVectorMeasure_apply_singleton, hfi]
  · rw [pettisVectorMeasure_apply_singleton, eNorm_smul, mul_comm]
    congr 1
    rw [← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg measureReal_nonneg, measureReal_def,
      ENNReal.ofReal_toReal hμ]

/-- On a countable space with measurable singletons, the variation of the Pettis vector measure of
`f` is the measure with density `‖f‖ₑ`. -/
theorem variation_pettisVectorMeasure_eq_withDensity [Countable ι] :
    (pettisVectorMeasure f μ hf).variation = μ.withDensity fun i ↦ ‖f i‖ₑ := by
  have hsingle (i : ι) : (μ.withDensity fun i ↦ ‖f i‖ₑ) {i} = ‖f i‖ₑ * μ {i} := by
    rw [withDensity_apply _ (measurableSet_singleton i), lintegral_singleton]
  refine Measure.ext_of_singleton fun i ↦ le_antisymm ?_ ?_
  · refine VectorMeasure.variation_apply_le_of_forall_eNorm_le (measurableSet_singleton i)
      fun E _ hE ↦ ?_
    rcases subset_singleton_iff_eq.1 hE with rfl | rfl
    · simp
    · rw [hsingle, eNorm_pettisVectorMeasure_apply_singleton (hf := hf)]
  · rw [hsingle, ← eNorm_pettisVectorMeasure_apply_singleton (hf := hf)]
    exact VectorMeasure.eNorm_measure_le_variation _ _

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

section Orthonormal

variable {𝕜 ι E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [MeasurableSpace ι] [MeasurableSingletonClass ι] {e : ι → E} {c : ι → 𝕜}

/-- An orthonormal series `i ↦ cᵢ eᵢ` is Bochner integrable for counting measure if and only if
its coefficients are absolutely summable. -/
theorem Orthonormal.integrable_smul_count_iff (he : Orthonormal 𝕜 e) :
    Integrable (fun i ↦ c i • e i) Measure.count ↔ Summable fun i ↦ ‖c i‖ := by
  simp [integrable_count_iff, norm_smul, he.1]

variable [CompleteSpace E] [Countable ι]

/-- An orthonormal series `i ↦ cᵢ eᵢ` in a Hilbert space with square-summable coefficients is
Pettis integrable for counting measure: its scalar tests are summable by Bessel's inequality, and
its set integral over `A` is the orthogonal series `∑_{i ∈ A} cᵢ eᵢ`. -/
theorem Orthonormal.pettisIntegrable_smul_count (he : Orthonormal 𝕜 e)
    (hc : Summable fun i ↦ ‖c i‖ ^ 2) :
    TauCeti.PettisIntegrable 𝕜 (fun i ↦ c i • e i) Measure.count := by
  have hw : TauCeti.WeaklyIntegrable 𝕜 (fun i ↦ c i • e i) Measure.count :=
    TauCeti.weaklyIntegrable_iff.2 fun x' ↦ by
      set y := (InnerProductSpace.toDual 𝕜 E).symm x'
      have hb := (hc.add (he.inner_products_summable y)).div_const 2
      refine integrable_count_iff.2 (hb.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ ?_)
      rw [← InnerProductSpace.toDual_symm_apply, inner_smul_right, norm_mul, norm_inner_symm]
      nlinarith [two_mul_le_add_sq ‖c i‖ ‖⟪e i, y⟫_𝕜‖]
  refine TauCeti.pettisIntegrable_iff.2 ⟨hw, fun A hA ↦ ⟨∑' i, A.indicator c i • e i, fun x' ↦ ?_⟩⟩
  have hs : Summable fun i ↦ A.indicator c i • e i := by
    simpa using (he.orthogonalFamily.summable_iff_norm_sq_summable (A.indicator c)).2 <|
      (hc.indicator A).congr fun i ↦ by by_cases hi : i ∈ A <;> simp [hi]
  rw [x'.map_tsum hs, ← integral_indicator hA,
    integral_countable ((hw.integrable_apply x').indicator hA)]
  refine tsum_congr fun i ↦ ?_
  by_cases hi : i ∈ A <;> simp [hi]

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
  rw [← not_lt_top_iff, variation_pettisVectorMeasure_univ_lt_top_iff,
    e.orthonormal.integrable_smul_count_iff]
  simpa [hnorm] using mt (summable_nat_add_iff 1).1 Real.not_summable_one_div_natCast

end TauCeti
