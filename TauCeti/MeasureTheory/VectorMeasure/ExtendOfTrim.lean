/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.VectorMeasure.AddContent
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Indicator

/-!
# Extending a vector measure from a sub-σ-algebra

Let `m ≤ m0` be a sub-σ-algebra, `μ` a finite measure on `m0`, and `ν` an `X`-valued vector
measure on `m` of finite variation with `|ν| ≪ μ.trim hm`. Then

`ν' A = ∫ μ[𝟙_A | m] dν`

defines a vector measure on `m0`, integrating the conditional expectation of the indicator of `A`
against `ν`. Writing `h = d|ν| / d(μ.trim hm)`, the pull-out property of conditional expectation
gives `‖ν' A‖ ≤ ∫_A h dμ`. Hence `ν'` is countably additive
(`VectorMeasure.of_additive_of_le_measure`), its variation is at most `μ.withDensity h`, so it is
finite and absolutely continuous with respect to `μ`. If `X` is complete, `ν'` agrees with `ν` on
`m`-measurable sets.

The construction, including the variation bound via `variation_le_of_forall_eNorm_le`, follows the
conditional-expectation extension built inline in the proof of Mathlib's
`VectorMeasure.exists_extension_of_isSetSemiring_of_le_measure`
(`Mathlib/MeasureTheory/VectorMeasure/AddContent.lean`). It is also the key step of the proof of
HvNVW, Lemma 1.3.17.

## Main declarations

* `MeasureTheory.VectorMeasure.extendOfTrim`: the extension `ν'` of `ν` to `m0`.
* `MeasureTheory.VectorMeasure.extendOfTrim_apply`: `ν' A = ∫ μ[𝟙_A | m] dν` for measurable `A`.
* `MeasureTheory.VectorMeasure.extendOfTrim_measurableSet_eq`: `ν'` agrees with `ν` on `m`.
* `MeasureTheory.VectorMeasure.variation_extendOfTrim_le`: `|ν'| ≤ μ.withDensity h`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  proof of Lemma 1.3.17.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory.VectorMeasure

variable {S X : Type*} {m m0 : MeasurableSpace S} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {μ : Measure[m0] S} {hm : m ≤ m0}

omit [NormedSpace ℝ X] in
private theorem integrable_variationDensity (ν : @VectorMeasure S m X _ _)
    [IsFiniteMeasure ν.variation] :
    Integrable (fun x => (ν.variation.rnDeriv (μ.trim hm) x).toReal) μ :=
  integrable_of_integrable_trim hm Measure.integrable_toReal_rnDeriv

omit [NormedSpace ℝ X] in
private theorem integrable_condExp_indicator {ν : @VectorMeasure S m X _ _}
    [IsFiniteMeasure ν.variation] (hac : ν.variation ≪ μ.trim hm) (A : Set S) :
    Integrable (μ[A.indicator (1 : S → ℝ) | m]) ν.variation :=
  hac.integrable_condExp_of_ae_norm_le (R := 1) (ae_of_all _ fun x => by
    by_cases hx : x ∈ A <;> simp [hx])

open scoped Classical in
/-- The set function `A ↦ ∫ μ[𝟙_A | m] dν` on `m0`, extending `ν` from `m`. -/
private noncomputable def extendSetFun (ν : @VectorMeasure S m X _ _) (μ : Measure[m0] S)
    (A : Set S) : X :=
  if MeasurableSet A then ∫ᵛ x, μ[A.indicator (1 : S → ℝ) | m] x ∂• ν else 0

private theorem extendSetFun_of_measurableSet (ν : @VectorMeasure S m X _ _) {A : Set S}
    (hA : MeasurableSet A) :
    extendSetFun ν μ A = ∫ᵛ x, μ[A.indicator (1 : S → ℝ) | m] x ∂• ν := by
  simp [extendSetFun, hA]

private theorem extendSetFun_of_not_measurableSet (ν : @VectorMeasure S m X _ _) {A : Set S}
    (hA : ¬MeasurableSet A) : extendSetFun ν μ A = 0 := by
  simp [extendSetFun, hA]

/-- The extended set function is dominated by the measure `μ.withDensity (d|ν| / d(μ.trim hm))`. -/
private theorem eNorm_extendSetFun_le [IsFiniteMeasure μ] {ν : @VectorMeasure S m X _ _}
    [IsFiniteMeasure ν.variation] (hac : ν.variation ≪ μ.trim hm) (A : Set S) :
    ‖extendSetFun ν μ A‖ₑ ≤
      μ.withDensity (fun x => ENNReal.ofReal (ν.variation.rnDeriv (μ.trim hm) x).toReal) A := by
  by_cases hA : MeasurableSet A
  swap
  · simp [extendSetFun_of_not_measurableSet ν hA]
  have hh0 : 0 ≤ᵐ[μ] fun x => (ν.variation.rnDeriv (μ.trim hm) x).toReal :=
    ae_of_all _ fun _ => ENNReal.toReal_nonneg
  rw [withDensity_apply _ hA, ← ofReal_integral_eq_lintegral_ofReal
    (integrable_variationDensity ν).integrableOn (ae_restrict_of_ae hh0),
    ← hac.integral_norm_condExp_indicator hA (measure_ne_top μ A),
    extendSetFun_of_measurableSet ν hA, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((VectorMeasure.norm_integral_le_integral_norm).trans ?_)
  exact mul_le_of_le_one_left (integral_nonneg fun _ => norm_nonneg _)
    ContinuousLinearMap.opNorm_lsmul_le

/-- The extended set function is additive on disjoint measurable sets. -/
private theorem extendSetFun_union [IsFiniteMeasure μ] {ν : @VectorMeasure S m X _ _}
    [IsFiniteMeasure ν.variation] (hac : ν.variation ≪ μ.trim hm)
    {A B : Set S} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) :
    extendSetFun ν μ (A ∪ B) = extendSetFun ν μ A + extendSetFun ν μ B := by
  have hiA : Integrable (A.indicator (1 : S → ℝ)) μ := (integrable_const 1).indicator hA
  have hiB : Integrable (B.indicator (1 : S → ℝ)) μ := (integrable_const 1).indicator hB
  have hsum : μ[(A ∪ B).indicator (1 : S → ℝ) | m] =ᵐ[ν.variation]
      μ[A.indicator (1 : S → ℝ) | m] + μ[B.indicator (1 : S → ℝ) | m] := by
    refine hac.ae_eq (StronglyMeasurable.ae_eq_trim_of_stronglyMeasurable hm
      stronglyMeasurable_condExp (stronglyMeasurable_condExp.add stronglyMeasurable_condExp) ?_)
    rw [indicator_union_of_disjoint hAB]
    exact condExp_add hiA hiB m
  rw [extendSetFun_of_measurableSet ν (hA.union hB), extendSetFun_of_measurableSet ν hA,
    extendSetFun_of_measurableSet ν hB, VectorMeasure.integral_congr_ae hsum,
    VectorMeasure.integral_add (integrable_condExp_indicator hac A)
      (integrable_condExp_indicator hac B)]

/-- **Extension of a vector measure from a sub-σ-algebra.** Let `μ` be a finite measure on `m0`
and `ν` a vector measure on a sub-σ-algebra `m ≤ m0` of finite variation with
`|ν| ≪ μ.trim hm`. Then `A ↦ ∫ μ[𝟙_A | m] dν` is a vector measure on `m0`; it agrees with `ν` on
`m`-measurable sets when `X` is complete (`extendOfTrim_measurableSet_eq`). -/
noncomputable def extendOfTrim [IsFiniteMeasure μ] (ν : @VectorMeasure S m X _ _)
    [IsFiniteMeasure ν.variation] (hac : ν.variation ≪ μ.trim hm) : VectorMeasure S X :=
  have := isFiniteMeasure_withDensity_ofReal (integrable_variationDensity (μ := μ) ν).2
  of_additive_of_le_measure (extendSetFun ν μ) (eNorm_extendSetFun_le hac)
    (fun _ _ hA hB hAB => extendSetFun_union hac hA hB hAB)
    (fun _ hA => extendSetFun_of_not_measurableSet ν hA)

variable [IsFiniteMeasure μ] (ν : @VectorMeasure S m X _ _) [IsFiniteMeasure ν.variation]
  (hac : ν.variation ≪ μ.trim hm)

/-- On a measurable set `A`, the extension is `∫ μ[𝟙_A | m] dν`. -/
theorem extendOfTrim_apply {A : Set S} (hA : MeasurableSet A) :
    ν.extendOfTrim hac A = ∫ᵛ x, μ[A.indicator (1 : S → ℝ) | m] x ∂• ν :=
  extendSetFun_of_measurableSet ν hA

/-- On an `m`-measurable set, the extension takes the value of `ν`. -/
@[simp]
theorem extendOfTrim_measurableSet_eq [CompleteSpace X] {B : Set S} (hB : MeasurableSet[m] B) :
    ν.extendOfTrim hac B = ν B := by
  have hB0 : MeasurableSet B := hm B hB
  rw [extendOfTrim_apply ν hac hB0, condExp_of_stronglyMeasurable hm
    (f := B.indicator (1 : S → ℝ)) (stronglyMeasurable_const.indicator hB)
    ((integrable_const 1).indicator hB0)]
  have h1 := VectorMeasure.integral_indicator_const (B := ContinuousLinearMap.lsmul ℝ ℝ)
    (μ := ν) (1 : ℝ) hB
  simp only [ContinuousLinearMap.lsmul_apply, one_smul] at h1
  exact h1

private theorem variation_extendOfTrim_le_ofReal :
    (ν.extendOfTrim hac).variation ≤
      μ.withDensity (fun x => ENNReal.ofReal (ν.variation.rnDeriv (μ.trim hm) x).toReal) :=
  variation_le_of_forall_eNorm_le fun A _ => eNorm_extendSetFun_le hac A

/-- The variation of the extension is at most `μ.withDensity (d|ν| / d(μ.trim hm))`. -/
theorem variation_extendOfTrim_le :
    (ν.extendOfTrim hac).variation ≤ μ.withDensity (ν.variation.rnDeriv (μ.trim hm)) := by
  refine (variation_extendOfTrim_le_ofReal ν hac).trans (le_of_eq (withDensity_congr_ae ?_))
  filter_upwards [ae_of_ae_trim hm (Measure.rnDeriv_lt_top ν.variation (μ.trim hm))] with x hx
  exact ENNReal.ofReal_toReal hx.ne

/-- The extension has finite variation. -/
instance isFiniteMeasure_variation_extendOfTrim :
    IsFiniteMeasure (ν.extendOfTrim hac).variation :=
  have := isFiniteMeasure_withDensity_ofReal (integrable_variationDensity (μ := μ) ν).2
  isFiniteMeasure_of_le _ (variation_extendOfTrim_le_ofReal ν hac)

/-- The variation of the extension is absolutely continuous with respect to `μ`. -/
theorem variation_extendOfTrim_absolutelyContinuous : (ν.extendOfTrim hac).variation ≪ μ :=
  (Measure.absolutelyContinuous_of_le (variation_extendOfTrim_le ν hac)).trans
    (withDensity_absolutelyContinuous _ _)

end MeasureTheory.VectorMeasure
