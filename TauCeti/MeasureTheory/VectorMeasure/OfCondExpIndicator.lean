/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.VectorMeasure.AddContent
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Indicator
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import TauCeti.MeasureTheory.VectorMeasure.AddContent
import TauCeti.MeasureTheory.VectorMeasure.Variation.Basic

/-!
# The vector measure `A ↦ ∫ μ[𝟙_A | m] dν` of a vector measure on a sub-σ-algebra

Let `m ≤ m0` be a sub-σ-algebra, `μ` a finite measure on `m0`, and `ν` an `X`-valued vector
measure on `m` of finite variation with `|ν| ≪ μ.trim hm`. The set function that sends an
`m0`-measurable set `A` to

`∫ μ[𝟙_A | m] dν`

and every other set to `0` integrates the conditional expectation of the indicator of `A`
against `ν`. Writing `h = d|ν| / d(μ.trim hm)`, the pull-out property of conditional expectation
gives `‖∫ μ[𝟙_A | m] dν‖ ≤ ∫_A h dμ` for `m0`-measurable `A`. Hence the set function is a
countably additive vector measure `ν.ofCondExpIndicator hac` on `m0`
(`VectorMeasure.of_additive_of_le_measure`). Its variation is at most `μ.withDensity h`, so it is
finite and absolutely continuous with respect to `μ`.

If `X` is complete, `ν.ofCondExpIndicator hac` agrees with `ν` on `m`-measurable sets, so it
extends `ν` to `m0`: its trim to `m` is `ν`. Its variation is then exactly `μ.withDensity h`, since
the variation of the trim, `|ν|`, is at most the trim of the variation and has the same total
mass as `μ.withDensity h`. If `X` is not complete, every integral valued in `X` is `0`, and so is
`ν.ofCondExpIndicator hac`.

The construction, including the variation bound via `variation_le_of_forall_eNorm_le`, follows the
conditional-expectation extension built inline in the proof of Mathlib's
`VectorMeasure.exists_extension_of_isSetSemiring_of_le_measure`
(`Mathlib/MeasureTheory/VectorMeasure/AddContent.lean`). It is also the key step of the proof of
HvNVW, Lemma 1.3.17.

## Main declarations

* `MeasureTheory.VectorMeasure.ofCondExpIndicator`: the vector measure `A ↦ ∫ μ[𝟙_A | m] dν` on
  `m0`.
* `MeasureTheory.VectorMeasure.ofCondExpIndicator_apply`: its value `∫ μ[𝟙_A | m] dν` on an
  `m0`-measurable set `A`.
* `MeasureTheory.VectorMeasure.trim_ofCondExpIndicator`: for complete `X`, its trim to `m` is `ν`.
* `MeasureTheory.VectorMeasure.ofCondExpIndicator_measurableSet_eq`: for complete `X`, it agrees
  with `ν` on `m`-measurable sets.
* `MeasureTheory.VectorMeasure.ofCondExpIndicator_eq_zero_of_not_completeSpace`: for incomplete
  `X`, it is `0`.
* `MeasureTheory.VectorMeasure.variation_ofCondExpIndicator_le`: its variation is at most
  `μ.withDensity h`.
* `MeasureTheory.VectorMeasure.variation_ofCondExpIndicator_eq`: for complete `X`, its variation
  is `μ.withDensity h`.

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

open scoped Classical in
/-- The set function sending an `m0`-measurable set `A` to `∫ μ[𝟙_A | m] dν`, and every other
set to `0`. -/
private noncomputable def condExpIndicatorSetFun (ν : @VectorMeasure S m X _ _)
    (μ : Measure[m0] S) (A : Set S) : X :=
  if MeasurableSet A then ∫ᵛ x, μ[A.indicator (1 : S → ℝ) | m] x ∂• ν else 0

private theorem condExpIndicatorSetFun_of_measurableSet (ν : @VectorMeasure S m X _ _)
    {A : Set S} (hA : MeasurableSet A) :
    condExpIndicatorSetFun ν μ A = ∫ᵛ x, μ[A.indicator (1 : S → ℝ) | m] x ∂• ν := by
  simp [condExpIndicatorSetFun, hA]

private theorem condExpIndicatorSetFun_of_not_measurableSet (ν : @VectorMeasure S m X _ _)
    {A : Set S} (hA : ¬MeasurableSet A) : condExpIndicatorSetFun ν μ A = 0 := by
  simp [condExpIndicatorSetFun, hA]

/-- The set function is dominated by the measure `μ.withDensity (d|ν| / d(μ.trim hm))`. -/
private theorem eNorm_condExpIndicatorSetFun_le [IsFiniteMeasure μ]
    {ν : @VectorMeasure S m X _ _} [IsFiniteMeasure ν.variation] (hac : ν.variation ≪ μ.trim hm)
    (A : Set S) :
    ‖condExpIndicatorSetFun ν μ A‖ₑ ≤ μ.withDensity (ν.variation.rnDeriv (μ.trim hm)) A := by
  by_cases hA : MeasurableSet A
  swap
  · simp [condExpIndicatorSetFun_of_not_measurableSet ν hA]
  calc ‖condExpIndicatorSetFun ν μ A‖ₑ
      = ‖∫ᵛ x, μ[A.indicator (1 : S → ℝ) | m] x ∂• ν‖ₑ := by
        rw [condExpIndicatorSetFun_of_measurableSet ν hA]
    _ ≤ ∫⁻ x, ‖μ[A.indicator (1 : S → ℝ) | m] x‖ₑ ∂ν.variation := by
        grw [eNorm_integral_le_lintegral_eNorm, ContinuousLinearMap.opENorm_lsmul_le, one_mul]
    _ = μ.withDensity (ν.variation.rnDeriv (μ.trim hm)) A := by
        rw [hac.lintegral_eNorm_condExp_indicator hA (measure_ne_top μ A),
          withDensity_apply _ hA]

/-- The set function is additive on disjoint measurable sets. -/
private theorem condExpIndicatorSetFun_union [IsFiniteMeasure μ] {ν : @VectorMeasure S m X _ _}
    [IsFiniteMeasure ν.variation] (hac : ν.variation ≪ μ.trim hm)
    {A B : Set S} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) :
    condExpIndicatorSetFun ν μ (A ∪ B) =
      condExpIndicatorSetFun ν μ A + condExpIndicatorSetFun ν μ B := by
  have hiA : Integrable (A.indicator (1 : S → ℝ)) μ := (integrable_const 1).indicator hA
  have hiB : Integrable (B.indicator (1 : S → ℝ)) μ := (integrable_const 1).indicator hB
  have hsum : μ[(A ∪ B).indicator (1 : S → ℝ) | m] =ᵐ[ν.variation]
      μ[A.indicator (1 : S → ℝ) | m] + μ[B.indicator (1 : S → ℝ) | m] := by
    refine hac.ae_eq (StronglyMeasurable.ae_eq_trim_of_stronglyMeasurable hm
      stronglyMeasurable_condExp (stronglyMeasurable_condExp.add stronglyMeasurable_condExp) ?_)
    rw [indicator_union_of_disjoint hAB]
    exact condExp_add hiA hiB m
  simp only [condExpIndicatorSetFun_of_measurableSet ν, hA, hB, hA.union hB]
  exact (VectorMeasure.integral_congr_ae hsum).trans (VectorMeasure.integral_add
    (hac.integrable_condExp_indicator A) (hac.integrable_condExp_indicator B))

/-- **The vector measure `A ↦ ∫ μ[𝟙_A | m] dν`.** Let `μ` be a finite measure on `m0` and `ν` a
vector measure on a sub-σ-algebra `m ≤ m0` of finite variation with `|ν| ≪ μ.trim hm`. The set
function sending an `m0`-measurable set `A` to `∫ μ[𝟙_A | m] dν`, and every other set to `0`, is a
vector measure on `m0`. When `X` is complete it extends `ν` (`trim_ofCondExpIndicator`); when `X`
is not complete it is `0`. -/
noncomputable def ofCondExpIndicator [IsFiniteMeasure μ] (ν : @VectorMeasure S m X _ _)
    [IsFiniteMeasure ν.variation] (hac : ν.variation ≪ μ.trim hm) : VectorMeasure S X :=
  of_additive_of_le_measure (condExpIndicatorSetFun ν μ) (eNorm_condExpIndicatorSetFun_le hac)
    (fun _ _ hA hB hAB => condExpIndicatorSetFun_union hac hA hB hAB)
    (fun _ hA => condExpIndicatorSetFun_of_not_measurableSet ν hA)

variable [IsFiniteMeasure μ] (ν : @VectorMeasure S m X _ _) [IsFiniteMeasure ν.variation]
  (hac : ν.variation ≪ μ.trim hm)

private theorem coe_ofCondExpIndicator :
    ⇑(ν.ofCondExpIndicator hac) = condExpIndicatorSetFun ν μ :=
  coe_of_additive_of_le_measure _ _ _ _

/-- On an `m0`-measurable set `A`, the vector measure takes the value `∫ μ[𝟙_A | m] dν`. -/
theorem ofCondExpIndicator_apply {A : Set S} (hA : MeasurableSet A) :
    ν.ofCondExpIndicator hac A = ∫ᵛ x, μ[A.indicator (1 : S → ℝ) | m] x ∂• ν := by
  rw [coe_ofCondExpIndicator, condExpIndicatorSetFun_of_measurableSet ν hA]

/-- If `X` is complete, then on an `m`-measurable set the vector measure takes the value of `ν`. -/
@[simp]
theorem ofCondExpIndicator_measurableSet_eq [CompleteSpace X] {B : Set S}
    (hB : MeasurableSet[m] B) : ν.ofCondExpIndicator hac B = ν B := by
  have hB0 : MeasurableSet B := hm B hB
  rw [ofCondExpIndicator_apply ν hac hB0, condExp_of_stronglyMeasurable hm
    (f := B.indicator (1 : S → ℝ)) (stronglyMeasurable_const.indicator hB)
    ((integrable_const 1).indicator hB0)]
  have h1 := VectorMeasure.integral_indicator_const (B := ContinuousLinearMap.lsmul ℝ ℝ)
    (μ := ν) (1 : ℝ) hB
  simp only [ContinuousLinearMap.lsmul_apply, one_smul] at h1
  exact h1

/-- If `X` is complete, the trim of the vector measure to `m` is `ν`: it extends `ν` to `m0`. -/
@[simp]
theorem trim_ofCondExpIndicator [CompleteSpace X] : (ν.ofCondExpIndicator hac).trim hm = ν := by
  ext B hB
  rw [trim_measurableSet_eq hm hB, ofCondExpIndicator_measurableSet_eq ν hac hB]

/-- If `X` is not complete, every integral valued in `X` is `0`, and so is the vector measure. -/
@[simp]
theorem ofCondExpIndicator_eq_zero_of_not_completeSpace (hX : ¬CompleteSpace X) :
    ν.ofCondExpIndicator hac = 0 := by
  ext A hA
  rw [ofCondExpIndicator_apply ν hac hA, integral_of_not_completeSpace hX, zero_apply]

/-- The variation of the vector measure is at most `μ.withDensity (d|ν| / d(μ.trim hm))`. -/
theorem variation_ofCondExpIndicator_le :
    (ν.ofCondExpIndicator hac).variation ≤ μ.withDensity (ν.variation.rnDeriv (μ.trim hm)) :=
  variation_le_of_forall_eNorm_le fun A _ => by
    rw [coe_ofCondExpIndicator]
    exact eNorm_condExpIndicatorSetFun_le hac A

/-- The vector measure has finite variation. -/
instance isFiniteMeasure_variation_ofCondExpIndicator :
    IsFiniteMeasure (ν.ofCondExpIndicator hac).variation :=
  isFiniteMeasure_of_le _ (variation_ofCondExpIndicator_le ν hac)

/-- The variation of the vector measure is absolutely continuous with respect to `μ`. -/
theorem variation_ofCondExpIndicator_absolutelyContinuous :
    (ν.ofCondExpIndicator hac).variation ≪ μ :=
  (Measure.absolutelyContinuous_of_le (variation_ofCondExpIndicator_le ν hac)).trans
    (withDensity_absolutelyContinuous _ _)

/-- If `X` is complete, the variation of the vector measure is
`μ.withDensity (d|ν| / d(μ.trim hm))`: it is at most this finite measure, and its total mass is at
least that of `|ν|`, the variation of its trim to `m`, which is the total mass of this measure. -/
theorem variation_ofCondExpIndicator_eq [CompleteSpace X] :
    (ν.ofCondExpIndicator hac).variation = μ.withDensity (ν.variation.rnDeriv (μ.trim hm)) := by
  set h := ν.variation.rnDeriv (μ.trim hm)
  refine Measure.eq_of_le_of_measure_univ_eq (variation_ofCondExpIndicator_le ν hac)
    (le_antisymm (variation_ofCondExpIndicator_le ν hac univ) ?_)
  calc μ.withDensity h univ
      = ∫⁻ x, h x ∂μ := by rw [withDensity_apply _ .univ, Measure.restrict_univ]
    _ = ∫⁻ x, h x ∂μ.trim hm := (lintegral_trim hm (Measure.measurable_rnDeriv _ _)).symm
    _ = ν.variation univ := by rw [← setLIntegral_univ, Measure.setLIntegral_rnDeriv hac]
    _ = ((ν.ofCondExpIndicator hac).trim hm).variation univ := by rw [trim_ofCondExpIndicator]
    _ ≤ (ν.ofCondExpIndicator hac).variation.trim hm univ := variation_trim_le _ hm univ
    _ = (ν.ofCondExpIndicator hac).variation univ := MeasureTheory.trim_measurableSet_eq hm .univ

end MeasureTheory.VectorMeasure
