/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Difference.Lp.Synthesis
public import TauCeti.Probability.Martingale.TypeCotype.Matrix
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map
public import TauCeti.Analysis.Normed.Interpolation.Bochner

/-!
# Complex interpolation of martingale synthesis

On a finite discrete probability space, the synthesis operator sends a sequence `(uⱼ)` to
`E₀ u₀ + ∑ⱼ (Eⱼ₊₁ - Eⱼ) uⱼ₊₁`. A martingale type bound with constant `C` at the diagonal
exponent bounds this operator by `2 C`, uniformly in the horizon.

This file constructs synthesis on the sum of two Bochner spaces and interpolates its endpoint
bounds by the complex method. The input couples use the product of the sample measure with
counting measure on the finite time index. The endpoint and sum-space formulas identify the
interpolated operator with the same synthesis matrix. This is the operator used to recover
terminal values from martingale differences when interpolating martingale type.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Section 3.5 and Proposition 2.4.17.
* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Springer, 1976,
  Theorem 4.1.2.
-/

public noncomputable section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace TauCeti

section TypeBound

-- `MartingaleTypeBound` quantifies over finite sample spaces in `Type`.
variable {K : Type} [Fintype K] {mK : MeasurableSpace K} [DiscreteMeasurableSpace K]
  {ν : Measure K} {F : Filtration ℕ mK} {n : ℕ}

/-- A diagonal martingale type bound controls finite synthesis by twice its constant. -/
theorem MartingaleTypeBound.norm_condDiffSynthesisLp_le {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    [IsProbabilityMeasure ν] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {C : ℝ≥0} (h : MartingaleTypeBound E p.toReal p.toReal C)
    (u : Lp E p (ν.prod (Measure.count : Measure (Fin (n + 1))))) :
    ‖condDiffSynthesisLp (𝕜 := 𝕜) ν F n p u‖ ≤ 2 * C * ‖u‖ := by
  have havg := ae_setAverage_singleton_eq (ν.prod (Measure.count : Measure (Fin (n + 1))))
    (u : K × Fin (n + 1) → E)
  have hs := h.eLpNorm_sum_diffCoeff_smul_le (ν := ν) (F := F)
    (by simpa using ENNReal.toReal_mono hp (show 1 ≤ p from Fact.out)) n
    (fun z : K × Fin (n + 1) ↦ ⨍ a in {z}, u a ∂(ν.prod (Measure.count : Measure (Fin (n + 1)))))
  rw [ENNReal.ofReal_toReal hp, eLpNorm_congr_ae havg,
    ← eLpNorm_congr_ae (coeFn_condDiffSynthesisLp (𝕜 := 𝕜) ν F n p u)] at hs
  have ht := ENNReal.toReal_mono (by finiteness) hs
  simpa [Lp.norm_def] using ht

end TypeBound

namespace CompatibleCouple

variable {K : Type*} [Fintype K] {mK : MeasurableSpace K} [DiscreteMeasurableSpace K]

section Bochner

variable {𝕜 X₀ X₁ V : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedSpace ℝ X₀]
  [IsScalarTower ℝ 𝕜 X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedSpace ℝ X₁]
  [IsScalarTower ℝ 𝕜 X₁] [CompleteSpace X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  (C : CompatibleCouple 𝕜 X₀ X₁ V) (ν : Measure K) [IsFiniteMeasure ν]
  (F : Filtration ℕ mK) (n : ℕ) (p₀ p₁ : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]

/-- Finite synthesis restricted to the upper endpoint of a Bochner couple. -/
def upperCondDiffSynthesisLp :
    bochnerUpperEndpoint 𝕜 X₁ p₁ (ν.prod (Measure.count : Measure (Fin (n + 1)))) →L[𝕜]
      bochnerUpperEndpoint 𝕜 X₁ p₁ ν :=
  ((condDiffSynthesisLp (𝕜 := 𝕜) ν F n p₁).comp
    (bochnerUpperEndpoint 𝕜 X₁ p₁
      (ν.prod (Measure.count : Measure (Fin (n + 1))))).subtypeL).codRestrict _
      fun _ ↦ by simp

/-- The upper-endpoint synthesis has the usual underlying Lᵖ class. -/
@[simp]
theorem coe_upperCondDiffSynthesisLp (u : bochnerUpperEndpoint 𝕜 X₁ p₁
    (ν.prod (Measure.count : Measure (Fin (n + 1))))) :
    (upperCondDiffSynthesisLp (𝕜 := 𝕜) (X₁ := X₁) ν F n p₁ u : Lp X₁ p₁ ν) =
      condDiffSynthesisLp (𝕜 := 𝕜) ν F n p₁
        (u : Lp X₁ p₁ (ν.prod (Measure.count : Measure (Fin (n + 1))))) :=
  (rfl)

/-- Synthesis on the sum of the input Bochner couple, expressed using singleton averages
and indicators in the sum of the output couple. -/
def bochnerCondDiffSynthesis :
    (C.bochnerCouple p₀ p₁ (ν.prod (Measure.count : Measure (Fin (n + 1))))).SumSpace →L[𝕜]
      (C.bochnerCouple p₀ p₁ ν).SumSpace :=
  ∑ x, (C.bochnerIndicator p₀ p₁ (measurableSet_singleton x) (measure_ne_top ν _)).comp
    (∑ z : K × Fin (n + 1), (algebraMap ℝ 𝕜 (diffCoeff ν F z.2 x z.1)) •
      C.bochnerSetAverage p₀ p₁
        (measure_ne_top (ν.prod (Measure.count : Measure (Fin (n + 1)))) {z}))

/-- On the first endpoint, synthesis on the sum agrees with synthesis on Lᵖ. -/
@[simp]
theorem bochnerCondDiffSynthesis_fstToSum (u : Lp X₀ p₀
    (ν.prod (Measure.count : Measure (Fin (n + 1))))) :
    C.bochnerCondDiffSynthesis ν F n p₀ p₁
      ((C.bochnerCouple p₀ p₁ (ν.prod (Measure.count : Measure (Fin (n + 1))))).fstToSum u) =
      (C.bochnerCouple p₀ p₁ ν).fstToSum (condDiffSynthesisLp (𝕜 := 𝕜) ν F n p₀ u) := by
  simp only [bochnerCondDiffSynthesis, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.comp_apply, bochnerSetAverage_fstToSum]
  simp only [← map_smul, ← map_sum, bochnerIndicator_fstToSum]
  rw [condDiffSynthesisLp_apply]
  simp only [algebraMap_smul]

/-- On the second endpoint, synthesis on the sum agrees with synthesis on the upper
Bochner endpoint. -/
@[simp]
theorem bochnerCondDiffSynthesis_sndToSum (u : bochnerUpperEndpoint 𝕜 X₁ p₁
    (ν.prod (Measure.count : Measure (Fin (n + 1))))) :
    C.bochnerCondDiffSynthesis ν F n p₀ p₁
      ((C.bochnerCouple p₀ p₁ (ν.prod (Measure.count : Measure (Fin (n + 1))))).sndToSum u) =
      (C.bochnerCouple p₀ p₁ ν).sndToSum
        (upperCondDiffSynthesisLp (𝕜 := 𝕜) (X₁ := X₁) ν F n p₁ u) := by
  simp only [bochnerCondDiffSynthesis, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.comp_apply, bochnerSetAverage_sndToSum]
  simp only [← map_smul, ← map_sum, bochnerIndicator_sndToSum]
  congr 1
  apply Subtype.ext
  rw [coe_upperCondDiffSynthesisLp, condDiffSynthesisLp_apply]
  simp only [Submodule.coe_sum, coe_bochnerUpperIndicatorL_apply, algebraMap_smul]

/-- The endpoint synthesis maps agree on the intersection of the Bochner couple. -/
theorem fstToSum_condDiffSynthesisLp_interFst
    (u : (C.bochnerCouple p₀ p₁
      (ν.prod (Measure.count : Measure (Fin (n + 1))))).inter) :
    (C.bochnerCouple p₀ p₁ ν).fstToSum
        (condDiffSynthesisLp (𝕜 := 𝕜) ν F n p₀
          ((C.bochnerCouple p₀ p₁ (ν.prod (Measure.count : Measure (Fin (n + 1))))).interFst u)) =
      (C.bochnerCouple p₀ p₁ ν).sndToSum
        (upperCondDiffSynthesisLp (𝕜 := 𝕜) (X₁ := X₁) ν F n p₁
          ((C.bochnerCouple p₀ p₁
            (ν.prod (Measure.count : Measure (Fin (n + 1))))).interSnd u)) := by
  rw [← C.bochnerCondDiffSynthesis_fstToSum ν F n p₀ p₁,
    ← C.bochnerCondDiffSynthesis_sndToSum ν F n p₀ p₁,
    (C.bochnerCouple p₀ p₁ (ν.prod (Measure.count : Measure (Fin (n + 1))))).fstToSum_interFst]

/-- Synthesis on the sum is the map induced by the two endpoint synthesis maps. -/
theorem bochnerCondDiffSynthesis_eq_sumLift :
    C.bochnerCondDiffSynthesis ν F n p₀ p₁ =
      (C.bochnerCouple p₀ p₁ (ν.prod (Measure.count : Measure (Fin (n + 1))))).sumLift
        ((C.bochnerCouple p₀ p₁ ν).fstToSum.comp
          (condDiffSynthesisLp (𝕜 := 𝕜) ν F n p₀))
        ((C.bochnerCouple p₀ p₁ ν).sndToSum.comp
          (upperCondDiffSynthesisLp (𝕜 := 𝕜) (X₁ := X₁) ν F n p₁))
        (C.fstToSum_condDiffSynthesisLp_interFst ν F n p₀ p₁) :=
  (C.bochnerCouple p₀ p₁ (ν.prod (Measure.count : Measure (Fin (n + 1))))).sumLift_unique _ _ _
    (ContinuousLinearMap.ext (C.bochnerCondDiffSynthesis_fstToSum ν F n p₀ p₁))
    (ContinuousLinearMap.ext (C.bochnerCondDiffSynthesis_sndToSum ν F n p₀ p₁))

end Bochner

section Interpolation

variable {X₀ X₁ V : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  (C : CompatibleCouple ℂ X₀ X₁ V) (ν : Measure K) [IsFiniteMeasure ν]
  (F : Filtration ℕ mK) (n : ℕ) (p₀ p₁ : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]

/-- Synthesis between the complex interpolation spaces of two Bochner couples, with
counting measure on the finite input time index. -/
def complexMethodCondDiffSynthesis (θ : ℝ) :
    (C.bochnerCouple p₀ p₁ (ν.prod (Measure.count : Measure (Fin (n + 1))))).ComplexMethodSpace θ
      →L[ℂ] (C.bochnerCouple p₀ p₁ ν).ComplexMethodSpace θ :=
  ComplexMethodSpace.map θ (condDiffSynthesisLp (𝕜 := ℂ) ν F n p₀)
    (upperCondDiffSynthesisLp (𝕜 := ℂ) (X₁ := X₁) ν F n p₁)
    (C.fstToSum_condDiffSynthesisLp_interFst ν F n p₀ p₁)

/-- Interpolated synthesis lies over synthesis on the sum spaces. -/
@[simp]
theorem toSum_complexMethodCondDiffSynthesis (θ : ℝ)
    (u : (C.bochnerCouple p₀ p₁
      (ν.prod (Measure.count : Measure (Fin (n + 1))))).ComplexMethodSpace θ) :
    ComplexMethodSpace.toSum (C.complexMethodCondDiffSynthesis ν F n p₀ p₁ θ u) =
      C.bochnerCondDiffSynthesis ν F n p₀ p₁ (ComplexMethodSpace.toSum u) := by
  rw [complexMethodCondDiffSynthesis, ComplexMethodSpace.toSum_map,
    C.bochnerCondDiffSynthesis_eq_sumLift]

/-- At parameter zero, interpolated synthesis agrees with the first endpoint operator. -/
@[simp]
theorem toFst_complexMethodCondDiffSynthesis
    (u : (C.bochnerCouple p₀ p₁
      (ν.prod (Measure.count : Measure (Fin (n + 1))))).ComplexMethodSpace 0) :
    ComplexMethodSpace.toFst (C.complexMethodCondDiffSynthesis ν F n p₀ p₁ 0 u) =
      condDiffSynthesisLp (𝕜 := ℂ) ν F n p₀ (ComplexMethodSpace.toFst u) := by
  simp [complexMethodCondDiffSynthesis]

/-- At parameter one, interpolated synthesis agrees with the second endpoint operator. -/
@[simp]
theorem toSnd_complexMethodCondDiffSynthesis
    (u : (C.bochnerCouple p₀ p₁
      (ν.prod (Measure.count : Measure (Fin (n + 1))))).ComplexMethodSpace 1) :
    ComplexMethodSpace.toSnd (C.complexMethodCondDiffSynthesis ν F n p₀ p₁ 1 u) =
      upperCondDiffSynthesisLp (𝕜 := ℂ) (X₁ := X₁) ν F n p₁
        (ComplexMethodSpace.toSnd u) := by
  simp [complexMethodCondDiffSynthesis]

end Interpolation

end CompatibleCouple

namespace CompatibleCouple

-- `MartingaleTypeBound` quantifies over finite sample spaces in `Type`.
variable {K : Type} [Fintype K] {mK : MeasurableSpace K} [DiscreteMeasurableSpace K]
  {X₀ X₁ V : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  (C : CompatibleCouple ℂ X₀ X₁ V) (ν : Measure K) [IsProbabilityMeasure ν]
  (F : Filtration ℕ mK) (n : ℕ) (p₀ p₁ : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]

/-- Diagonal martingale type bounds at finite endpoint exponents give a bound for
interpolated synthesis by the geometric mean of twice the endpoint constants. -/
theorem norm_complexMethodCondDiffSynthesis_le {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 1) (hp₀ : p₀ ≠ ∞) (hp₁ : p₁ ≠ ∞) {C₀ C₁ : ℝ≥0}
    (h₀ : MartingaleTypeBound X₀ p₀.toReal p₀.toReal C₀)
    (h₁ : MartingaleTypeBound X₁ p₁.toReal p₁.toReal C₁)
    (u : (C.bochnerCouple p₀ p₁
      (ν.prod (Measure.count : Measure (Fin (n + 1))))).ComplexMethodSpace θ) :
    ‖C.complexMethodCondDiffSynthesis ν F n p₀ p₁ θ u‖ ≤
      (2 * (C₀ : ℝ)) ^ (1 - θ) * (2 * (C₁ : ℝ)) ^ θ * ‖u‖ := by
  exact ComplexMethodSpace.norm_map_le _ _ _ hθ (by positivity) (by positivity)
    (h₀.norm_condDiffSynthesisLp_le (𝕜 := ℂ) (ν := ν) (F := F) (n := n) hp₀)
    (fun v ↦ by
      have hv := h₁.norm_condDiffSynthesisLp_le (𝕜 := ℂ) (ν := ν) (F := F) (n := n) hp₁
        (v : Lp X₁ p₁ (ν.prod (Measure.count : Measure (Fin (n + 1)))))
      simpa only [← coe_upperCondDiffSynthesisLp, Submodule.norm_coe] using hv) u

end CompatibleCouple
end TauCeti
