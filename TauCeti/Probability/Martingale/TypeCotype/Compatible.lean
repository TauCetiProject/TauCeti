/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map
public import TauCeti.Analysis.Normed.Interpolation.Bochner
public import TauCeti.Probability.Martingale.Difference.Lp.Finite
public import TauCeti.Probability.Martingale.TypeCotype.Matrix

/-!
# Conditional differences on Bochner couples

On a finite discrete probability space, the conditional-difference operator acts compatibly
on the two endpoints of a Bochner couple, even when their exponents and Banach fibres differ.
Its output includes the initial conditional expectation and uses counting measure on the time
index. Martingale cotype bounds control the endpoint operators, so their geometric mean controls
the induced operator between complex interpolation spaces of Bochner couples.

The sum-space operator `TauCeti.CompatibleCouple.bochnerCondDiff` is assembled from singleton
averages and indicators. This makes its action independent of choices of representatives and
allows null atoms. `TauCeti.CompatibleCouple.complexMethodCondDiff` is the induced complex
interpolation operator. These operators provide the difference map used in interpolation of
martingale cotype.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §3.5, pp. 238–244, and Proposition 2.4.17.
* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Springer, 1976,
  Theorem 4.1.2.
-/

public noncomputable section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace TauCeti

section Operators

variable {K : Type*} [MeasurableSpace K] [DiscreteMeasurableSpace K] [Fintype K]
  {ν : Measure K} [IsFiniteMeasure ν] {F : Filtration ℕ ‹MeasurableSpace K›}

namespace CompatibleCouple

variable {𝕜 X₀ X₁ V : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀]
  [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁]
  [CompleteSpace X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  (C : CompatibleCouple 𝕜 X₀ X₁ V) (p₀ p₁ : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]

/-- The conditional-difference operator on the sum of a Bochner couple, including the initial
conditional expectation. The output measure is the product with counting measure on the times
`0, …, n`. -/
def bochnerCondDiff (ν : Measure K) [IsFiniteMeasure ν]
    (F : Filtration ℕ ‹MeasurableSpace K›) (n : ℕ) :
    (C.bochnerCouple p₀ p₁ ν).SumSpace →L[𝕜]
      (C.bochnerCouple p₀ p₁ (ν.prod (Measure.count : Measure (Fin (n + 1))))).SumSpace :=
  ∑ z : K × Fin (n + 1),
    (C.bochnerIndicator p₀ p₁ (measurableSet_singleton z) (measure_ne_top _ _)).comp
      (∑ y : K, diffCoeff ν F z.2 z.1 y •
        C.bochnerSetAverage p₀ p₁ (measure_ne_top ν {y}))

private def upperCondDiff (n : ℕ) :
    bochnerUpperEndpoint 𝕜 X₁ p₁ ν →L[𝕜]
      bochnerUpperEndpoint 𝕜 X₁ p₁ (ν.prod (Measure.count : Measure (Fin (n + 1)))) :=
  ((finiteCondDiffLp 𝕜 p₁ ν F n).comp
    (bochnerUpperEndpoint 𝕜 X₁ p₁ ν).subtypeL).codRestrict _ fun _ ↦ by
      rw [bochnerUpperEndpoint_eq_top_of_sigmaFinite]
      trivial

private theorem coe_upperCondDiff (n : ℕ) (u : bochnerUpperEndpoint 𝕜 X₁ p₁ ν) :
    (upperCondDiff (F := F) p₁ n u : Lp X₁ p₁ (ν.prod (Measure.count : Measure (Fin (n + 1))))) =
      finiteCondDiffLp 𝕜 p₁ ν F n (u : Lp X₁ p₁ ν) := by
  simp [upperCondDiff]

private theorem upperCondDiff_apply (n : ℕ) (u : bochnerUpperEndpoint 𝕜 X₁ p₁ ν) :
    upperCondDiff (F := F) p₁ n u = ∑ z : K × Fin (n + 1),
      bochnerUpperIndicatorL 𝕜 p₁ (measurableSet_singleton z) (measure_ne_top _ _)
        (∑ y : K, diffCoeff ν F z.2 z.1 y • ⨍ x in ({y} : Set K), (u : Lp X₁ p₁ ν) x ∂ν) := by
  apply Subtype.ext
  simp only [coe_upperCondDiff, Submodule.coe_sum,
    coe_bochnerUpperIndicatorL_apply, finiteCondDiffLp_apply]

/-- On the first endpoint, the sum-space operator is the finite conditional-difference operator
on `L^{p₀}(ν; X₀)`. -/
@[simp]
theorem bochnerCondDiff_fstToSum (n : ℕ) (u : Lp X₀ p₀ ν) :
    C.bochnerCondDiff p₀ p₁ ν F n ((C.bochnerCouple p₀ p₁ ν).fstToSum u) =
      (C.bochnerCouple p₀ p₁ (ν.prod (Measure.count : Measure (Fin (n + 1))))).fstToSum
        (finiteCondDiffLp 𝕜 p₀ ν F n u) := by
  rw [finiteCondDiffLp_apply]
  simp_rw [← indicatorConstLpL_apply (𝕜 := 𝕜) (p := p₀)]
  simp only [bochnerCondDiff, sum_apply,
    ContinuousLinearMap.comp_apply, smul_apply,
    bochnerSetAverage_fstToSum]
  simp only [map_sum, ContinuousLinearMap.map_smul_of_tower]
  simp only [bochnerIndicator_fstToSum, indicatorConstLpL_apply]

private theorem bochnerCondDiff_snd (n : ℕ) (u : bochnerUpperEndpoint 𝕜 X₁ p₁ ν) :
    C.bochnerCondDiff p₀ p₁ ν F n ((C.bochnerCouple p₀ p₁ ν).sndToSum u) =
      (C.bochnerCouple p₀ p₁ (ν.prod (Measure.count : Measure (Fin (n + 1))))).sndToSum
        (upperCondDiff (F := F) p₁ n u) := by
  simp [bochnerCondDiff, upperCondDiff_apply, map_sum,
    ContinuousLinearMap.map_smul_of_tower]

/-- On the second endpoint, the sum-space operator is represented by the finite
conditional-difference operator on `L^{p₁}(ν; X₁)`. -/
@[simp]
theorem sumSpaceEmbed_bochnerCondDiff_sndToSum (n : ℕ)
    (u : bochnerUpperEndpoint 𝕜 X₁ p₁ ν) :
    (C.bochnerCouple p₀ p₁ (ν.prod (Measure.count : Measure (Fin (n + 1))))).sumSpaceEmbed
        (C.bochnerCondDiff p₀ p₁ ν F n ((C.bochnerCouple p₀ p₁ ν).sndToSum u)) =
      L1AddLinfty.ofLp (C.sndToSum.compLp
        (finiteCondDiffLp 𝕜 p₁ ν F n (u : Lp X₁ p₁ ν))) := by
  rw [bochnerCondDiff_snd, sumSpaceEmbed_sndToSum, bochnerCouple_embed₁_apply,
    coe_upperCondDiff]

private theorem condDiff_compatible (n : ℕ) (u : (C.bochnerCouple p₀ p₁ ν).inter) :
    (C.bochnerCouple p₀ p₁ (ν.prod (Measure.count : Measure (Fin (n + 1))))).fstToSum
        (finiteCondDiffLp 𝕜 p₀ ν F n ((C.bochnerCouple p₀ p₁ ν).interFst u)) =
      (C.bochnerCouple p₀ p₁ (ν.prod (Measure.count : Measure (Fin (n + 1))))).sndToSum
        (upperCondDiff (F := F) p₁ n ((C.bochnerCouple p₀ p₁ ν).interSnd u)) := by
  rw [← C.bochnerCondDiff_fstToSum, ← C.bochnerCondDiff_snd,
    fstToSum_interFst]

end CompatibleCouple

end Operators

section CotypeBound

-- Cotype bounds are tested on finite spaces in `Type`, as in `TypeCotype.Matrix`.
variable {K : Type} [MeasurableSpace K] [DiscreteMeasurableSpace K] [Fintype K]
  {ν : Measure K} [IsProbabilityMeasure ν] {F : Filtration ℕ ‹MeasurableSpace K›}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Martingale cotype at a finite diagonal exponent bounds the finite conditional-difference
operator on `Lᵖ`, with the same constant. -/
theorem MartingaleCotypeBound.norm_finiteCondDiffLp_le {D : ℝ≥0}
    (h : MartingaleCotypeBound E p.toReal p.toReal D) (hp : p ≠ ∞) (n : ℕ) (u : Lp E p ν) :
    ‖finiteCondDiffLp 𝕜 p ν F n u‖ ≤ D * ‖u‖ := by
  have hq : 1 ≤ p.toReal := (ENNReal.dichotomy p).resolve_left hp
  have hmat := h.eLpNorm_sum_diffCoeff_smul_le (ν := ν) (F := F) hq n u
  rw [ENNReal.ofReal_toReal hp] at hmat
  have heq : finiteCondDiffLp 𝕜 p ν F n u =ᵐ[ν.prod (Measure.count : Measure (Fin (n + 1)))]
      fun z : K × Fin (n + 1) ↦ ∑ y, diffCoeff ν F z.2 z.1 y • u y := by
    refine (coeFn_finiteCondDiffLp 𝕜 p ν F n u).trans ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_sum_diffCoeff_smul_eq (ν := ν) (F := F) fun _ ↦ u)] with z hz
    exact (hz z.2).symm
  rw [← eLpNorm_congr_ae heq] at hmat
  simpa only [Lp.norm_def, ENNReal.toReal_mul, ENNReal.coe_toReal] using
    ENNReal.toReal_mono (by finiteness : (D : ℝ≥0∞) * eLpNorm u p ν ≠ ∞) hmat

end CotypeBound

section ComplexOperators

variable {K : Type*} [MeasurableSpace K] [DiscreteMeasurableSpace K] [Fintype K]
  {ν : Measure K} [IsFiniteMeasure ν] {F : Filtration ℕ ‹MeasurableSpace K›}

namespace CompatibleCouple

variable {X₀ X₁ V : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedSpace ℝ X₀] [IsScalarTower ℝ ℂ X₀]
  [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [NormedSpace ℝ X₁] [IsScalarTower ℝ ℂ X₁]
  [CompleteSpace X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  (C : CompatibleCouple ℂ X₀ X₁ V) (p₀ p₁ : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]

/-- The conditional-difference operator between complex interpolation spaces of Bochner
couples. On the sum spaces it agrees with `bochnerCondDiff`. -/
def complexMethodCondDiff (ν : Measure K) [IsFiniteMeasure ν]
    (F : Filtration ℕ ‹MeasurableSpace K›) (n : ℕ) (θ : ℝ) :
    (C.bochnerCouple p₀ p₁ ν).ComplexMethodSpace θ →L[ℂ]
      (C.bochnerCouple p₀ p₁
        (ν.prod (Measure.count : Measure (Fin (n + 1))))).ComplexMethodSpace θ :=
  ComplexMethodSpace.map θ (finiteCondDiffLp ℂ p₀ ν F n)
    (upperCondDiff (F := F) p₁ n) (C.condDiff_compatible p₀ p₁ n)

/-- The complex interpolation operator has the prescribed conditional-difference action
on the sum of the Bochner couple. -/
@[simp]
theorem toSum_complexMethodCondDiff (n : ℕ) (θ : ℝ)
    (u : (C.bochnerCouple p₀ p₁ ν).ComplexMethodSpace θ) :
    ComplexMethodSpace.toSum (C.complexMethodCondDiff p₀ p₁ ν F n θ u) =
      C.bochnerCondDiff p₀ p₁ ν F n (ComplexMethodSpace.toSum u) := by
  rw [complexMethodCondDiff, ComplexMethodSpace.toSum_map]
  have heq : (C.bochnerCouple p₀ p₁ ν).sumLift
      ((C.bochnerCouple p₀ p₁ (ν.prod (Measure.count : Measure (Fin (n + 1))))).fstToSum.comp
        (finiteCondDiffLp ℂ p₀ ν F n))
      ((C.bochnerCouple p₀ p₁ (ν.prod (Measure.count : Measure (Fin (n + 1))))).sndToSum.comp
        (upperCondDiff (F := F) p₁ n)) (C.condDiff_compatible p₀ p₁ n) =
        C.bochnerCondDiff p₀ p₁ ν F n := by
    apply sumSpace_hom_ext
    · ext f
      -- The compatibility proof uses applied maps, while `sumLift` uses compositions.
      erw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        (C.bochnerCouple p₀ p₁ ν).sumLift_fstToSum, ContinuousLinearMap.comp_apply,
        bochnerCondDiff_fstToSum]
    · ext f
      erw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        (C.bochnerCouple p₀ p₁ ν).sumLift_sndToSum, ContinuousLinearMap.comp_apply,
        bochnerCondDiff_snd]
  rw [heq]

/-- At parameter zero, the interpolated operator is the conditional-difference operator
on the first endpoint. -/
@[simp]
theorem toFst_complexMethodCondDiff (n : ℕ)
    (u : (C.bochnerCouple p₀ p₁ ν).ComplexMethodSpace 0) :
    ComplexMethodSpace.toFst (C.complexMethodCondDiff p₀ p₁ ν F n 0 u) =
      finiteCondDiffLp ℂ p₀ ν F n (ComplexMethodSpace.toFst u) := by
  simp [complexMethodCondDiff]

/-- At parameter one, the interpolated operator is represented by the conditional-difference
operator on the second endpoint. -/
@[simp]
theorem coe_toSnd_complexMethodCondDiff (n : ℕ)
    (u : (C.bochnerCouple p₀ p₁ ν).ComplexMethodSpace 1) :
    (ComplexMethodSpace.toSnd
        (C := C.bochnerCouple p₀ p₁ (ν.prod (Measure.count : Measure (Fin (n + 1)))))
        (C.complexMethodCondDiff p₀ p₁ ν F n 1 u) :
        Lp X₁ p₁ (ν.prod (Measure.count : Measure (Fin (n + 1))))) =
      finiteCondDiffLp ℂ p₁ ν F n
        (ComplexMethodSpace.toSnd (C := C.bochnerCouple p₀ p₁ ν) u : Lp X₁ p₁ ν) := by
  simp [complexMethodCondDiff, coe_upperCondDiff]

end CompatibleCouple

end ComplexOperators

namespace CompatibleCouple

variable {K : Type} [MeasurableSpace K] [DiscreteMeasurableSpace K] [Fintype K]
  {ν : Measure K} [IsProbabilityMeasure ν] {F : Filtration ℕ ‹MeasurableSpace K›}
  {X₀ X₁ V : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedSpace ℝ X₀] [IsScalarTower ℝ ℂ X₀]
  [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [NormedSpace ℝ X₁] [IsScalarTower ℝ ℂ X₁]
  [CompleteSpace X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  (C : CompatibleCouple ℂ X₀ X₁ V) (p₀ p₁ : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]

/-- Endpoint martingale cotype bounds give the geometric-mean bound for the
conditional-difference operator between the complex interpolation spaces of Bochner couples.
Both endpoint exponents are finite. -/
theorem norm_complexMethodCondDiff_le {D₀ D₁ : ℝ≥0}
    (h₀ : MartingaleCotypeBound X₀ p₀.toReal p₀.toReal D₀)
    (h₁ : MartingaleCotypeBound X₁ p₁.toReal p₁.toReal D₁)
    (hp₀ : p₀ ≠ ∞) (hp₁ : p₁ ≠ ∞) (n : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1)
    (u : (C.bochnerCouple p₀ p₁ ν).ComplexMethodSpace θ) :
    ‖C.complexMethodCondDiff p₀ p₁ ν F n θ u‖ ≤
      (D₀ : ℝ) ^ (1 - θ) * (D₁ : ℝ) ^ θ * ‖u‖ := by
  rw [complexMethodCondDiff]
  refine ComplexMethodSpace.norm_map_le _ _ _ hθ D₀.coe_nonneg D₁.coe_nonneg
    (h₀.norm_finiteCondDiffLp_le hp₀ n) (fun f ↦ ?_) u
  rw [← Submodule.norm_coe, coe_upperCondDiff]
  exact h₁.norm_finiteCondDiffLp_le hp₁ n (f : Lp X₁ p₁ ν)

end CompatibleCouple

end TauCeti
