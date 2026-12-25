/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map
public import TauCeti.Analysis.Normed.Interpolation.Bochner
public import TauCeti.MeasureTheory.Function.Lp.FiniteMatrix

/-!
# Matrix operators on Bochner couples over finite spaces

Let `μ` and `ρ` be finite measures on finite types `K` and `L`, and let `a : L → K → ℝ` be a
real matrix. The matrix operator `TauCeti.finiteMatrixLp` acts compatibly on the two endpoints
of a Bochner couple, even when their exponents and Banach fibres differ.

The sum-space operator `TauCeti.CompatibleCouple.bochnerMatrixMap` is assembled from singleton
averages and indicators, which makes its action independent of choices of representatives and
allows null atoms. `TauCeti.CompatibleCouple.complexMethodMatrixMap` is the induced operator
between complex interpolation spaces, and endpoint bounds on `TauCeti.finiteMatrixLp` give the
geometric-mean bound for it (`TauCeti.CompatibleCouple.norm_complexMethodMatrixMap_le`).

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Springer, 1976,
  Theorem 4.1.2.
-/

public noncomputable section

open MeasureTheory Finset
open scoped ENNReal

namespace TauCeti

namespace CompatibleCouple

section Operators

variable {K L : Type*} [MeasurableSpace K] [Fintype K]
  [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype L]
  {μ : Measure K} [IsFiniteMeasure μ] {ρ : Measure L} [IsFiniteMeasure ρ] {a : L → K → ℝ}

variable {𝕜 X₀ X₁ V : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀]
  [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁]
  [CompleteSpace X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  (C : CompatibleCouple 𝕜 X₀ X₁ V) (p₀ p₁ : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]

/-- The operator with matrix `a` on the sum of a Bochner couple, with respect to singleton
averages of the input and singleton indicators of the output. -/
def bochnerMatrixMap (μ : Measure K) [IsFiniteMeasure μ] (ρ : Measure L) [IsFiniteMeasure ρ]
    (a : L → K → ℝ) :
    (C.bochnerCouple p₀ p₁ μ).SumSpace →L[𝕜] (C.bochnerCouple p₀ p₁ ρ).SumSpace :=
  ∑ z : L, (C.bochnerIndicator p₀ p₁ (measurableSet_singleton z) (measure_ne_top _ _)).comp
    (∑ y : K, a z y • C.bochnerSetAverage p₀ p₁ (measure_ne_top μ {y}))

/-- The singleton-average formula for the matrix operator on the sum of a Bochner couple. -/
theorem bochnerMatrixMap_apply (u : (C.bochnerCouple p₀ p₁ μ).SumSpace) :
    C.bochnerMatrixMap p₀ p₁ μ ρ a u = ∑ z : L,
      C.bochnerIndicator p₀ p₁ (measurableSet_singleton z) (measure_ne_top _ _)
        (∑ y : K, a z y • C.bochnerSetAverage p₀ p₁ (measure_ne_top μ {y}) u) := by
  simp only [bochnerMatrixMap, sum_apply, ContinuousLinearMap.comp_apply,
    smul_apply]

private def upperMatrixMap (μ : Measure K) [IsFiniteMeasure μ] (ρ : Measure L)
    [IsFiniteMeasure ρ] (a : L → K → ℝ) :
    bochnerUpperEndpoint 𝕜 X₁ p₁ μ →L[𝕜] bochnerUpperEndpoint 𝕜 X₁ p₁ ρ :=
  ((finiteMatrixLp 𝕜 p₁ μ ρ a).comp (bochnerUpperEndpoint 𝕜 X₁ p₁ μ).subtypeL).codRestrict _
    fun _ ↦ by
      rw [bochnerUpperEndpoint_eq_top_of_sigmaFinite]
      trivial

private theorem coe_upperMatrixMap (u : bochnerUpperEndpoint 𝕜 X₁ p₁ μ) :
    (upperMatrixMap p₁ μ ρ a u : Lp X₁ p₁ ρ) = finiteMatrixLp 𝕜 p₁ μ ρ a (u : Lp X₁ p₁ μ) := by
  simp [upperMatrixMap]

private theorem upperMatrixMap_apply (u : bochnerUpperEndpoint 𝕜 X₁ p₁ μ) :
    upperMatrixMap p₁ μ ρ a u = ∑ z : L,
      bochnerUpperIndicatorL 𝕜 p₁ (measurableSet_singleton z) (measure_ne_top _ _)
        (∑ y : K, a z y • ⨍ x in ({y} : Set K), (u : Lp X₁ p₁ μ) x ∂μ) := by
  apply Subtype.ext
  simp only [coe_upperMatrixMap, Submodule.coe_sum,
    coe_bochnerUpperIndicatorL_apply, finiteMatrixLp_apply]

/-- On the first endpoint, the sum-space operator is the matrix operator on `L^{p₀}(μ; X₀)`. -/
@[simp]
theorem bochnerMatrixMap_fstToSum (u : Lp X₀ p₀ μ) :
    C.bochnerMatrixMap p₀ p₁ μ ρ a ((C.bochnerCouple p₀ p₁ μ).fstToSum u) =
      (C.bochnerCouple p₀ p₁ ρ).fstToSum (finiteMatrixLp 𝕜 p₀ μ ρ a u) := by
  rw [finiteMatrixLp_apply]
  simp_rw [← indicatorConstLpL_apply (𝕜 := 𝕜) (p := p₀)]
  simp only [bochnerMatrixMap_apply, bochnerSetAverage_fstToSum]
  simp only [map_sum, ContinuousLinearMap.map_smul_of_tower]
  simp only [bochnerIndicator_fstToSum, indicatorConstLpL_apply]

private theorem bochnerMatrixMap_snd (u : bochnerUpperEndpoint 𝕜 X₁ p₁ μ) :
    C.bochnerMatrixMap p₀ p₁ μ ρ a ((C.bochnerCouple p₀ p₁ μ).sndToSum u) =
      (C.bochnerCouple p₀ p₁ ρ).sndToSum (upperMatrixMap p₁ μ ρ a u) := by
  simp [bochnerMatrixMap_apply, upperMatrixMap_apply, map_sum,
    ContinuousLinearMap.map_smul_of_tower]

/-- On the second endpoint, the sum-space operator is represented by the matrix operator on
`L^{p₁}(μ; X₁)`. -/
@[simp]
theorem sumSpaceEmbed_bochnerMatrixMap_sndToSum (u : bochnerUpperEndpoint 𝕜 X₁ p₁ μ) :
    (C.bochnerCouple p₀ p₁ ρ).sumSpaceEmbed
        (C.bochnerMatrixMap p₀ p₁ μ ρ a ((C.bochnerCouple p₀ p₁ μ).sndToSum u)) =
      L1AddLinfty.ofLp (C.sndToSum.compLp (finiteMatrixLp 𝕜 p₁ μ ρ a (u : Lp X₁ p₁ μ))) := by
  rw [bochnerMatrixMap_snd, sumSpaceEmbed_sndToSum, bochnerCouple_embed₁_apply,
    coe_upperMatrixMap]

private theorem matrixMap_compatible (u : (C.bochnerCouple p₀ p₁ μ).inter) :
    (C.bochnerCouple p₀ p₁ ρ).fstToSum
        (finiteMatrixLp 𝕜 p₀ μ ρ a ((C.bochnerCouple p₀ p₁ μ).interFst u)) =
      (C.bochnerCouple p₀ p₁ ρ).sndToSum
        (upperMatrixMap p₁ μ ρ a ((C.bochnerCouple p₀ p₁ μ).interSnd u)) := by
  rw [← C.bochnerMatrixMap_fstToSum, ← C.bochnerMatrixMap_snd, fstToSum_interFst]

end Operators

section ComplexOperators

variable {K L : Type*} [MeasurableSpace K] [Fintype K]
  [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype L]
  {μ : Measure K} [IsFiniteMeasure μ] {ρ : Measure L} [IsFiniteMeasure ρ] {a : L → K → ℝ}

variable {X₀ X₁ V : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedSpace ℝ X₀] [IsScalarTower ℝ ℂ X₀]
  [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [NormedSpace ℝ X₁] [IsScalarTower ℝ ℂ X₁]
  [CompleteSpace X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  (C : CompatibleCouple ℂ X₀ X₁ V) (p₀ p₁ : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]

/-- The operator with matrix `a` between complex interpolation spaces of Bochner couples. On the
sum spaces it agrees with `TauCeti.CompatibleCouple.bochnerMatrixMap`. -/
def complexMethodMatrixMap (μ : Measure K) [IsFiniteMeasure μ] (ρ : Measure L)
    [IsFiniteMeasure ρ] (a : L → K → ℝ) (θ : ℝ) :
    (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ →L[ℂ]
      (C.bochnerCouple p₀ p₁ ρ).ComplexMethodSpace θ :=
  ComplexMethodSpace.map θ (finiteMatrixLp ℂ p₀ μ ρ a) (upperMatrixMap p₁ μ ρ a)
    (C.matrixMap_compatible p₀ p₁)

/-- The complex interpolation operator acts on the sum of the Bochner couple as
`TauCeti.CompatibleCouple.bochnerMatrixMap`. -/
@[simp]
theorem toSum_complexMethodMatrixMap (θ : ℝ)
    (u : (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ) :
    ComplexMethodSpace.toSum (C.complexMethodMatrixMap p₀ p₁ μ ρ a θ u) =
      C.bochnerMatrixMap p₀ p₁ μ ρ a (ComplexMethodSpace.toSum u) := by
  rw [complexMethodMatrixMap, ComplexMethodSpace.toSum_map]
  exact DFunLike.congr_fun ((C.bochnerCouple p₀ p₁ μ).sumLift_unique _ _ _
    (ContinuousLinearMap.ext (C.bochnerMatrixMap_fstToSum p₀ p₁))
    (ContinuousLinearMap.ext (C.bochnerMatrixMap_snd p₀ p₁))).symm _

/-- At parameter zero, the interpolated operator is the matrix operator on the first
endpoint. -/
@[simp]
theorem toFst_complexMethodMatrixMap (u : (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace 0) :
    ComplexMethodSpace.toFst (C.complexMethodMatrixMap p₀ p₁ μ ρ a 0 u) =
      finiteMatrixLp ℂ p₀ μ ρ a (ComplexMethodSpace.toFst u) := by
  simp [complexMethodMatrixMap]

/-- At parameter one, the interpolated operator is represented by the matrix operator on the
second endpoint. -/
@[simp]
theorem coe_toSnd_complexMethodMatrixMap
    (u : (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace 1) :
    (ComplexMethodSpace.toSnd (C := C.bochnerCouple p₀ p₁ ρ)
        (C.complexMethodMatrixMap p₀ p₁ μ ρ a 1 u) : Lp X₁ p₁ ρ) =
      finiteMatrixLp ℂ p₁ μ ρ a
        (ComplexMethodSpace.toSnd (C := C.bochnerCouple p₀ p₁ μ) u : Lp X₁ p₁ μ) := by
  simp [complexMethodMatrixMap, coe_upperMatrixMap]

/-- Endpoint bounds for the matrix operator give the geometric-mean bound for the induced
operator between the complex interpolation spaces of Bochner couples. The exponents are
arbitrary. -/
theorem norm_complexMethodMatrixMap_le {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ f : Lp X₀ p₀ μ, ‖finiteMatrixLp ℂ p₀ μ ρ a f‖ ≤ M₀ * ‖f‖)
    (h₁ : ∀ f : Lp X₁ p₁ μ, ‖finiteMatrixLp ℂ p₁ μ ρ a f‖ ≤ M₁ * ‖f‖) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 1)
    (u : (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ) :
    ‖C.complexMethodMatrixMap p₀ p₁ μ ρ a θ u‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖u‖ := by
  refine ComplexMethodSpace.norm_map_le _ _ _ hθ hM₀ hM₁ h₀ (fun f ↦ ?_) u
  rw [← Submodule.norm_coe, coe_upperMatrixMap]
  exact h₁ f

end ComplexOperators

end CompatibleCouple

end TauCeti
