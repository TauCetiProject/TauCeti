/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Mathlib.MeasureTheory.VectorMeasure.AddContent
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Function.LpSeminorm.Support
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Operators on scalar `L¹` and dominated vector measures

Let `μ` be a finite measure and `X` a Banach space. A bounded operator `T : L¹(μ) → X` on scalar
`L¹` defines the vector measure `m_T(s) = T 𝟙_s`, whose variation satisfies `|m_T| ≤ ‖T‖ μ`.
Conversely, a vector measure `m` with `|m| ≤ C μ` integrates scalar `L¹(μ)` functions,
`φ ↦ ∫ φ dm`, with operator norm at most `C`; this needs no finiteness of `μ`. The two
constructions are mutually inverse, so on a finite measure space bounded operators `L¹(μ) → X` are
the same as `X`-valued vector measures dominated by a multiple of `μ`, and `‖T‖` is the least
such multiple.

An integrable density `f` of `m_T` is essentially bounded by `‖T‖`, and the integrable densities
of `m_T` are exactly the functions `f` with `T φ = ∫ φ • f` for every `φ`. This reduces the
representability of operators on `L¹` by essentially bounded densities to the existence of
densities of dominated vector measures, which is the Radon–Nikodým property of `X`.

## Main declarations

* `ContinuousLinearMap.toVectorMeasure`: the vector measure `s ↦ T 𝟙_s` of a bounded operator
  `T : L¹(μ) → X`, for a finite measure `μ`.
* `ContinuousLinearMap.variation_toVectorMeasure_le`: `|m_T| ≤ ‖T‖ μ`.
* `ContinuousLinearMap.restrict_toVectorMeasure`: for `L¹` of a restricted measure `μ|_s`, the
  vector measure is carried by `s`.
* `ContinuousLinearMap.toVectorMeasure_injective`: an operator is determined by its vector measure;
  `T ↦ m_T` is additive and `𝕜`-homogeneous (`ContinuousLinearMap.toVectorMeasure_add`, …) and
  natural in the target (`ContinuousLinearMap.toVectorMeasure_comp`).
* `ContinuousLinearMap.opNNNorm_le_iff_variation_toVectorMeasure_le`: `‖T‖ ≤ C` if and only if
  `|m_T| ≤ C μ`.
* `MeasureTheory.VectorMeasure.integralL1CLM`: for `|m| ≤ C μ`, the operator `φ ↦ ∫ φ dm` on
  scalar `L¹(μ)`, of norm at most `C` (`MeasureTheory.VectorMeasure.norm_integralL1CLM_le`). By
  `MeasureTheory.VectorMeasure.integralL1CLM_apply` it is Mathlib's integral against `m`, and by
  `MeasureTheory.VectorMeasure.eq_integralL1CLM_iff` it is the only operator sending `𝟙_s` to
  `m s` for every measurable set `s` of finite `μ`-measure; it is additive, homogeneous and natural
  in `m`.
* `MeasureTheory.VectorMeasure.toVectorMeasure_integralL1CLM` and
  `ContinuousLinearMap.integralL1CLM_toVectorMeasure`: the two constructions are inverse.
* `ContinuousLinearMap.ae_eNorm_le_of_toVectorMeasure_eq_withDensityᵥ`: an integrable density of
  `m_T` is essentially bounded by `‖T‖`.
* `ContinuousLinearMap.toVectorMeasure_eq_withDensityᵥ_iff`: an integrable `f` is a density of
  `m_T` if and only if `T φ = ∫ φ • f` for every `φ ∈ L¹(μ)`.

## Provenance

The forward construction `ContinuousLinearMap.toVectorMeasure`, its basic API and the helper lemmas
it uses (the indicator bound `ContinuousLinearMap.eNorm_apply_indicatorConstLp_le`, the extension
principle `ContinuousLinearMap.ext_indicatorConstLp`, the disjoint-support additivity
`Disjoint.eLpNorm_one_add` and the domination
`MeasureTheory.VectorMeasure.dominatedFinMeasAdditive_transpose_of_variation_le`) are adapted from
the Lean formalization in the closed pull request
[TauCetiProject/TauCeti#46804](https://github.com/TauCetiProject/TauCeti/pull/46804), written by
another Tau Ceti contributor.

## References

* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys 15, AMS, 1977,
  Chapter III, §1.
* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces*, Vol. I, Springer,
  2016, §1.3.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

variable {𝕜 S X : Type*} [MeasurableSpace S] {μ : Measure S} [NormedAddCommGroup X]

namespace ContinuousLinearMap

section ToVectorMeasure

variable [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 X] [IsFiniteMeasure μ] (T : Lp 𝕜 1 μ →L[𝕜] X)

omit [IsFiniteMeasure μ] in
/-- The bound `‖T 𝟙_s‖ ≤ ‖T‖ μ(s)`, stated against the measure `‖T‖ μ` that dominates the vector
measure of `T`. -/
private theorem eNorm_apply_indicatorConstLp_one_le_smul {s : Set S} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) : ‖T (indicatorConstLp 1 hs.nullMeasurableSet hμs (1 : 𝕜))‖ₑ ≤ (‖T‖₊ • μ) s :=
  (T.eNorm_apply_indicatorConstLp_one_le hs hμs).trans_eq <| by
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul, eNorm_eq_nnNorm]

open Classical in
/-- The vector measure `s ↦ T 𝟙_s` of a bounded operator `T` on scalar `L¹` of a finite measure.
It is countably additive because it is dominated by the finite measure `‖T‖ μ`. -/
def toVectorMeasure : VectorMeasure S X :=
  VectorMeasure.of_additive_of_le_measure (μ := ‖T‖₊ • μ)
    (fun s ↦ if hs : MeasurableSet s then
      T (indicatorConstLp 1 hs.nullMeasurableSet (measure_ne_top μ s) 1) else 0)
    (fun s ↦ by
      split_ifs with hs
      · exact T.eNorm_apply_indicatorConstLp_one_le_smul hs (measure_ne_top μ s)
      · simp)
    (fun s t hs ht hst ↦ by
      simp only [hs, ht, hs.union ht, dite_true]
      rw [indicatorConstLp_disjoint_union hs.nullMeasurableSet ht.nullMeasurableSet
        (measure_ne_top μ s) (measure_ne_top μ t) hst, map_add])
    (fun _ hs ↦ by simp [hs])

/-- The vector measure of `T` evaluates `T` on the indicator class of a measurable set. -/
@[simp]
theorem toVectorMeasure_apply {s : Set S} (hs : MeasurableSet s) :
    T.toVectorMeasure s = T (indicatorConstLp 1 hs.nullMeasurableSet (measure_ne_top μ s) 1) := by
  -- Mathlib has no evaluation lemma for `of_additive_of_le_measure`, whose values are those of
  -- the given set function, so we unfold it.
  simp [toVectorMeasure, VectorMeasure.of_additive_of_le_measure, hs]

/-- An operator on scalar `L¹` sends the indicator class `c 𝟙_s` to `c` times the value of its
vector measure at `s`. -/
theorem apply_indicatorConstLp_eq_smul_toVectorMeasure {s : Set S} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) (c : 𝕜) :
    T (indicatorConstLp 1 hs.nullMeasurableSet hμs c) = c • T.toVectorMeasure s := by
  rw [toVectorMeasure_apply T hs, ← map_smul, ← TauCeti.indicatorConstLp_eq_smul_one hs]

/-- The vector measure of the zero operator is zero. -/
@[simp]
theorem toVectorMeasure_zero : (0 : Lp 𝕜 1 μ →L[𝕜] X).toVectorMeasure = 0 := by
  ext s hs
  simp [toVectorMeasure_apply _ hs]

/-- The vector measure of a sum of operators is the sum of their vector measures. -/
@[simp]
theorem toVectorMeasure_add (T' : Lp 𝕜 1 μ →L[𝕜] X) :
    (T + T').toVectorMeasure = T.toVectorMeasure + T'.toVectorMeasure := by
  ext s hs
  simp [toVectorMeasure_apply _ hs]

/-- The vector measure of a scalar multiple of an operator is the scalar multiple of its vector
measure. -/
@[simp]
theorem toVectorMeasure_smul (c : 𝕜) : (c • T).toVectorMeasure = c • T.toVectorMeasure := by
  ext s hs
  simp [toVectorMeasure_apply _ hs]

/-- The vector measure of the negative of an operator is the negative of its vector measure. -/
@[simp]
theorem toVectorMeasure_neg : (-T).toVectorMeasure = -T.toVectorMeasure := by
  ext s hs
  simp [toVectorMeasure_apply _ hs]

/-- The vector measure of a difference of operators is the difference of their vector measures. -/
@[simp]
theorem toVectorMeasure_sub (T' : Lp 𝕜 1 μ →L[𝕜] X) :
    (T - T').toVectorMeasure = T.toVectorMeasure - T'.toVectorMeasure := by
  ext s hs
  simp [toVectorMeasure_apply _ hs]

/-- Composing with a bounded operator `L` on the target applies `L` to the vector measure. -/
@[simp]
theorem toVectorMeasure_comp {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (L : X →L[𝕜] Y) :
    (L ∘L T).toVectorMeasure = VectorMeasure.mapRangeL L T.toVectorMeasure := by
  ext s hs
  rw [toVectorMeasure_apply _ hs, VectorMeasure.mapRangeL_apply, toVectorMeasure_apply _ hs,
    comp_apply]

/-- The variation of the vector measure of `T` is at most `‖T‖ μ`. -/
theorem variation_toVectorMeasure_le : T.toVectorMeasure.variation ≤ ‖T‖₊ • μ :=
  VectorMeasure.variation_le_of_forall_eNorm_le fun s hs ↦ by
    rw [toVectorMeasure_apply T hs]
    exact T.eNorm_apply_indicatorConstLp_one_le_smul hs (measure_ne_top μ s)

/-- The vector measure of `T` has finite variation. -/
instance isFiniteMeasure_variation_toVectorMeasure :
    IsFiniteMeasure T.toVectorMeasure.variation :=
  isFiniteMeasure_of_le _ T.variation_toVectorMeasure_le

/-- The variation of the vector measure of `T` is absolutely continuous with respect to `μ`. -/
theorem variation_toVectorMeasure_absolutelyContinuous : T.toVectorMeasure.variation ≪ μ :=
  Measure.absolutelyContinuous_of_le_smul (by
    simpa only [ENNReal.smul_def] using T.variation_toVectorMeasure_le)

/-- An operator on scalar `L¹` of a finite measure is determined by its vector measure. -/
theorem toVectorMeasure_injective :
    Function.Injective (toVectorMeasure : (Lp 𝕜 1 μ →L[𝕜] X) → VectorMeasure S X) := by
  intro T T' h
  refine ext_indicatorConstLp ENNReal.one_ne_top fun s hs hμs c ↦ ?_
  rw [apply_indicatorConstLp_eq_smul_toVectorMeasure _ hs,
    apply_indicatorConstLp_eq_smul_toVectorMeasure _ hs, h]

/-- The vector measure of `T` determines `T`. -/
@[simp]
theorem toVectorMeasure_inj {T' : Lp 𝕜 1 μ →L[𝕜] X} :
    T.toVectorMeasure = T'.toVectorMeasure ↔ T = T' :=
  toVectorMeasure_injective.eq_iff

/-- The operator norm of `T` is at most `C` if and only if the variation of its vector measure is
at most `C μ`. -/
theorem opNNNorm_le_iff_variation_toVectorMeasure_le {C : ℝ≥0} :
    ‖T‖₊ ≤ C ↔ T.toVectorMeasure.variation ≤ C • μ := by
  refine ⟨fun h ↦ T.variation_toVectorMeasure_le.trans fun s ↦ ?_, fun h ↦ ?_⟩
  · simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
    gcongr
  rw [← ENNReal.coe_le_coe, ← eNorm_eq_nnNorm]
  refine T.opENorm_le_bound fun φ ↦ ?_
  -- Induction over `L¹`: indicators, sums of disjointly supported functions, then closedness.
  refine Lp.induction ENNReal.one_ne_top (fun φ ↦ ‖T φ‖ₑ ≤ C * ‖φ‖ₑ) ?_ ?_
    (isClosed_le (by fun_prop) ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
      continuous_eNorm)) φ
  · intro c s hs hμs
    rw [Lp.simpleFunc.coe_indicatorConst, apply_indicatorConstLp_eq_smul_toVectorMeasure _ hs,
      eNorm_smul, TauCeti.eNorm_indicatorConstLp_one hs]
    calc ‖c‖ₑ * ‖T.toVectorMeasure s‖ₑ ≤ ‖c‖ₑ * (C * μ s) := by
          gcongr
          exact (T.toVectorMeasure.eNorm_measure_le_variation s).trans (h s)
      _ = C * (‖c‖ₑ * μ s) := by ring
  · intro f g hf hg hfg hTf hTg
    have hadd : ‖hf.toLp f + hg.toLp g‖ₑ = ‖hf.toLp f‖ₑ + ‖hg.toLp g‖ₑ := by
      rw [← MemLp.toLp_add, Lp.eNorm_toLp, Lp.eNorm_toLp, Lp.eNorm_toLp,
        hfg.eLpNorm_one_add hf.aestronglyMeasurable]
    rw [map_add, hadd, mul_add]
    exact (eNorm_add_le _ _).trans (add_le_add hTf hTg)

end ToVectorMeasure

section Restrict

variable [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 X] {s : Set S} [IsFiniteMeasure (μ.restrict s)]

/-- The vector measure of an operator on scalar `L¹` of a restricted measure `μ|_s` is carried
by `s`. -/
@[simp]
theorem restrict_toVectorMeasure (hs : MeasurableSet s) (T : Lp 𝕜 1 (μ.restrict s) →L[𝕜] X) :
    T.toVectorMeasure.restrict s = T.toVectorMeasure := by
  ext t ht
  rw [VectorMeasure.restrict_apply _ hs ht, toVectorMeasure_apply _ (ht.inter hs),
    toVectorMeasure_apply _ ht]
  refine congrArg T (TauCeti.indicatorConstLp_congr_ae (ht.inter hs) ht _ _ ?_ _)
  filter_upwards [ae_restrict_mem hs] with x hx
  simp [hx]

end Restrict

end ContinuousLinearMap

namespace MeasureTheory.VectorMeasure

section IntegralL1CLM

variable [NormedRing 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace ℝ X] [Module 𝕜 X] [IsBoundedSMul 𝕜 X]
  [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] (m : VectorMeasure S X) {C : ℝ≥0}

variable (𝕜) in
/-- The bounded operator `φ ↦ ∫ φ dm` on scalar `L¹(μ)` defined by a vector measure `m` with
`|m| ≤ C μ`. It is the extension to `L¹(μ)` of `c 𝟙_s ↦ c • m s`; its values do not depend on the
bound `C` (`MeasureTheory.VectorMeasure.integralL1CLM_apply`). -/
def integralL1CLM (hm : m.variation ≤ C • μ) : Lp 𝕜 1 μ →L[𝕜] X :=
  L1.setToL1' 𝕜 (m.dominatedFinMeasAdditive_transpose_of_variation_le
      (ContinuousLinearMap.lsmul ℝ 𝕜) hm) fun c s x ↦ by
    simp only [transpose_lsmul_apply, smul_eq_mul, mul_smul]

variable {m}

/-- The operator `integralL1CLM` sends `c 𝟙_s` to `c • m s`. -/
@[simp]
theorem integralL1CLM_indicatorConstLp (hm : m.variation ≤ C • μ) {s : Set S}
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (c : 𝕜) :
    m.integralL1CLM 𝕜 hm (indicatorConstLp 1 hs.nullMeasurableSet hμs c) = c • m s := by
  rw [integralL1CLM, ← L1.setToL1_eq_setToL1', L1.setToL1_indicatorConstLp _ hs,
    transpose_lsmul_apply]

/-- The operator `integralL1CLM` is the integral against the vector measure `m`. -/
theorem integralL1CLM_apply (hm : m.variation ≤ C • μ) (φ : Lp 𝕜 1 μ) :
    m.integralL1CLM 𝕜 hm φ = ∫ᵛ x, φ x ∂[ContinuousLinearMap.lsmul ℝ 𝕜; m] := by
  rw [integralL1CLM, ← L1.setToL1_eq_setToL1', ← L1.setToFun_eq_setToL1,
    integral_eq_setToFun]
  exact setToFun_congr_measure_of_integrable C ENNReal.coe_ne_top
    (by simpa only [ENNReal.smul_def] using hm) _ _ _ (L1.integrable_coeFn φ)

/-- The operator `integralL1CLM` multiplies norms by at most `C`. -/
theorem norm_integralL1CLM_apply_le (hm : m.variation ≤ C • μ) (φ : Lp 𝕜 1 μ) :
    ‖m.integralL1CLM 𝕜 hm φ‖ ≤ C * ‖φ‖ := by
  have hB : ‖(ContinuousLinearMap.lsmul ℝ 𝕜 : 𝕜 →L[ℝ] X →L[ℝ] X)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_lsmul_le
  rw [integralL1CLM, ← L1.setToL1_eq_setToL1']
  refine (L1.norm_setToL1_le_mul_norm _ (by positivity) φ).trans ?_
  gcongr
  exact mul_le_of_le_one_right C.coe_nonneg hB

/-- A bounded operator on scalar `L¹(μ)` is the integral against `m` if and only if it sends the
indicator class of every measurable set `s` of finite measure to `m s`. -/
theorem eq_integralL1CLM_iff (hm : m.variation ≤ C • μ) {T : Lp 𝕜 1 μ →L[𝕜] X} :
    T = m.integralL1CLM 𝕜 hm ↔
      ∀ (s : Set S) (hs : MeasurableSet s) (hμs : μ s ≠ ∞),
        T (indicatorConstLp 1 hs.nullMeasurableSet hμs 1) = m s := by
  refine ⟨fun h s hs hμs ↦ by rw [h, integralL1CLM_indicatorConstLp _ hs, one_smul], fun h ↦ ?_⟩
  refine ContinuousLinearMap.ext_indicatorConstLp ENNReal.one_ne_top fun s hs hμs c ↦ ?_
  rw [integralL1CLM_indicatorConstLp _ hs, TauCeti.indicatorConstLp_eq_smul_one hs,
    _root_.map_smul,
    h s hs hμs]

/-- The operator `integralL1CLM` does not depend on the bound used to define it. -/
theorem integralL1CLM_congr_bound {C' : ℝ≥0} (hm : m.variation ≤ C • μ)
    (hm' : m.variation ≤ C' • μ) : m.integralL1CLM 𝕜 hm = m.integralL1CLM 𝕜 hm' :=
  (eq_integralL1CLM_iff hm').2 fun s hs hμs ↦ by
    rw [integralL1CLM_indicatorConstLp _ hs, one_smul]

/-- Integration against the zero vector measure is the zero operator. -/
@[simp]
theorem integralL1CLM_zero (h : (0 : VectorMeasure S X).variation ≤ C • μ) :
    (0 : VectorMeasure S X).integralL1CLM 𝕜 h = 0 :=
  ((eq_integralL1CLM_iff h).2 fun s hs hμs ↦ by simp).symm

/-- Integration against a sum of vector measures is the sum of the integrals. -/
theorem integralL1CLM_add {m' : VectorMeasure S X} {C' C'' : ℝ≥0} (hm : m.variation ≤ C • μ)
    (hm' : m'.variation ≤ C' • μ) (hmm' : (m + m').variation ≤ C'' • μ) :
    (m + m').integralL1CLM 𝕜 hmm' = m.integralL1CLM 𝕜 hm + m'.integralL1CLM 𝕜 hm' :=
  ((eq_integralL1CLM_iff hmm').2 fun s hs hμs ↦ by simp [hs]).symm

/-- Integration against the negative of a vector measure is the negative of the integral. -/
theorem integralL1CLM_neg {C' : ℝ≥0} (hm : m.variation ≤ C • μ)
    (hm' : (-m).variation ≤ C' • μ) :
    (-m).integralL1CLM 𝕜 hm' = -m.integralL1CLM 𝕜 hm :=
  ((eq_integralL1CLM_iff hm').2 fun s hs hμs ↦ by simp [hs]).symm

/-- Integration against a difference of vector measures is the difference of the integrals. -/
theorem integralL1CLM_sub {m' : VectorMeasure S X} {C' C'' : ℝ≥0} (hm : m.variation ≤ C • μ)
    (hm' : m'.variation ≤ C' • μ) (hmm' : (m - m').variation ≤ C'' • μ) :
    (m - m').integralL1CLM 𝕜 hmm' = m.integralL1CLM 𝕜 hm - m'.integralL1CLM 𝕜 hm' :=
  ((eq_integralL1CLM_iff hmm').2 fun s hs hμs ↦ by simp [hs]).symm

/-- Integration against the image of `m` under a bounded operator `L` is `L` composed with the
integral against `m`. -/
theorem integralL1CLM_mapRangeL {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Module 𝕜 Y]
    [IsBoundedSMul 𝕜 Y] [IsScalarTower ℝ 𝕜 Y] [CompleteSpace Y] (L : X →L[𝕜] Y) {C' : ℝ≥0}
    (hm : m.variation ≤ C • μ) (hLm : (mapRangeL L m).variation ≤ C' • μ) :
    (mapRangeL L m).integralL1CLM 𝕜 hLm = L ∘L m.integralL1CLM 𝕜 hm :=
  ((eq_integralL1CLM_iff hLm).2 fun s hs hμs ↦ by simp [hs, mapRangeL_apply]).symm

/-- Integration against a scalar multiple of a vector measure is the scalar multiple of the
integral. -/
theorem integralL1CLM_smul [SMulCommClass 𝕜 𝕜 X] (c : 𝕜) {C' : ℝ≥0} (hm : m.variation ≤ C • μ)
    (hcm : (c • m).variation ≤ C' • μ) :
    (c • m).integralL1CLM 𝕜 hcm = c • m.integralL1CLM 𝕜 hm :=
  ((eq_integralL1CLM_iff hcm).2 fun s hs hμs ↦ by simp [hs]).symm

end IntegralL1CLM

section NontriviallyNormedField

variable [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace ℝ X] [NormedSpace 𝕜 X]
  [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] {m : VectorMeasure S X} {C : ℝ≥0}

/-- The operator `integralL1CLM` has norm at most `C`. -/
theorem norm_integralL1CLM_le (hm : m.variation ≤ C • μ) : ‖m.integralL1CLM 𝕜 hm‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ C.coe_nonneg (norm_integralL1CLM_apply_le hm)

/-- On a finite measure space, the vector measure of `integralL1CLM` is `m`. -/
@[simp]
theorem toVectorMeasure_integralL1CLM [IsFiniteMeasure μ] (hm : m.variation ≤ C • μ) :
    (m.integralL1CLM 𝕜 hm).toVectorMeasure = m := by
  ext s hs
  rw [ContinuousLinearMap.toVectorMeasure_apply _ hs, integralL1CLM_indicatorConstLp _ hs,
    one_smul]

end NontriviallyNormedField

end MeasureTheory.VectorMeasure

namespace ContinuousLinearMap

section RoundTrip

variable [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace ℝ X] [NormedSpace 𝕜 X]
  [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] [IsFiniteMeasure μ] (T : Lp 𝕜 1 μ →L[𝕜] X)

/-- On a finite measure space, integrating against the vector measure of `T` recovers `T`, for any
bound `C` on its variation. -/
@[simp]
theorem integralL1CLM_toVectorMeasure {C : ℝ≥0} (hT : T.toVectorMeasure.variation ≤ C • μ) :
    T.toVectorMeasure.integralL1CLM 𝕜 hT = T :=
  toVectorMeasure_injective (VectorMeasure.toVectorMeasure_integralL1CLM _)

end RoundTrip

section Density

variable [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [CompleteSpace X]
  [IsFiniteMeasure μ] (T : Lp 𝕜 1 μ →L[𝕜] X)

/-- An integrable density `f` of the vector measure of `T` is essentially bounded by `‖T‖`. -/
theorem ae_eNorm_le_of_toVectorMeasure_eq_withDensityᵥ {f : S → X} (hf : Integrable f μ)
    (hT : T.toVectorMeasure = μ.withDensityᵥ f) : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖T‖₊ := by
  rw [← Measure.variation_withDensityᵥ_le_smul_iff hf, ← hT, ← ENNReal.smul_def]
  exact T.variation_toVectorMeasure_le

variable [SMulCommClass ℝ 𝕜 X]

/-- An integrable function `f` is a density of the vector measure of `T` if and only if `f`
represents `T`, that is, `T φ = ∫ φ • f` for every `φ ∈ L¹(μ)`. -/
theorem toVectorMeasure_eq_withDensityᵥ_iff {f : S → X} (hf : Integrable f μ) :
    T.toVectorMeasure = μ.withDensityᵥ f ↔ ∀ φ : Lp 𝕜 1 μ, T φ = ∫ x, φ x • f x ∂μ := by
  refine ⟨fun hT ↦ ?_, fun h ↦ ?_⟩
  · -- `f` is essentially bounded, so `φ ↦ ∫ φ • f` is a bounded operator; it has the same vector
    -- measure as `T`, hence equals `T`.
    have hmem : MemLp f ∞ μ := memLp_top_of_bound_eNorm hf.aestronglyMeasurable ‖T‖₊
      (T.ae_eNorm_le_of_toVectorMeasure_eq_withDensityᵥ hf hT)
    set P : Lp 𝕜 1 μ →L[𝕜] X :=
      ((lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] X →L[𝕜] X).lpPairing μ 1 ∞).flip (hmem.toLp f)
    have hP (φ : Lp 𝕜 1 μ) : P φ = ∫ x, φ x • f x ∂μ := by
      rw [flip_apply, lpPairing_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [hmem.coeFn_toLp] with x hx
      rw [hx, lsmul_apply]
    have hTP : T = P := by
      refine toVectorMeasure_injective ?_
      rw [hT]
      ext s hs
      rw [toVectorMeasure_apply _ hs, hP, TauCeti.integral_indicatorConstLp_one_smul hs,
        withDensityᵥ_apply hf hs]
    intro φ
    rw [hTP, hP]
  · ext s hs
    rw [toVectorMeasure_apply _ hs, h, TauCeti.integral_indicatorConstLp_one_smul hs,
      withDensityᵥ_apply hf hs]

end Density

end ContinuousLinearMap
