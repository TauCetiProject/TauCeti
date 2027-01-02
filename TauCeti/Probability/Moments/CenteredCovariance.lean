/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.CovarianceBilin
public import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Function.RankOne
import TauCeti.Probability.Moments.Covariance.Operator

/-!
# The centered covariance operator of a random element of a Hilbert space

For a random element `X` of a real Hilbert space `H` with `m = E X`, the centered covariance
operator `C = centeredCovariance μ X` is Mathlib's (uncentered)
`ProbabilityTheory.covarianceOperator` of the law of `X - m`. The definition and the positivity of
`C` need neither separability of `H` nor a moment assumption. For `MemLp X 2 μ`, the covariance
identity `⟪C x, y⟫ = E ⟪X - m, x⟫ ⟪X - m, y⟫` holds, also without separability of `H`.

For almost everywhere strongly measurable `X`, the diagonal `⟪C bᵢ, bᵢ⟫` in any Hilbert basis
`(bᵢ)` sums to `E ‖X - m‖²`, which also equals the trace norm of `C`. When this second moment is
infinite, both the diagonal sum and the trace norm are zero by convention.

Here `E` is the integral against `μ`. Compactness, positivity, vanishing outside L²
(`TauCeti.centeredCovariance_of_not_memLp`), the diagonal sum and the trace norm hold for arbitrary
measures. The covariance identity assumes a finite measure. For finite measures and separable `H`,
if `MemLp X 2 μ`, then `X - m` lies almost surely in the closure of the range of `C`.
Translation invariance and vanishing for constants assume a probability measure.

## Main definitions

* `TauCeti.centeredCovariance μ X`: the centered covariance operator.

## Main results

The covariance identity, positivity, compactness, diagonal sum and trace norm need no separability.

* `TauCeti.inner_centeredCovariance`: the covariance identity, and positivity
  (`TauCeti.isPositive_centeredCovariance`).
* `MeasureTheory.MemLp.inner_centeredCovariance_eq_covariance`: `⟪C x, y⟫` is the covariance of
  `⟪x, X⟫` and `⟪y, X⟫`.
* `TauCeti.inner_centeredCovariance_eq_covarianceBilin`: the bilinear form of `C` is Mathlib's
  centered covariance form `ProbabilityTheory.covarianceBilin` of the law of `X`;
  `TauCeti.inner_centeredCovariance_id_eq_covarianceBilin` is the case of the identity on `H`.
* `TauCeti.centeredCovariance_add_const`, `TauCeti.centeredCovariance_const_smul`: invariance under
  translation, and scaling by `a²`.
* `TauCeti.centeredCovariance_map`: the covariance of `X` under the law of `Y` is that of `X ∘ Y`.
* `TauCeti.centeredCovariance_apply`: `C x = E ⟪X - m, x⟫ (X - m)`.
* `TauCeti.integral_rankOne_sub_integral`: `C = E (X - m) ⊗ (X - m)`.
* `TauCeti.centeredCovariance_const`: a constant random element has covariance `0`.
* `TauCeti.centeredCovariance_of_not_memLp`: an almost everywhere measurable random element
  with infinite second moment has centered covariance `0`.
* `TauCeti.centeredCovariance_trace`: for almost everywhere strongly measurable `X`, `C` is compact
  and `∑ᵢ ⟪C bᵢ, bᵢ⟫ = E ‖X - m‖²` for every Hilbert basis `b`.
* `TauCeti.isCompactOperator_centeredCovariance`: compactness without a measurability assumption.
* `TauCeti.hasSum_inner_centeredCovariance`: the diagonal sum on its own.
* `TauCeti.nuclearENorm_centeredCovariance`: the trace norm of `C` is `E ‖X - m‖²`.
* `TauCeti.ae_mem_closure_range_centeredCovariance`: `X - m` lies almost surely in the closure of
  the range of `C`.

## References

* T. Hsing, R. Eubank, *Theoretical Foundations of Functional Data Analysis, with an Introduction
  to Linear Operators*, Wiley, 2015, Theorem 7.2.5, pp. 180–181.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace ENNReal

namespace TauCeti

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- The centered covariance operator of a random element `X` of a Hilbert space: Mathlib's
(uncentered) covariance operator of the law of `X - E X`. -/
def centeredCovariance (X : Ω → H) : H →L[ℝ] H :=
  covarianceOperator (μ.map fun ω ↦ X ω - ∫ ω', X ω' ∂μ)

theorem centeredCovariance_def (X : Ω → H) :
    centeredCovariance μ X = covarianceOperator (μ.map fun ω ↦ X ω - ∫ ω', X ω' ∂μ) :=
  (rfl)

/-- The centered covariance operator is positive (in Mathlib's sense, which includes symmetric),
without any moment assumption. -/
theorem isPositive_centeredCovariance (X : Ω → H) : (centeredCovariance μ X).IsPositive :=
  isPositive_covarianceOperator

/-- The centered covariance operator of `X` under the law of `Y` is that of `X ∘ Y`. In particular
the covariance of a random element is that of its law:
`centeredCovariance (μ.map Y) id = centeredCovariance μ Y`. -/
theorem centeredCovariance_map {Ω' : Type*} [MeasurableSpace Ω'] {Y : Ω → Ω'} {X : Ω' → H}
    (hX : AEStronglyMeasurable X (μ.map Y)) (hY : AEMeasurable Y μ) :
    centeredCovariance (μ.map Y) X = centeredCovariance μ (X ∘ Y) := by
  rw [centeredCovariance_def, centeredCovariance_def, integral_map hY hX,
    AEMeasurable.map_map_of_aemeasurable (hX.aemeasurable.sub_const _) hY, Function.comp_def]
  simp only [Function.comp_apply]

variable [TopologicalSpace.SeparableSpace H]

omit [TopologicalSpace.SeparableSpace H] in
/-- The centered covariance operator vanishes for an almost everywhere measurable random
element with infinite second moment. -/
theorem centeredCovariance_of_not_memLp {X : Ω → H}
    (hm : AEMeasurable X μ) (hX : ¬ MemLp X 2 μ) : centeredCovariance μ X = 0 := by
  set m := ∫ ω, X ω ∂μ with hm'
  rw [centeredCovariance_def, ← hm']
  refine covarianceOperator_of_not_memLp fun h2 ↦ hX ?_
  have hY : AEMeasurable (fun ω ↦ X ω - m) μ :=
    (continuous_sub_right m).measurable.comp_aemeasurable hm
  have hY2 : MemLp (fun ω ↦ X ω - m) 2 μ := (memLp_map_measure_iff h2.aestronglyMeasurable hY).1 h2
  have hXm : AEStronglyMeasurable X μ := by
    simpa using hY2.aestronglyMeasurable.add_const m
  have hid := hXm.aestronglyMeasurable_id_map
  -- Mathlib's uncentering lemma, applied to the law of `X`.
  refine (memLp_map_measure_iff hid hm).1 (memLp_id_of_self_sub_integral ?_)
  rw [integral_map hm (f := fun y ↦ y) hid, ← hm']
  exact (memLp_map_measure_iff (hid.sub aestronglyMeasurable_const) hm).2 hY2

omit [TopologicalSpace.SeparableSpace H] in
/-- The diagonal of the centered covariance operator sums to `E ‖X - m‖²` in every Hilbert
basis. When the second moment of `X - m` is infinite, both sides are `0` by convention. -/
theorem hasSum_inner_centeredCovariance {X : Ω → H} (hX : AEStronglyMeasurable X μ) {ι : Type*}
    (b : HilbertBasis ι ℝ H) :
    HasSum (fun i ↦ ⟪centeredCovariance μ X (b i), b i⟫)
      (∫ ω, ‖X ω - ∫ ω', X ω' ∂μ‖ ^ 2 ∂μ) := by
  rw [centeredCovariance_def]
  exact (hX.sub aestronglyMeasurable_const).hasSum_inner_covarianceOperator_map b

omit [TopologicalSpace.SeparableSpace H] in
/-- **The trace norm of the covariance operator** is `E ‖X - m‖²`. When the second moment of
`X - m` is infinite, both sides are `0` by convention. -/
theorem nuclearENorm_centeredCovariance {X : Ω → H} (hX : AEStronglyMeasurable X μ) :
    (centeredCovariance μ X).nuclearENorm =
      ENNReal.ofReal (∫ ω, ‖X ω - ∫ ω', X ω' ∂μ‖ ^ 2 ∂μ) := by
  rw [centeredCovariance_def]
  exact (hX.sub aestronglyMeasurable_const).nuclearENorm_covarianceOperator_map

omit [TopologicalSpace.SeparableSpace H] in
/-- The centered covariance operator is compact, even without a measurability or moment
assumption on `X`. -/
theorem isCompactOperator_centeredCovariance (X : Ω → H) :
    IsCompactOperator (centeredCovariance μ X) := by
  rw [centeredCovariance_def]
  exact Measure.isCompactOperator_covarianceOperator _

omit [TopologicalSpace.SeparableSpace H] in
/-- **Trace of the covariance operator.** The centered covariance operator of an almost
everywhere strongly measurable random element is compact, and its diagonal sums to
`E ‖X - m‖²` in every Hilbert basis. When the second moment of `X - m` is infinite, both the
diagonal sum and the integral are `0` by convention. -/
theorem centeredCovariance_trace (X : Ω → H) (hX : AEStronglyMeasurable X μ) {ι : Type*}
    (b : HilbertBasis ι ℝ H) :
    IsCompactOperator (centeredCovariance μ X) ∧
      HasSum (fun i ↦ ⟪centeredCovariance μ X (b i), b i⟫)
        (∫ ω, ‖X ω - ∫ ω', X ω' ∂μ‖ ^ 2 ∂μ) :=
  ⟨isCompactOperator_centeredCovariance μ X, hasSum_inner_centeredCovariance μ hX b⟩

variable [IsFiniteMeasure μ]

omit [TopologicalSpace.SeparableSpace H] [CompleteSpace H] in
/-- The law of the centered random element `X - E X` has a finite second moment. -/
theorem memLp_id_map_sub_integral {X : Ω → H} (hX : MemLp X 2 μ) :
    MemLp id 2 (μ.map fun ω ↦ X ω - ∫ ω', X ω' ∂μ) :=
  hX.sub_integral.id_map

omit [TopologicalSpace.SeparableSpace H] in
/-- **The covariance identity**: `⟪C x, y⟫` is the mixed second moment
`E ⟪X - m, x⟫ ⟪X - m, y⟫`. -/
theorem inner_centeredCovariance_apply {X : Ω → H} (hX : MemLp X 2 μ) (x y : H) :
    ⟪centeredCovariance μ X x, y⟫ =
      ∫ ω, ⟪X ω - ∫ ω', X ω' ∂μ, x⟫ * ⟪X ω - ∫ ω', X ω' ∂μ, y⟫ ∂μ := by
  rw [centeredCovariance_def, hX.sub_integral.covarianceOperator_map_inner]
  simp_rw [real_inner_comm x, real_inner_comm y]

omit [TopologicalSpace.SeparableSpace H] in
/-- **The covariance identity** `⟪C x, y⟫ = E ⟪X - m, x⟫ ⟪X - m, y⟫`; the centered covariance
operator is positive, which in Mathlib includes symmetric. -/
theorem inner_centeredCovariance (X : Ω → H) (hX : MemLp X 2 μ) :
    (∀ x y : H, ⟪centeredCovariance μ X x, y⟫ =
      ∫ ω, ⟪X ω - ∫ ω', X ω' ∂μ, x⟫ * ⟪X ω - ∫ ω', X ω' ∂μ, y⟫ ∂μ) ∧
    (centeredCovariance μ X).IsPositive :=
  ⟨inner_centeredCovariance_apply μ hX, isPositive_centeredCovariance μ X⟩

omit [TopologicalSpace.SeparableSpace H] in
/-- **The covariance operator and covariances.** For a random element `X` with a finite second
moment, `⟪C x, y⟫` is the covariance of `⟪x, X⟫` and `⟪y, X⟫`. -/
theorem _root_.MeasureTheory.MemLp.inner_centeredCovariance_eq_covariance {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → H} (hX : MemLp X 2 μ) (x y : H) :
    ⟪centeredCovariance μ X x, y⟫ = cov[fun ω ↦ ⟪x, X ω⟫, fun ω ↦ ⟪y, X ω⟫; μ] := by
  rw [inner_centeredCovariance_apply μ hX, covariance]
  simp_rw [real_inner_comm x, real_inner_comm y, inner_sub_right,
    integral_inner (hX.integrable one_le_two)]

/-- The bilinear form of the centered covariance operator is Mathlib's centered covariance form
`ProbabilityTheory.covarianceBilin` of the law of `X`. Both vanish when the second moment of `X` is
infinite. -/
theorem inner_centeredCovariance_eq_covarianceBilin {X : Ω → H} (hXm : AEMeasurable X μ)
    (x y : H) : ⟪centeredCovariance μ X x, y⟫ = covarianceBilin (μ.map X) x y := by
  by_cases hX : MemLp X 2 μ
  swap
  · rw [centeredCovariance_of_not_memLp μ hXm hX, covarianceBilin_of_not_memLp
      fun h ↦ hX ((memLp_map_measure_iff aestronglyMeasurable_id hXm).1 h)]
    simp
  rw [inner_centeredCovariance_apply μ hX,
    covarianceBilin_apply ((memLp_map_measure_iff aestronglyMeasurable_id hXm).2 hX),
    integral_map hXm (by fun_prop), integral_map hXm aestronglyMeasurable_id]
  simp_rw [id, real_inner_comm x, real_inner_comm y]

/-- The bilinear form of the centered covariance operator of a finite measure `ν` on `H` is
Mathlib's centered covariance form `ProbabilityTheory.covarianceBilin ν`. -/
theorem inner_centeredCovariance_id_eq_covarianceBilin (ν : Measure H) [IsFiniteMeasure ν]
    (x y : H) : ⟪centeredCovariance ν id x, y⟫ = covarianceBilin ν x y := by
  rw [inner_centeredCovariance_eq_covarianceBilin ν aemeasurable_id, Measure.map_id]

/-- The centered covariance operator maps `x` to `E ⟪X - m, x⟫ (X - m)`. -/
theorem centeredCovariance_apply {X : Ω → H} (hX : MemLp X 2 μ) (x : H) :
    centeredCovariance μ X x =
      ∫ ω, ⟪X ω - ∫ ω', X ω' ∂μ, x⟫ • (X ω - ∫ ω', X ω' ∂μ) ∂μ := by
  have hY := hX.sub_integral.aestronglyMeasurable.aemeasurable
  rw [centeredCovariance_def, covarianceOperator_apply (memLp_id_map_sub_integral μ hX),
    integral_map hY (by fun_prop)]
  simp_rw [real_inner_comm x]

/-- The centered covariance operator is the integral of the rank-one operators
`(X - m) ⊗ (X - m)`, that is `x ↦ ⟪X - m, x⟫ • (X - m)`. -/
theorem integral_rankOne_sub_integral {X : Ω → H} (hX : MemLp X 2 μ) :
    ∫ ω, InnerProductSpace.rankOne ℝ (X ω - ∫ ω', X ω' ∂μ) (X ω - ∫ ω', X ω' ∂μ) ∂μ =
      centeredCovariance μ X := by
  have hY := hX.sub_integral
  have hint : Integrable (fun ω ↦
      InnerProductSpace.rankOne ℝ (X ω - ∫ ω', X ω' ∂μ) (X ω - ∫ ω', X ω' ∂μ)) μ :=
    hY.aestronglyMeasurable.integrable_rankOne_self_iff.2 (hY.integrable_norm_pow two_ne_zero)
  ext1 x
  rw [ContinuousLinearMap.integral_apply hint, centeredCovariance_apply μ hX]
  simp only [InnerProductSpace.rankOne_apply]

/-- Scaling a random element by `a` scales its centered covariance operator by `a²`. -/
theorem centeredCovariance_const_smul {X : Ω → H} (hm : AEMeasurable X μ) (a : ℝ) :
    centeredCovariance μ (fun ω ↦ a • X ω) = a ^ 2 • centeredCovariance μ X := by
  rcases eq_or_ne a 0 with rfl | ha
  · ext x
    simp [centeredCovariance_apply μ (memLp_const (0 : H))]
  by_cases hX : MemLp X 2 μ
  swap
  · rw [centeredCovariance_of_not_memLp μ hm hX, smul_zero,
      centeredCovariance_of_not_memLp μ (X := fun ω ↦ a • X ω) (hm.const_smul a) fun h ↦ hX ?_]
    simpa [Pi.smul_def, smul_smul, inv_mul_cancel₀ ha] using h.const_smul a⁻¹
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  rw [inner_centeredCovariance_apply μ (X := fun ω ↦ a • X ω) (hX.const_smul a),
    smul_apply, real_inner_smul_left, inner_centeredCovariance_apply μ hX,
    ← integral_const_mul, integral_smul]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  simp only [← smul_sub, real_inner_smul_left]
  ring

omit [TopologicalSpace.SeparableSpace H] in
/-- The diagonal of the centered covariance operator in direction `x` is the variance
`E ⟪X - m, x⟫²`. -/
theorem inner_centeredCovariance_self {X : Ω → H} (hX : MemLp X 2 μ) (x : H) :
    ⟪centeredCovariance μ X x, x⟫ = ∫ ω, ⟪X ω - ∫ ω', X ω' ∂μ, x⟫ ^ 2 ∂μ := by
  simp_rw [inner_centeredCovariance_apply μ hX, sq]

/-- **Support of a random element.** `X - E X` lies almost surely in the closure of the range of
the centered covariance operator. -/
theorem ae_mem_closure_range_centeredCovariance (X : Ω → H) (hX : MemLp X 2 μ) :
    ∀ᵐ ω ∂μ, X ω - ∫ ω', X ω' ∂μ ∈
      (LinearMap.range (centeredCovariance μ X : H →ₗ[ℝ] H)).topologicalClosure := by
  set C := centeredCovariance μ X
  set K := LinearMap.range (C : H →ₗ[ℝ] H)
  have hY := hX.sub_integral
  -- A vector orthogonal to the range is almost surely orthogonal to `X - m`.
  have horth (v : Kᗮ) : ∀ᵐ ω ∂μ, ⟪(v : H), X ω - ∫ ω', X ω' ∂μ⟫ = 0 := by
    have hCv : ⟪C v, v⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ _) v.property
    rw [inner_centeredCovariance_self μ hX] at hCv
    have hint : Integrable (fun ω ↦ ⟪X ω - ∫ ω', X ω' ∂μ, (v : H)⟫ ^ 2) μ := by
      simpa only [real_inner_comm] using (hY.const_inner (v : H)).integrable_sq
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).1 hCv]
      with ω hω
    rw [real_inner_comm]
    exact pow_eq_zero_iff two_ne_zero |>.1 hω
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense Kᗮ
  filter_upwards [(ae_ball_iff hDc).2 fun v _ ↦ horth v] with ω hω
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
  intro v hv
  exact hDd.induction (P := fun v : Kᗮ ↦ ⟪(v : H), X ω - ∫ ω', X ω' ∂μ⟫ = 0) hω
    (isClosed_eq (by fun_prop) continuous_const) ⟨v, hv⟩

section Probability

variable [IsProbabilityMeasure μ]

/-- A constant random element has centered covariance `0`, unlike its uncentered covariance
operator `x ↦ ⟪x, c⟫ c`. -/
@[simp]
theorem centeredCovariance_const (c : H) : centeredCovariance μ (fun _ ↦ c) = 0 := by
  ext x
  rw [centeredCovariance_apply μ (memLp_const c)]
  simp

omit [TopologicalSpace.SeparableSpace H] [IsFiniteMeasure μ] in
/-- The centered covariance operator is invariant under translation by a constant. -/
@[simp]
theorem centeredCovariance_add_const (X : Ω → H) (c : H) :
    centeredCovariance μ (fun ω ↦ X ω + c) = centeredCovariance μ X := by
  by_cases hX : Integrable X μ
  · simp only [centeredCovariance_def, integral_add hX (integrable_const c), integral_const,
      probReal_univ, one_smul, add_sub_add_right_eq_sub]
  have hXc : ¬ Integrable (fun ω ↦ X ω + c) μ := fun h ↦ hX
    ((integrable_add_const_iff (c := c)).1 h)
  by_cases hm : AEMeasurable X μ
  · rw [centeredCovariance_of_not_memLp μ (hm.add_const c) (fun h ↦ hXc (h.integrable one_le_two)),
      centeredCovariance_of_not_memLp μ hm (fun h ↦ hX (h.integrable one_le_two))]
  · -- Neither map is almost everywhere measurable, so both laws are the same junk value.
    rw [centeredCovariance_def, centeredCovariance_def, integral_undef hX, integral_undef hXc]
    simp only [sub_zero]
    have hmc : ¬ AEMeasurable (fun ω ↦ X ω + c) μ := fun h ↦ hm (by
      simpa using h.sub_const c)
    rw [Measure.map_of_not_aemeasurable_of_ne_zero hm (IsProbabilityMeasure.ne_zero μ),
      Measure.map_of_not_aemeasurable_of_ne_zero hmc (IsProbabilityMeasure.ne_zero μ)]

end Probability

end TauCeti
