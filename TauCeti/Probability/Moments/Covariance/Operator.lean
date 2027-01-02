/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.CovarianceBilin
public import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic
import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
import TauCeti.MeasureTheory.Function.Lp.SequenceValued.Integral

/-!
# The trace of the covariance operator of a law

Mathlib's `ProbabilityTheory.covarianceOperator ν` is the uncentered covariance operator of a
measure `ν` on a real Hilbert space, and is `0` if the second moment of `ν` is infinite. For the law
`ν = μ.map Y` of a random element `Y`, the covariance identity
`⟪C x, y⟫ = ∫ ⟪x, Y⟫ ⟪y, Y⟫ dμ` holds under `MemLp Y 2 μ`. The trace formulas require only
`AEStronglyMeasurable Y μ`. The measure need not be finite and the space need not be separable.
If the second moment of `Y` is infinite, both sides of the trace formula are `0` by convention.

## Main results

* `MeasureTheory.MemLp.covarianceOperator_map_inner`: the covariance identity.
* `MeasureTheory.MemLp.covarianceOperator_map_clm_comp`: the image `B Y` under a continuous linear
  map has covariance operator `B C B†`.
* `AEMeasurable.covarianceOperator_map_of_not_memLp`: the operator vanishes outside L².
* `MeasureTheory.AEStronglyMeasurable.hasSum_inner_covarianceOperator_map`: the diagonal of `C`
  in a Hilbert basis sums to `∫ ‖Y‖² dμ`.
* `MeasureTheory.AEStronglyMeasurable.nuclearENorm_covarianceOperator_map`: the trace norm of
  `C` is `∫ ‖Y‖² dμ`.
* `MeasureTheory.Measure.isCompactOperator_covarianceOperator`: compactness for every measure.

## References

* T. Hsing, R. Eubank, *Theoretical Foundations of Functional Data Analysis, with an Introduction
  to Linear Operators*, Wiley, 2015, Theorem 7.2.5, pp. 180–181.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → H}

/-- **The covariance identity** for the uncentered covariance operator of the law of a square
integrable random element `Y`: its bilinear form is `∫ ⟪x, Y⟫ ⟪y, Y⟫ dμ`. -/
theorem MeasureTheory.MemLp.covarianceOperator_map_inner (hY : MemLp Y 2 μ) (x y : H) :
    ⟪covarianceOperator (μ.map Y) x, y⟫ = ∫ ω, ⟪x, Y ω⟫ * ⟪y, Y ω⟫ ∂μ := by
  have hm := hY.aestronglyMeasurable
  rw [covarianceOperator_inner
      ((memLp_map_measure_iff hm.aestronglyMeasurable_id_map hm.aemeasurable).2 hY),
    integral_map hm.aemeasurable (by fun_prop)]

/-- The uncentered covariance operator of the law of the image `B Y` of a square integrable random
element `Y` under a continuous linear map is `B C B†`, where `C` is that of the law of `Y`. -/
theorem MeasureTheory.MemLp.covarianceOperator_map_clm_comp {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℝ H'] [CompleteSpace H'] [MeasurableSpace H'] [BorelSpace H']
    (hY : MemLp Y 2 μ) (B : H →L[ℝ] H') :
    covarianceOperator (μ.map fun ω ↦ B (Y ω)) =
      B ∘L covarianceOperator (μ.map Y) ∘L B.adjoint := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  have hBY : MemLp (fun ω ↦ B (Y ω)) 2 μ := B.comp_memLp' hY
  rw [hBY.covarianceOperator_map_inner, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right,
    hY.covarianceOperator_map_inner]
  simp_rw [ContinuousLinearMap.adjoint_inner_left]

/-- The uncentered covariance operator of the law of an almost everywhere measurable random
element outside L² is zero. -/
theorem AEMeasurable.covarianceOperator_map_of_not_memLp (hm : AEMeasurable Y μ)
    (hY : ¬ MemLp Y 2 μ) : covarianceOperator (μ.map Y) = 0 :=
  covarianceOperator_of_not_memLp fun h ↦ hY (h.comp_of_map hm)

namespace MeasureTheory.AEStronglyMeasurable

/-- The diagonal of the uncentered covariance operator of the law of `Y` sums to `∫ ‖Y‖² dμ` in
every Hilbert basis. When the second moment of `Y` is infinite, both sides are `0` by convention. -/
theorem hasSum_inner_covarianceOperator_map (hm : AEStronglyMeasurable Y μ) {ι : Type*}
    (b : HilbertBasis ι ℝ H) :
    HasSum (fun i ↦ ⟪covarianceOperator (μ.map Y) (b i), b i⟫) (∫ ω, ‖Y ω‖ ^ 2 ∂μ) := by
  by_cases h2 : MemLp Y 2 μ
  swap
  · have hint : ¬ Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ :=
      fun h ↦ h2 ((memLp_two_iff_integrable_sq_norm hm).2 h)
    simp [hm.aemeasurable.covarianceOperator_map_of_not_memLp h2, integral_undef hint]
  have hrepr := h2.continuousLinearMap_comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap
  simpa only [h2.covarianceOperator_map_inner, ← sq, Function.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    b.repr_apply_apply, b.repr.norm_map] using hrepr.hasSum_integral_sq_eval

/-- **The trace norm of the uncentered covariance operator** of the law of `Y` is `∫ ‖Y‖² dμ`. When
the second moment of `Y` is infinite, both sides are `0` by convention. -/
theorem nuclearENorm_covarianceOperator_map (hm : AEStronglyMeasurable Y μ) :
    (covarianceOperator (μ.map Y)).nuclearENorm = ENNReal.ofReal (∫ ω, ‖Y ω‖ ^ 2 ∂μ) := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ H
  have hC : (covarianceOperator (μ.map Y)).IsPositive :=
    (ContinuousLinearMap.isPositive_toLinearMap_iff _).mp isPositive_covarianceOperator
  have hsum := hm.hasSum_inner_covarianceOperator_map b
  simp_rw [hC.nuclearENorm_eq_tsum_inner b, RCLike.re_to_real]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hC.inner_nonneg_left _) hsum.summable, hsum.tsum_eq]

end MeasureTheory.AEStronglyMeasurable

/-- The uncentered covariance operator is compact for every measure on a real Hilbert space. -/
theorem MeasureTheory.Measure.isCompactOperator_covarianceOperator (ν : Measure H) :
    IsCompactOperator (covarianceOperator ν) := by
  by_cases h : MemLp id 2 ν
  · apply ContinuousLinearMap.isCompactOperator_of_nuclearENorm_ne_top
    have hnorm := h.aestronglyMeasurable.nuclearENorm_covarianceOperator_map
    rw [Measure.map_id] at hnorm
    rw [hnorm]
    exact ENNReal.ofReal_ne_top
  rw [covarianceOperator_of_not_memLp h]
  exact isCompactOperator_zero
