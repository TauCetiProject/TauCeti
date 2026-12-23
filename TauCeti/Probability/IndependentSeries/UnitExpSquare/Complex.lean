/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.IndependentSeries.ChaosMoments.Complex
public import TauCeti.Probability.IndependentSeries.UnitExpSquare

/-!
# Exponential square integrability of phase series

The limit of a series with independent uniform phases in a complex normed space, converging in
any positive finite moment, has every exponential square moment. The target may be incomplete.

Moment convergence transfers to `L²`. The uniform phase law is bounded and admits the
hypercontractive multipliers `4 √(q - 1)` from the second to the `q`-th moment, so the general
criterion for unit series applies.

## Main results

In the namespace `ProbabilityTheory.iIndepFun`:

* `integrable_exp_mul_norm_sq_of_isUnitLaw_of_tendsto_eLpNorm_partialSum_sub`: series with
  independent uniform phases in a complex normed space.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 6.4.4, pp. 36–37.
-/

public section

open MeasureTheory Filter
open TauCeti.Probability (partialSum)
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Exponential square integrability of phase series.** A series with independent uniform
phases in a complex normed space, converging in any positive finite moment, has every
exponential square moment. There is no upper restriction on the rate `δ`. -/
theorem integrable_exp_mul_norm_sq_of_isUnitLaw_of_tendsto_eLpNorm_partialSum_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ν : Measure ℂ} {a : ℕ → Ω → ℂ}
    {S : Ω → E} (hi : iIndepFun a μ) (ha : ∀ i, HasLaw (a i) ν μ) (hν : ν.IsUnitLaw)
    (x : ℕ → E) {p : ℝ} (hp : 0 < p)
    (h : Tendsto (fun n ↦ eLpNorm
      (partialSum (fun i ω ↦ a i ω • x i) n - S) (.ofReal p) μ) atTop (𝓝 0)) (δ : ℝ) :
    Integrable (fun ω ↦ Real.exp (δ * ‖S ω‖ ^ 2)) μ := by
  have := hi.isProbabilityMeasure
  have : IsProbabilityMeasure ν := (ha 0).isProbabilityMeasure_iff.1 inferInstance
  obtain ⟨-, h2⟩ :=
    hi.memLp_and_tendsto_eLpNorm_partialSum_sub_of_isUnitLaw_or_isStandardGaussianLaw ha
      (.inl hν) x hp two_pos h
  refine hi.integrable_exp_mul_norm_sq_of_momentBound_of_tendsto_eLpNorm_partialSum_sub ha
    hν.memLp_id_top 4 (fun q hq ↦ ?_) x (by simpa only [ENNReal.ofReal_ofNat] using h2) δ
  have hb := TauCeti.momentBound_four_mul_sqrt_of_isUnitLaw_or_isStandardGaussianLaw (E := E)
    (.inl hν) one_lt_two hq
  rwa [ENNReal.ofReal_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, div_one] at hb

end ProbabilityTheory.iIndepFun
