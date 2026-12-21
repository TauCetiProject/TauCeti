/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.IndependentSeries.ChaosMoments.Complex
public import TauCeti.Probability.Moments.ExpSquare
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Probability.RandomSums.Realization

/-!
# Exponential square integrability of unit series

Let the coefficients of a random series be independent with a common essentially bounded law
that admits the moment multipliers `K √(q - 1)` from the second to the `q`-th moment, for every
`q ≥ 2`. If the series converges in `L²`, its limit has every exponential square moment.
Real signs admit these multipliers with `K = 1`, and uniform phases with `K = 4`. In particular,
the limit of a series with independent uniform phases in a complex normed space, converging in
any positive finite moment, has every exponential square moment. The target may be incomplete.

Hypercontractivity passes from finite interval sums to each remaining tail of the series, whose
second moment tends to zero. Thus any prescribed exponential square moment is finite for a
sufficiently late tail. The finite initial sum is essentially bounded and can be absorbed into a
constant in the exponent.

## Main results

All in the namespace `ProbabilityTheory.iIndepFun`:

* `integrable_exp_mul_norm_sq_of_momentBound_of_tendsto_eLpNorm_partialSum_sub`: the general
  criterion for an essentially bounded coefficient law with hypercontractive multipliers.
* `integrable_exp_mul_norm_sq_of_isUnitLaw_of_tendsto_eLpNorm_partialSum_sub`: series with
  independent uniform phases in a complex normed space.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 6.4.4, pp. 36–37.
-/

public section

open MeasureTheory Filter
open TauCeti.Probability (partialSum partialSum_sub_partialSum)
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

section MomentBound

variable {𝕜 E : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {ν : Measure 𝕜} {a : ℕ → Ω → 𝕜} {S : Ω → E}

/-- Let the coefficients `aᵢ` be independent with a common essentially bounded law `ν` that
admits the moment multipliers `K √(q - 1)` from the second to the `q`-th moment for every
`2 ≤ q`. If the series `∑ aᵢ xᵢ` converges to `S` in `L²`, then `exp (δ ‖S‖²)` is integrable for
every real `δ`. -/
theorem integrable_exp_mul_norm_sq_of_momentBound_of_tendsto_eLpNorm_partialSum_sub
    (hi : iIndepFun a μ) (ha : ∀ i, HasLaw (a i) ν μ) (hm : MemLp (id : 𝕜 → 𝕜) ∞ ν) (K : ℝ≥0)
    (hb : ∀ q : ℝ, 2 ≤ q → TauCeti.MomentBound ν E (.ofReal q) 2 (K * (√(q - 1)).toNNReal))
    (x : ℕ → E)
    (h : Tendsto (fun n ↦ eLpNorm
      (partialSum (fun i ω ↦ a i ω • x i) n - S) 2 μ) atTop (𝓝 0)) (δ : ℝ) :
    Integrable (fun ω ↦ Real.exp (δ * ‖S ω‖ ^ 2)) μ := by
  have := hi.isProbabilityMeasure
  have : IsProbabilityMeasure ν := (ha 0).isProbabilityMeasure_iff.1 inferInstance
  have hf (n : ℕ) : MemLp (partialSum (fun i ω ↦ a i ω • x i) n) ∞ μ :=
    TauCeti.Probability.memLp_partialSum fun i _ ↦ by
      simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply] using
        (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).comp_memLp' ((ha i).memLp hm)
  apply integrable_exp_mul_norm_sq_of_tendsto_eLpNorm_sub_of_bounded
    (f := fun n ↦ partialSum (fun i ω ↦ a i ω • x i) n)
    (fun n ↦ (hf n).aestronglyMeasurable) prob_le_one
    (fun n ↦ ⟨_, ae_le_lpNorm_exponent_top (hf n)⟩) K ?_ h δ
  intro n k hk
  filter_upwards [eventually_ge_atTop n] with m hnm
  -- The increment is a finite sum with independent coefficients of law `ν`.
  have heq : partialSum (fun i ω ↦ a i ω • x i) m - partialSum (fun i ω ↦ a i ω • x i) n =
      fun ω ↦ ∑ i ∈ Finset.Ico n m, a i ω • x i := by
    ext ω
    exact partialSum_sub_partialSum _ hnm ω
  have he (r : ℝ≥0∞) : eLpNorm (fun ω ↦ ∑ i ∈ Finset.Ico n m, a i ω • x i) r μ =
      ν.lawNorm r (fun i : Finset.Ico n m ↦ x i) := by
    simpa only [← Finset.sum_coe_sort (Finset.Ico n m), Finset.restrict_def] using
      (hi.restrict (Finset.Ico n m)).eLpNorm_sum_smul_eq_lawNorm (fun i ↦ ha i) r
        (fun i : Finset.Ico n m ↦ x i)
  have hk' : (2 : ℝ) ≤ 2 * k := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hexp : ENNReal.ofReal (2 * k) = 2 * k := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  have hbound := (hb (2 * k) hk').eLpNorm_sum_smul_le (fun i : Finset.Ico n m ↦ x i)
  rw [hexp, ENNReal.coe_mul, ENNReal.ofNNReal_toNNReal] at hbound
  rw [heq, he, he, Measure.lawNorm_def, Measure.lawNorm_def]
  exact hbound

end MomentBound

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
