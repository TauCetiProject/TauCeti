/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.RandomWalk.Crossing.Scaled

import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.GaltonWatson.KestenStigum
import TauCeti.Probability.Moments.Basic

/-!
# The scaling limit of the crossing times of the Sierpiński gasket

The simple random walk on the level-`n` graph of the gasket needs on average `5 ^ n` steps to go
from the corner `p₀` to `p₁` or `p₂`. This file proves that the crossing time divided by `5 ^ n`
converges in distribution as `n → ∞`, to a law with mean `1`, second moment `8/5` and no atom at
`0` (`exists_tendstoInDistribution_scaledCrossingTime`). So the walk crosses the gasket in a time
of order exactly `5 ^ n`, while the edges of the graph have length `2 ^ (-n)`: this is the time
scaling behind the walk dimension `log 5 / log 2` of the gasket. The convergence is in law only,
since the walks on different levels live on different probability spaces.

The crossing time has the law of generation `n` of the Galton–Watson process with offspring law
`crossingLaw`, of mean `5`. That process divided by `5 ^ n` converges almost surely, and hence in
distribution. Its limit has mean `1`, so by the Kesten–Stigum theorem it vanishes with the
probability of extinction, which is `0` because every individual has at least two children.

The second moment is read off the functional equation `Φ(5 u) = Φ(u)² / (4 - 3 Φ(u))` of the Laplace
transform `Φ` of a limit `Z`. As `E[Z] = 1` and `E[Z²] < ∞`, the expansion
`Φ(u) = 1 - u + E[Z²] u² / 2 + o(u²)` holds as `u → 0⁺`, and comparing the coefficients of `u²` on
the two sides gives `25 E[Z²] / 2 = 16 + 5 E[Z²] / 2`.

## Main results

* `TauCeti.SierpinskiGasket.exists_tendstoInDistribution_scaledCrossingTime`: the scaling limit.
* `MeasureTheory.TendstoInDistribution.integral_sq_eq_of_scaledCrossingTime`,
  `MeasureTheory.TendstoInDistribution.variance_eq_of_scaledCrossingTime`: a limit in distribution
  of the scaled crossing times has second moment `8/5` and variance `3/5`.
* `MeasureTheory.TendstoInDistribution.ae_pos_of_scaledCrossingTime`: it is almost surely positive.

## References

* M. T. Barlow, *Diffusions on fractals*, Lectures on probability theory and statistics
  (Saint-Flour, 1995), Lecture Notes in Math. 1690, Springer, 1998, §2, Proposition 2.17 and (2.11).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability TauCeti.SierpinskiGasket
open scoped Topology

/-! ### Moments of a limit in distribution -/

namespace MeasureTheory.TendstoInDistribution

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}

/-- A limit in distribution of the scaled crossing times has a second moment. -/
theorem memLp_two_of_scaledCrossingTime
    (h : TendstoInDistribution scaledCrossingTime atTop Z
      (fun n ↦ walkLaw n (cornerVertex n 0)) P) :
    MemLp Z 2 P := by
  simpa using h.memLp_comp_of_bound continuous_id (p := 2) (M := Real.toNNReal √(8 / 5))
    (.of_forall fun n ↦ by
      simpa only [ENNReal.ofReal_ofNat, Function.id_comp, ENNReal.ofNNReal_toNNReal] using
        eLpNorm_two_scaledCrossingTime_le n)

/-- **The second moment of the scaling limit.** A limit in distribution of the scaled crossing times
has second moment `8/5`, the limit of their second moments. -/
theorem integral_sq_eq_of_scaledCrossingTime
    (h : TendstoInDistribution scaledCrossingTime atTop Z
      (fun n ↦ walkLaw n (cornerVertex n 0)) P) :
    ∫ ω, Z ω ^ 2 ∂P = 8 / 5 := by
  -- `a u = (Φ(u) - 1 + u) / u ^ 2` tends to half the second moment, for `Φ` the Laplace transform.
  set a : ℝ → ℝ := fun u ↦ ((∫ ω, Real.exp (-(u * Z ω)) ∂P) - 1 + u) / u ^ 2 with ha
  have hlim : Tendsto a (𝓝[>] 0) (𝓝 ((∫ ω, Z ω ^ 2 ∂P) / 2)) := by
    have hexp : Integrable (fun ω ↦ Real.exp (1 * -Z ω)) P := by
      simpa only [one_mul] using TauCeti.MeasureTheory.integrable_exp_neg_of_ae_nonneg
        h.aemeasurable_limit h.ae_nonneg_of_scaledCrossingTime
    simpa [ha, mgf, integral_neg, h.integral_eq_one_of_scaledCrossingTime] using
      TauCeti.tendsto_mgf_sub_sub_div_sq_nhdsGT_zero h.memLp_two_of_scaledCrossingTime.neg
        one_pos hexp
  have hu : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim5 : Tendsto (fun u ↦ a (5 * u)) (𝓝[>] 0) (𝓝 ((∫ ω, Z ω ^ 2 ∂P) / 2)) := by
    refine hlim.comp (tendsto_nhdsWithin_iff.2 ⟨by simpa using hu.const_mul 5, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with u hu0
    exact mul_pos (by norm_num) (mem_Ioi.1 hu0)
  -- The functional equation in terms of `a`, divided by `u ^ 2`.
  have heq : ∀ᶠ u in 𝓝[>] (0 : ℝ), 16 + 5 * a u - 25 * a (5 * u) =
      u * (75 * a (5 * u) + 17 * a u) - u ^ 2 * (75 * (a u * a (5 * u)) + a u ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with u hu0
    have hu0 : 0 < u := hu0
    have hΦ (v : ℝ) (hv : 0 < v) :
        ∫ ω, Real.exp (-(v * Z ω)) ∂P = 1 - v + a v * v ^ 2 := by
      rw [ha]
      field_simp
      ring
    have hle : ∫ ω, Real.exp (-(u * Z ω)) ∂P ≤ 1 :=
      TauCeti.MeasureTheory.integral_exp_neg_le_one_of_ae_nonneg <|
        h.ae_nonneg_of_scaledCrossingTime.mono fun ω hω ↦ mul_nonneg hu0.le hω
    have hfe := h.integral_exp_neg_five_mul_of_scaledCrossingTime hu0.le
    rw [eq_div_iff (by linarith), hΦ u hu0, hΦ (5 * u) (by positivity)] at hfe
    refine mul_left_cancel₀ (pow_pos hu0 2).ne' ?_
    linear_combination -hfe
  have hL := ((hlim.const_mul 5).const_add 16).sub (hlim5.const_mul 25)
  have hR := (hu.mul ((hlim5.const_mul 75).add (hlim.const_mul 17))).sub
    ((hu.pow 2).mul (((hlim.mul hlim5).const_mul 75).add (hlim.pow 2)))
  have := tendsto_nhds_unique (hL.congr' heq) hR
  linarith

/-- A limit in distribution of the scaled crossing times has variance `3/5`. -/
theorem variance_eq_of_scaledCrossingTime
    (h : TendstoInDistribution scaledCrossingTime atTop Z
      (fun n ↦ walkLaw n (cornerVertex n 0)) P) :
    Var[Z; P] = 3 / 5 := by
  rw [variance_eq_sub h.memLp_two_of_scaledCrossingTime, h.integral_eq_one_of_scaledCrossingTime]
  simp only [Pi.pow_apply, h.integral_sq_eq_of_scaledCrossingTime]
  norm_num

end MeasureTheory.TendstoInDistribution

/-! ### Existence of the limit -/

namespace TauCeti.SierpinskiGasket

/-- **The scaling limit of the crossing times.** The crossing time of the level-`n` graph divided by
`5 ^ n`, for the walk started at `p₀`, converges in distribution to a law on `ℝ` with mean `1`,
second moment `8/5` and no atom at `0`. -/
theorem exists_tendstoInDistribution_scaledCrossingTime :
    ∃ ρ : ProbabilityMeasure ℝ,
      TendstoInDistribution scaledCrossingTime atTop id
          (fun n ↦ walkLaw n (cornerVertex n 0)) (ρ : Measure ℝ) ∧
        ∫ x, x ∂(ρ : Measure ℝ) = 1 ∧ ∫ x, x ^ 2 ∂(ρ : Measure ℝ) = 8 / 5 ∧
        (ρ : Measure ℝ) {0} = 0 := by
  -- The Galton–Watson process on path space, divided by `5 ^ n`, converges almost surely to `W`.
  set P := markovChainLaw (Measure.dirac 1) crossingLaw.gwKernel
  have hgw : crossingLaw.IsGaltonWatson (fun n x ↦ x n) P := Measure.isGaltonWatson_coord
  obtain ⟨W, hWm, hW, hmean, hzero, -⟩ := hgw.kestenStigum
    (by rw [offspringMean_crossingLaw]; norm_num) (by simp [offspringMean_crossingLaw])
  rw [offspringMean_crossingLaw, ENNReal.toReal_ofNat] at hW
  have hdiv (n : ℕ) : Measurable fun k : ℕ ↦ (k : ℝ) / 5 ^ n := measurable_of_countable _
  have hlim : TendstoInDistribution scaledCrossingTime atTop id
      (fun n ↦ walkLaw n (cornerVertex n 0)) (P.map W) := by
    refine (tendstoInDistribution_of_ae_tendsto
      (fun n ↦ ((hdiv n).comp (measurable_pi_apply n)).aemeasurable) hWm.aemeasurable hW).congr_map
      (fun n ↦ (measurable_scaledCrossingTime n).aemeasurable) aemeasurable_id
      (.of_forall fun n ↦ ?_) Measure.map_id.symm
    have h := ((hasLaw_map (hdiv n).aemeasurable).fun_comp (hgw.hasLaw n)).map_eq
    have h' := ((hasLaw_map (hdiv n).aemeasurable).fun_comp (hasLaw_untopD_crossingTime n)).map_eq
    rw [funext (scaledCrossingTime_def n)]
    exact h.trans h'.symm
  have hone := hlim.integral_eq_one_of_scaledCrossingTime
  refine ⟨⟨P.map W, inferInstance⟩, hlim, hone,
    hlim.integral_sq_eq_of_scaledCrossingTime, ?_⟩
  -- The mean is `1`, so `W` vanishes with the probability of extinction, which is `0`.
  rw [integral_map hWm.aemeasurable aestronglyMeasurable_id] at hone
  have h0 := hzero.1 (hmean.2 hone)
  rw [Measure.extinctionProb_eq_zero_iff.2 (crossingLaw_singleton_of_lt_two two_pos)] at h0
  rw [ProbabilityMeasure.coe_mk, Measure.map_apply hWm (measurableSet_singleton 0)]
  exact (measureReal_eq_zero_iff).1 h0

end TauCeti.SierpinskiGasket

/-- A limit in distribution of the scaled crossing times is almost surely positive. -/
theorem MeasureTheory.TendstoInDistribution.ae_pos_of_scaledCrossingTime {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (h : TendstoInDistribution scaledCrossingTime atTop Z
      (fun n ↦ walkLaw n (cornerVertex n 0)) P) :
    ∀ᵐ ω ∂P, 0 < Z ω := by
  obtain ⟨ρ, hρ, -, -, h0⟩ := exists_tendstoInDistribution_scaledCrossingTime
  have hlaw : P.map Z = ρ := (tendstoInDistribution_unique _ h hρ).trans Measure.map_id
  rw [← hlaw] at h0
  have hne : ∀ᵐ ω ∂P, Z ω ∉ ({0} : Set ℝ) :=
    ae_of_ae_map h.aemeasurable_limit (measure_eq_zero_iff_ae_notMem.1 h0)
  filter_upwards [h.ae_nonneg_of_scaledCrossingTime, hne] with ω h1 h2
  exact h1.lt_of_ne' h2
