/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.IndependentSeries.PartialSum
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete
import Mathlib.Analysis.PSeries
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.MillsRatio

/-!
# A Gaussian series detecting copies of `c₀`

Let `gⱼ` be standard real Gaussian variables and let `eⱼ` be the coordinate vectors of `c₀`.
The vectors `eⱼ / √log (j + 2)` give a Gaussian series whose truncations are bounded in every
`Lᵖ`, `p < ∞`, but which does not converge in probability. Indeed, the supremum of
`|gⱼ| / √log (j + 2)` has finite moments of every order, while for independent `gⱼ` the
probabilities `P(|gⱼ| > √log (j + 2))` have a divergent sum. Since the norm of a finite sum
of coordinate vectors is the maximum of the coefficient moduli, the increments of the series
stay large with probability tending to one.

A bounded-below continuous linear map `T : C₀(ℕ, 𝕜) →L[𝕜] X` carries this witness into `X`.
Consequently, if on some probability space carrying an independent standard Gaussian sequence
every Gaussian series in `X` with uniformly bounded `Lᵖ` truncations converges in `Lᵖ`, then
`X` contains no copy of `c₀`. The Gaussian coefficients are real and act through the real
scalars of `𝕜`.

## Main results

* `TauCeti.Probability.lintegral_iSup_ofReal_abs_div_sqrt_log_rpow_lt_top`: for standard
  Gaussians `gⱼ`, independent or not, `supⱼ |gⱼ| / √log (j + 2)` has finite moments of every
  nonnegative order.
* `TauCeti.Probability.iSup_eLpNorm_partialSum_smul_map_single_lt_top`: the truncations of the
  series `∑ gⱼ T(eⱼ / √log (j + 2))` are uniformly bounded in `Lᵖ` for every finite `p`.
* `TauCeti.Probability.not_tendstoInMeasure_partialSum_smul_map_single`: for independent
  Gaussians and bounded-below `T`, the series does not converge in probability.
* `TauCeti.Probability.forall_not_antilipschitzWith_of_forall_tendsto_eLpNorm`: if every
  Gaussian series with uniformly bounded `Lᵖ` truncations converges in `Lᵖ`, then there is no
  bounded-below continuous linear map from `C₀(ℕ, 𝕜)`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Corollary 6.4.12, p. 42.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Appendix E, Lemma E.1.3, p. 487, Definition E.2.3, p. 497, and
  Lemma E.2.18, p. 506.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Real ZeroAtInftyContinuousMap
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace TauCeti.Probability

section Scalar

/-- The logarithmic scale `log (j + 2)` is at least `log 2`. -/
private lemma log_two_le_log_add_two (j : ℕ) : Real.log 2 ≤ Real.log (j + 2) :=
  Real.log_le_log two_pos (by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)])

private lemma log_add_two_pos (j : ℕ) : 0 < Real.log (j + 2) :=
  (Real.log_pos one_lt_two).trans_le (log_two_le_log_add_two j)

/-- Above three times the logarithmic scale, a normalized power is controlled by the summable
weight `(j + 2) ^ (-9/5)` times a function integrable against the standard Gaussian. -/
private lemma rpow_abs_div_sqrt_log_le {q : ℝ} (hq : 0 ≤ q) (j : ℕ) {x : ℝ}
    (hx : 3 < |x| / √(Real.log (j + 2))) :
    (|x| / √(Real.log (j + 2))) ^ q ≤
      ((j : ℝ) + 2) ^ (-(9 / 5 : ℝ)) *
        ((√(Real.log 2))⁻¹ ^ q * (|x| ^ q * Real.exp (x ^ 2 / 5))) := by
  have hL := log_add_two_pos j
  have hsL : 0 < √(Real.log (j + 2)) := Real.sqrt_pos.2 hL
  have hx2 : 9 * Real.log (j + 2) < x ^ 2 := by
    rw [lt_div_iff₀ hsL] at hx
    have h := mul_self_lt_mul_self (by positivity) hx
    nlinarith [Real.sq_sqrt hL.le, sq_abs x]
  have hw : 1 ≤ ((j : ℝ) + 2) ^ (-(9 / 5 : ℝ)) * Real.exp (x ^ 2 / 5) := by
    rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
    exact Real.one_le_exp (by linarith)
  have hdiv : (|x| / √(Real.log (j + 2))) ^ q ≤ (√(Real.log 2))⁻¹ ^ q * |x| ^ q := by
    rw [div_eq_mul_inv, Real.mul_rpow (abs_nonneg x) (by positivity), mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) (inv_anti₀
      (Real.sqrt_pos.2 (Real.log_pos one_lt_two)) (Real.sqrt_le_sqrt
        (log_two_le_log_add_two j))) hq) (by positivity)
  calc (|x| / √(Real.log (j + 2))) ^ q
      ≤ (√(Real.log 2))⁻¹ ^ q * |x| ^ q *
          (((j : ℝ) + 2) ^ (-(9 / 5 : ℝ)) * Real.exp (x ^ 2 / 5)) :=
        hdiv.trans (le_mul_of_one_le_right (by positivity) hw)
    _ = _ := by ring

/-- The function `|x| ^ q exp (x² / 5)` is integrable against the standard Gaussian. -/
private lemma integrable_abs_rpow_mul_exp_sq_div_five {q : ℝ} (hq : 0 < q) :
    Integrable (fun x : ℝ ↦ |x| ^ q * Real.exp (x ^ 2 / 5)) (gaussianReal 0 1) := by
  have h₁ : MemLp (fun x : ℝ ↦ |x| ^ q) 2 (gaussianReal 0 1) := by
    have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) (ENNReal.ofReal (2 * q))
      ENNReal.ofReal_ne_top).norm_rpow_div (q := ENNReal.ofReal q)
      (Or.inr (by simpa using hq)) ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
      ENNReal.mul_div_cancel_right (by simpa using hq) ENNReal.ofReal_ne_top] at h
    simpa [ENNReal.toReal_ofReal hq.le] using h
  have h₂ : MemLp (fun x : ℝ ↦ Real.exp (x ^ 2 / 5)) 2 (gaussianReal 0 1) := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    have h := (mem_integrableExpSet_mul_sq_gaussianReal_iff 1 (2 / 5)).2 (by norm_num)
    refine (integrable_of_mem_integrableExpSet h).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← Real.exp_natCast_mul]
    ring_nf
  exact h₁.integrable_mul h₂

/-- The standard Gaussian upper tail at `√log (j + 2)` is at least a fixed multiple of
`1 / (j + 2)`. -/
private lemma inv_mul_inv_le_one_sub_cdf (j : ℕ) :
    (2 * √(2 * π))⁻¹ * ((j : ℝ) + 2)⁻¹ ≤
      1 - cdf (gaussianReal 0 1) (√(Real.log (j + 2))) := by
  set n : ℝ := (j : ℝ) + 2 with hn_def
  have hn : 2 ≤ n := by simp [hn_def]
  have hL : 0 < Real.log n := Real.log_pos (by linarith [hn])
  set x := √(Real.log n) with hx_def
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hφ : gaussianPDFReal 0 1 x = (√(2 * π))⁻¹ * (√n)⁻¹ := by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, hx_def, Real.sq_sqrt hL.le]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith), Real.rpow_def_of_pos (by linarith)]
    ring_nf
  have hR : (x + 1)⁻¹ ≤ millsRatio x := by
    refine le_of_lt (lt_of_le_of_lt ?_ (sqrt_sq_add_four_sub_div_two_lt_millsRatio x))
    have hy : 0 ≤ (x + 1)⁻¹ := by positivity
    have hy1 : (x + 1)⁻¹ * (x + 1) = 1 := inv_mul_cancel₀ (by positivity)
    have hy2 : (x + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h : x + 2 * (x + 1)⁻¹ ≤ √(x ^ 2 + 4) :=
      (Real.le_sqrt (by positivity) (by positivity)).2 (by nlinarith)
    linarith
  have hx1 : x + 1 ≤ 2 * √n := by
    have h₁ : x ≤ √n :=
      Real.sqrt_le_sqrt (by linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)])
    have h₂ : 1 ≤ √n := Real.one_le_sqrt.2 (by linarith)
    linarith
  rw [← millsRatio_mul_gaussianPDFReal, hφ]
  calc (2 * √(2 * π))⁻¹ * n⁻¹ = (2 * √n)⁻¹ * ((√(2 * π))⁻¹ * (√n)⁻¹) := by
        rw [show n⁻¹ = (√n)⁻¹ * (√n)⁻¹ by
          rw [← mul_inv, Real.mul_self_sqrt (by linarith)]]
        ring
    _ ≤ (x + 1)⁻¹ * ((√(2 * π))⁻¹ * (√n)⁻¹) := by gcongr
    _ ≤ millsRatio x * ((√(2 * π))⁻¹ * (√n)⁻¹) := by gcongr

/-- A standard Gaussian stays within its logarithmic scale `√log (j + 2)` with probability at
most `exp (-c / (j + 2))`, where `c = 1 / (2 √(2π))`. -/
private lemma gaussianReal_abs_div_sqrt_log_le_one_le (j : ℕ) :
    gaussianReal 0 1 {x | |x| / √(Real.log (j + 2)) ≤ 1} ≤
      ENNReal.ofReal (Real.exp (-((2 * √(2 * π))⁻¹ * ((j : ℝ) + 2)⁻¹))) := by
  have hsL : 0 < √(Real.log (j + 2)) := Real.sqrt_pos.2 (log_add_two_pos j)
  calc gaussianReal 0 1 {x | |x| / √(Real.log (j + 2)) ≤ 1}
      ≤ gaussianReal 0 1 (Set.Iic (√(Real.log (j + 2)))) := by
        refine measure_mono fun x hx ↦ ?_
        rw [Set.mem_ofPred_eq, div_le_one hsL] at hx
        exact (le_abs_self x).trans hx
    _ = ENNReal.ofReal (cdf (gaussianReal 0 1) (√(Real.log (j + 2)))) := by
        rw [cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        linarith [inv_mul_inv_le_one_sub_cdf j,
          Real.add_one_le_exp (-((2 * √(2 * π))⁻¹ * ((j : ℝ) + 2)⁻¹))]

/-- The part of the `q`-th power of a normalized standard Gaussian above three times its
logarithmic scale has expectation at most the summable weight `(j + 2) ^ (-9/5)` times a fixed
Gaussian integral. -/
private lemma lintegral_indicator_rpow_abs_div_sqrt_log_le {q : ℝ} (hq : 0 ≤ q) (j : ℕ) :
    ∫⁻ x, {x | 3 < |x| / √(Real.log (j + 2))}.indicator
        (fun x ↦ ENNReal.ofReal ((|x| / √(Real.log (j + 2))) ^ q)) x ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (((j : ℝ) + 2) ^ (-(9 / 5 : ℝ))) *
        ∫⁻ x, ENNReal.ofReal ((√(Real.log 2))⁻¹ ^ q * (|x| ^ q * Real.exp (x ^ 2 / 5)))
          ∂gaussianReal 0 1 := by
  rw [← lintegral_const_mul _ (Measurable.ennreal_ofReal (by fun_prop))]
  refine lintegral_mono fun x ↦ ?_
  by_cases hx : 3 < |x| / √(Real.log (j + 2))
  · rw [Set.indicator_of_mem (show x ∈ {x | 3 < |x| / √(Real.log (j + 2))} from hx),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (rpow_abs_div_sqrt_log_le hq j hx)
  · simp [hx]

/-- The weights `(j + 2) ^ (-9/5)` are summable. -/
private lemma summable_add_two_rpow_neg_nine_div_five :
    Summable fun j : ℕ ↦ ((j : ℝ) + 2) ^ (-(9 / 5 : ℝ)) := by
  refine ((summable_nat_add_iff 2).2 (Real.summable_nat_rpow_inv.2
    (by norm_num : (1 : ℝ) < 9 / 5))).congr fun j ↦ ?_
  rw [Real.rpow_neg (by positivity)]
  push_cast
  rfl

/-- The harmonic tails `∑_{m ≤ j < n} 1 / (j + 2)` diverge as `n → ∞`. -/
private lemma tendsto_sum_Ico_inv_add_two (m : ℕ) :
    Tendsto (fun n ↦ ∑ j ∈ Ico m n, ((j : ℝ) + 2)⁻¹) atTop atTop := by
  have hdiv : Tendsto (fun n ↦ ∑ j ∈ range n, ((j : ℝ) + 2)⁻¹) atTop atTop := by
    refine (not_summable_iff_tendsto_nat_atTop_of_nonneg fun j ↦ by positivity).1 fun hs ↦ ?_
    refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).1 ?_)
    simpa [add_comm] using hs
  refine (tendsto_atTop_add_const_right _ (-∑ j ∈ range m, ((j : ℝ) + 2)⁻¹) hdiv).congr'
    (eventually_atTop.2 ⟨m, fun n hn ↦ ?_⟩)
  dsimp only
  rw [Finset.sum_Ico_eq_sub _ hn]
  ring

end Scalar

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g : ℕ → Ω → ℝ}

/-- For standard real Gaussians `gⱼ`, independent or not, the supremum of the normalized
moduli `|gⱼ| / √log (j + 2)` has a finite moment of every nonnegative order `q`. -/
theorem lintegral_iSup_ofReal_abs_div_sqrt_log_rpow_lt_top
    (hg : ∀ j, HasLaw (g j) (gaussianReal 0 1) P) {q : ℝ} (hq : 0 ≤ q) :
    ∫⁻ ω, (⨆ j : ℕ, ENNReal.ofReal (|g j ω| / √(Real.log (j + 2)))) ^ q ∂P < ∞ := by
  have := (hg 0).isProbabilityMeasure
  rcases hq.eq_or_lt with rfl | hq'
  · simp
  set h : ℕ → ℝ → ℝ≥0∞ := fun j ↦ {x | 3 < |x| / √(Real.log (j + 2))}.indicator
    fun x ↦ ENNReal.ofReal ((|x| / √(Real.log (j + 2))) ^ q) with hh
  set D := ∫⁻ x, ENNReal.ofReal ((√(Real.log 2))⁻¹ ^ q * (|x| ^ q * Real.exp (x ^ 2 / 5)))
    ∂gaussianReal 0 1
  have hmeas (j : ℕ) : Measurable (h j) :=
    (Measurable.ennreal_ofReal (by fun_prop)).indicator
      (measurableSet_lt measurable_const (by fun_prop))
  -- Pointwise, the `q`-th power of the supremum is at most `3 ^ q` plus the large terms.
  have hpt (ω : Ω) : (⨆ j : ℕ, ENNReal.ofReal (|g j ω| / √(Real.log (j + 2)))) ^ q ≤
      3 ^ q + ∑' j, h j (g j ω) := by
    rw [ENNReal.iSup_rpow_of_nonneg hq]
    refine iSup_le fun j ↦ ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq]
    by_cases hj : 3 < |g j ω| / √(Real.log (j + 2))
    · refine le_add_left (le_trans (le_of_eq ?_) (le_tsum _ j))
      simp [hh, Set.indicator_of_mem (show g j ω ∈ {x | 3 < |x| / √(Real.log (j + 2))} from hj)]
    · refine le_add_right ?_
      rw [← ENNReal.ofReal_ofNat 3, ENNReal.ofReal_rpow_of_nonneg (by norm_num) hq]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) (not_lt.1 hj) hq)
  have hD : D < ∞ :=
    ((integrable_abs_rpow_mul_exp_sq_div_five hq').const_mul _).lintegral_lt_top
  have hw : ∑' j : ℕ, ENNReal.ofReal (((j : ℝ) + 2) ^ (-(9 / 5 : ℝ))) < ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity)
      summable_add_two_rpow_neg_nine_div_five]
    exact ENNReal.ofReal_lt_top
  calc ∫⁻ ω, (⨆ j : ℕ, ENNReal.ofReal (|g j ω| / √(Real.log (j + 2)))) ^ q ∂P
      ≤ ∫⁻ ω, (3 ^ q + ∑' j, h j (g j ω)) ∂P := lintegral_mono hpt
    _ = 3 ^ q + ∑' j, ∫⁻ ω, h j (g j ω) ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_tsum (f := fun j ω ↦ h j (g j ω))
            fun j ↦ (hmeas j).comp_aemeasurable (hg j).aemeasurable]
    _ ≤ 3 ^ q + ∑' j : ℕ, ENNReal.ofReal (((j : ℝ) + 2) ^ (-(9 / 5 : ℝ))) * D := by
        gcongr with j
        rw [(hg j).lintegral_comp (hmeas j).aemeasurable]
        exact lintegral_indicator_rpow_abs_div_sqrt_log_le hq j
    _ < ∞ := by
        rw [ENNReal.tsum_mul_right]
        exact ENNReal.add_lt_top.2 ⟨ENNReal.rpow_lt_top_of_nonneg hq (by simp),
          ENNReal.mul_lt_top hw hD⟩

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A finite sum of real multiples of the images `T (eⱼ / √log (j + 2))` is the image of the
corresponding finite sum of coordinate vectors. -/
private lemma sum_smul_map_single (T : C₀(ℕ, 𝕜) →L[𝕜] X) (s : Finset ℕ) (a : ℕ → ℝ) :
    ∑ j ∈ s, (a j : 𝕜) • T (single j (√(Real.log (j + 2)) : 𝕜)⁻¹) =
      T (∑ j ∈ s, single j ((a j / √(Real.log (j + 2)) : ℝ) : 𝕜)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← map_smul, ← single_smul, smul_eq_mul, div_eq_mul_inv, RCLike.ofReal_mul,
    RCLike.ofReal_inv]

/-- For standard real Gaussians `gⱼ` and any continuous linear `T : C₀(ℕ, 𝕜) →L[𝕜] X`, the
partial sums of `∑ gⱼ T(eⱼ / √log (j + 2))` are uniformly bounded in `Lᵖ` for every finite
`p`. No independence is needed. -/
theorem iSup_eLpNorm_partialSum_smul_map_single_lt_top (T : C₀(ℕ, 𝕜) →L[𝕜] X)
    (hg : ∀ j, HasLaw (g j) (gaussianReal 0 1) P) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    ⨆ n, eLpNorm (partialSum (fun j ω ↦ (g j ω : 𝕜) • T (single j (√(Real.log (j + 2)) : 𝕜)⁻¹))
      n) p P < ∞ := by
  have hmeas (n : ℕ) : AEStronglyMeasurable (partialSum (fun j ω ↦ (g j ω : 𝕜) •
      T (single j (√(Real.log (j + 2)) : 𝕜)⁻¹)) n) P :=
    aestronglyMeasurable_partialSum fun j _ ↦
      ((RCLike.continuous_ofReal.comp_aestronglyMeasurable
        (hg j).aemeasurable.aestronglyMeasurable)).smul_const _
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [eLpNorm_exponent_zero (hmeas _)]
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  set Y : Ω → ℝ≥0∞ := fun ω ↦ ⨆ j : ℕ, ENNReal.ofReal (|g j ω| / √(Real.log (j + 2)))
  have hpt (n : ℕ) (ω : Ω) : ‖partialSum (fun j ω ↦ (g j ω : 𝕜) •
      T (single j (√(Real.log (j + 2)) : 𝕜)⁻¹)) n ω‖ₑ ≤ ‖T‖ₑ * Y ω := by
    rw [partialSum_apply, sum_smul_map_single]
    refine T.le_opENorm_of_le ?_
    rw [eNorm_eq_nnNorm, nnnorm_sum_single, ENNReal.coe_finset_sup]
    refine Finset.sup_le fun j _ ↦ le_iSup_of_le j (le_of_eq ?_)
    rw [← eNorm_eq_nnNorm, ← ofReal_norm, RCLike.norm_ofReal, abs_div,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  have hB : ∫⁻ ω, (‖T‖ₑ * Y ω) ^ p.toReal ∂P < ∞ := by
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le eNorm_ne_top)]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq.le eNorm_ne_top)
      (lintegral_iSup_ofReal_abs_div_sqrt_log_rpow_lt_top hg hq.le)
  refine lt_of_le_of_lt (iSup_le fun n ↦ ?_) (ENNReal.rpow_lt_top_of_nonneg
    (x := (∫⁻ ω, (‖T‖ₑ * Y ω) ^ p.toReal ∂P)) (y := 1 / p.toReal) (by positivity) hB.ne)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hmeas n)]
  gcongr with ω
  exact hpt n ω

/-- By independence, the probability that every normalized coefficient
`|gⱼ| / √log (j + 2)` with `m ≤ j < n` is at most one tends to zero as `n → ∞`. -/
private lemma tendsto_measure_iInter_Ico_abs_div_sqrt_log_le_one (hind : iIndepFun g P)
    (hg : ∀ j, HasLaw (g j) (gaussianReal 0 1) P) (m : ℕ) :
    Tendsto (fun n ↦ P (⋂ j ∈ Ico m n, g j ⁻¹' {x | |x| / √(Real.log (j + 2)) ≤ 1})) atTop
      (𝓝 0) := by
  set c : ℝ := (2 * √(2 * π))⁻¹
  have hle (n : ℕ) : P (⋂ j ∈ Ico m n, g j ⁻¹' {x | |x| / √(Real.log (j + 2)) ≤ 1}) ≤
      ENNReal.ofReal (Real.exp (-(c * ∑ j ∈ Ico m n, ((j : ℝ) + 2)⁻¹))) := by
    calc P (⋂ j ∈ Ico m n, g j ⁻¹' {x | |x| / √(Real.log (j + 2)) ≤ 1})
        = ∏ j ∈ Ico m n, P (g j ⁻¹' {x | |x| / √(Real.log (j + 2)) ≤ 1}) :=
          hind.measure_inter_preimage_eq_mul _ fun j _ ↦
            measurableSet_le (by fun_prop) measurable_const
      _ ≤ ∏ j ∈ Ico m n, ENNReal.ofReal (Real.exp (-(c * ((j : ℝ) + 2)⁻¹))) := by
          gcongr with j
          rw [Set.preimage_ofPred_eq, (hg j).measure_eq
            (p := fun x ↦ |x| / √(Real.log (j + 2)) ≤ 1)
            (measurableSet_le (by fun_prop) measurable_const)]
          exact gaussianReal_abs_div_sqrt_log_le_one_le j
      _ = _ := by
          rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, ← Real.exp_sum,
            Finset.mul_sum, Finset.sum_neg_distrib]
  have hlim : Tendsto (fun n ↦ ENNReal.ofReal
      (Real.exp (-(c * ∑ j ∈ Ico m n, ((j : ℝ) + 2)⁻¹)))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_sum_Ico_inv_add_two m).const_mul_atTop (by positivity))))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le) hle

omit [MeasurableSpace Ω] in
/-- If `T` is bounded below with constant `K` and some normalized coefficient
`|aⱼ| / √log (j + 2)` with `m ≤ j < n` exceeds one, then the partial sums of
`∑ aⱼ T(eⱼ / √log (j + 2))` at `m` and `n` are more than `1 / (K + 1)` apart. -/
private lemma inv_add_one_lt_norm_partialSum_sub {T : C₀(ℕ, 𝕜) →L[𝕜] X} {K : ℝ≥0}
    (hT : AntilipschitzWith K T) (g : ℕ → Ω → ℝ) (ω : Ω) {m n j : ℕ} (hj : j ∈ Ico m n)
    (hgt : 1 < |g j ω| / √(Real.log (j + 2))) :
    ((K : ℝ) + 1)⁻¹ < ‖partialSum (fun j ω ↦ (g j ω : 𝕜) •
        T (single j (√(Real.log (j + 2)) : 𝕜)⁻¹)) n ω -
      partialSum (fun j ω ↦ (g j ω : 𝕜) • T (single j (√(Real.log (j + 2)) : 𝕜)⁻¹)) m ω‖ := by
  set v := ∑ i ∈ Ico m n, single i ((g i ω / √(Real.log (i + 2)) : ℝ) : 𝕜)
  have hmn : m ≤ n := ((Finset.mem_Ico.1 hj).1.trans (Finset.mem_Ico.1 hj).2.le)
  have hdiff : partialSum (fun j ω ↦ (g j ω : 𝕜) • T (single j (√(Real.log (j + 2)) : 𝕜)⁻¹))
      n ω - partialSum (fun j ω ↦ (g j ω : 𝕜) • T (single j (√(Real.log (j + 2)) : 𝕜)⁻¹))
      m ω = T v := by
    rw [partialSum_apply, partialSum_apply, ← Finset.sum_Ico_eq_sub _ hmn, sum_smul_map_single]
  have hv : 1 < ‖v‖ := by
    refine hgt.trans_le ?_
    rw [← coe_nnNorm, nnnorm_sum_single]
    calc |g j ω| / √(Real.log (j + 2)) = ‖((g j ω / √(Real.log (j + 2)) : ℝ) : 𝕜)‖₊ := by
          rw [coe_nnNorm, RCLike.norm_ofReal, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ _ := NNReal.coe_le_coe.2 (Finset.le_sup (f := fun i ↦
          ‖((g i ω / √(Real.log (i + 2)) : ℝ) : 𝕜)‖₊) hj)
  have hK : ‖v‖ ≤ K * ‖T v‖ := by
    simpa [dist_eq_norm] using hT.le_mul_dist v 0
  rw [hdiff, inv_lt_iff_one_lt_mul₀ (by positivity)]
  nlinarith [norm_nonneg (T v)]

/-- For independent standard real Gaussians `gⱼ` and a bounded-below continuous linear map
`T : C₀(ℕ, 𝕜) →L[𝕜] X`, the series `∑ gⱼ T(eⱼ / √log (j + 2))` does not converge in
probability to any limit. -/
theorem not_tendstoInMeasure_partialSum_smul_map_single {T : C₀(ℕ, 𝕜) →L[𝕜] X} {K : ℝ≥0}
    (hT : AntilipschitzWith K T) (hind : iIndepFun g P)
    (hg : ∀ j, HasLaw (g j) (gaussianReal 0 1) P) (S : Ω → X) :
    ¬TendstoInMeasure P (partialSum fun j ω ↦ (g j ω : 𝕜) •
      T (single j (√(Real.log (j + 2)) : 𝕜)⁻¹)) atTop S := by
  intro hS
  rw [tendstoInMeasure_iff_dist] at hS
  have := (hg 0).isProbabilityMeasure
  set Sn := partialSum fun j ω ↦ (g j ω : 𝕜) • T (single j (√(Real.log (j + 2)) : 𝕜)⁻¹)
    with hSn
  set ε : ℝ := ((K : ℝ) + 1)⁻¹
  have h2 := hS (ε / 2) (by positivity)
  obtain ⟨m, hm⟩ := (h2.eventually (gt_mem_nhds zero_lt_one)).exists
  -- Unless every normalized coefficient in `[m, n)` is small, the partial sums at `m` and `n`
  -- are `ε`-apart, so one of them is `ε / 2`-far from `S`.
  have key (n : ℕ) : 1 ≤ P {ω | ε / 2 ≤ dist (Sn n ω) (S ω)} +
      P {ω | ε / 2 ≤ dist (Sn m ω) (S ω)} +
        P (⋂ j ∈ Ico m n, g j ⁻¹' {x | |x| / √(Real.log (j + 2)) ≤ 1}) := by
    calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ ≤ P ({ω | ε / 2 ≤ dist (Sn n ω) (S ω)} ∪ {ω | ε / 2 ≤ dist (Sn m ω) (S ω)} ∪
          ⋂ j ∈ Ico m n, g j ⁻¹' {x | |x| / √(Real.log (j + 2)) ≤ 1}) := by
          refine measure_mono fun ω _ ↦ ?_
          by_contra h
          simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
            not_or, not_le, not_forall] at h
          obtain ⟨⟨hn, hm'⟩, j, hj, hgt⟩ := h
          have hsep := inv_add_one_lt_norm_partialSum_sub (𝕜 := 𝕜) hT g ω hj hgt
          rw [← hSn] at hsep
          have := dist_triangle_right (Sn n ω) (Sn m ω) (S ω)
          rw [dist_eq_norm] at this
          linarith
      _ ≤ _ := (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
  have hlim := (h2.add (tendsto_const_nhds (x := P {ω | ε / 2 ≤ dist (Sn m ω) (S ω)}))).add
    (tendsto_measure_iInter_Ico_abs_div_sqrt_log_le_one hind hg m)
  have := ge_of_tendsto hlim (Eventually.of_forall key)
  simp only [zero_add, add_zero] at this
  exact absurd this (not_le.2 hm)

/-- If, on a probability space carrying independent standard real Gaussians `gⱼ`, every
series `∑ gⱼ xⱼ` in `X` whose partial sums are uniformly bounded in `Lᵖ`, `0 < p < ∞`,
converges in `Lᵖ`, then `X` contains no copy of `c₀`: there is no bounded-below continuous
linear map `C₀(ℕ, 𝕜) →L[𝕜] X`. -/
theorem forall_not_antilipschitzWith_of_forall_tendsto_eLpNorm (hind : iIndepFun g P)
    (hg : ∀ j, HasLaw (g j) (gaussianReal 0 1) P) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (h : ∀ x : ℕ → X, ⨆ n, eLpNorm (partialSum (fun j ω ↦ (g j ω : 𝕜) • x j) n) p P < ∞ →
      ∃ S : Ω → X, Tendsto (fun n ↦ eLpNorm
        (partialSum (fun j ω ↦ (g j ω : 𝕜) • x j) n - S) p P) atTop (𝓝 0))
    (T : C₀(ℕ, 𝕜) →L[𝕜] X) (K : ℝ≥0) : ¬AntilipschitzWith K T := fun hT ↦ by
  obtain ⟨S, hS⟩ := h _ (iSup_eLpNorm_partialSum_smul_map_single_lt_top T hg hp)
  exact not_tendstoInMeasure_partialSum_smul_map_single hT hind hg S
    (tendstoInMeasure_of_tendsto_eLpNorm hp0 hS)

end TauCeti.Probability
