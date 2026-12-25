/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Basic
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.Probability.BrownianMotion.Basic
import TauCeti.Probability.BrownianMotion.Integral.Ito.Isometry

/-!
# Itô integrals with a Brownian integrand

Let `V` be a pre-Brownian motion that is adapted to the filtration of the pre-Brownian motion `W`,
for example `W` itself or a Brownian motion independent of it, and let `H` be a predictable version
of `V`. Then `H` is square integrable on every finite horizon, and the left-point Riemann sums

`∑ j < n, V(τ j) (W(τ (j + 1)) - W(τ j))`

over a grid of `[0, T]` with mesh at most `δ` approximate the Itô integral `∫_(0, T] V dW` in mean
square with error at most `δ T`. No path continuity is assumed.

## Main results

* `TauCeti.Probability.brownianIntegrable_of_ae_eq_isPreBrownianReal`: a predictable version of a
  pre-Brownian motion is Brownian-integrable.
* `TauCeti.Probability.IsItoIntegral.eLpNorm_sum_mul_sub_sub_sq_le`: the mean-square error of the
  left-point Riemann sums.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {V W H I : ℝ≥0 → Ω → ℝ}

/-- A predictable version of a pre-Brownian motion is square integrable on every finite horizon. -/
theorem brownianIntegrable_of_ae_eq_isPreBrownianReal (hV : IsPreBrownianReal V P)
    (hH : IsStronglyPredictable ℱ H)
    (hHV : ∀ T, Function.uncurry V =ᵐ[(timeMeasure T).prod P] Function.uncurry H) :
    BrownianIntegrable ℱ P H where
  isStronglyPredictable := hH
  memLp T := by
    have := (hV.hasLaw_eval 0).isProbabilityMeasure
    have hm : AEStronglyMeasurable (Function.uncurry H) ((timeMeasure T).prod P) :=
      (hH.mono ℱ.predictable_le_prod).aestronglyMeasurable
    have hle : eLpNorm (Function.uncurry H) 2 ((timeMeasure T).prod P) ^ 2 ≤ T * T := by
      rw [eLpNorm_two_sq_eq_lintegral hm, lintegral_congr_ae ((hHV T).mono fun p hp ↦ by rw [← hp]),
        lintegral_prod _ ((hm.congr (hHV T).symm).aemeasurable.eNorm.pow_const 2)]
      refine lintegral_timeMeasure_le fun t ht ↦ ?_
      have h0 : ∀ᵐ ω ∂P, ‖V t ω‖ₑ ^ 2 = ‖V t ω - V 0 ω‖ₑ ^ 2 :=
        hV.eval_zero_ae_eq_zero.mono fun ω hω ↦ by rw [hω, sub_zero]
      simp only [Function.uncurry_apply_pair]
      rw [lintegral_congr_ae h0, hV.lintegral_enorm_sub_sq]
      simpa [NNReal.dist_eq, ← ENNReal.ofReal_coe_nnreal] using
        ENNReal.ofReal_le_ofReal (NNReal.coe_le_coe.2 ht.2)
    have hfin : MemLp (Function.uncurry H) 2 ((timeMeasure T).prod P) := by
      rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, lt_top_iff_ne_top]
      intro htop
      rw [htop, ENNReal.top_pow two_ne_zero, top_le_iff] at hle
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top hle
    simpa only [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, timeMeasure_def]
      using hfin

namespace IsItoIntegral

/-- **Mean-square error of left-point Riemann sums with a Brownian integrand.** Let `V` be a
pre-Brownian motion adapted to the filtration of `W`, and `I` the Itô integral against `W` of a
predictable version `H` of `V`. On a grid of `[0, T]` with mesh at most `δ`, the left-point Riemann
sum of `∫_(0, T] V dW` has mean-square error at most `δ T`. -/
theorem eLpNorm_sum_mul_sub_sub_sq_le (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hV : IsPreBrownianReal V P)
    (hVa : StronglyAdapted ℱ V)
    (hHV : ∀ T, Function.uncurry V =ᵐ[(timeMeasure T).prod P] Function.uncurry H)
    {T δ : ℝ≥0} {n : ℕ} {τ : ℕ → ℝ≥0} (hτ : MonotoneOn τ (Set.Iic n)) (h0 : τ 0 = 0)
    (hn : τ n = T) (hδ : ∀ j < n, τ (j + 1) ≤ τ j + δ) :
    eLpNorm (fun ω ↦ ∑ j ∈ range n, V (τ j) ω * (W (τ (j + 1)) ω - W (τ j) ω) - I T ω) 2 P ^ 2 ≤
      δ * T := by
  have := (hV.hasLaw_eval 0).isProbabilityMeasure
  have hHint := brownianIntegrable_of_ae_eq_isPreBrownianReal hV hI.isStronglyPredictable hHV
  have hV₂ (t : ℝ≥0) : MemLp (V t) 2 P := hV.memLp_eval t (by simp)
  have hgains : (fun ω ↦ ∑ j ∈ range n, V (τ j) ω * (W (τ (j + 1)) ω - W (τ j) ω) - I T ω) =
      Finance.simpleGains τ n (fun j ↦ V (τ j)) W T - I T := by
    ext ω
    rw [Pi.sub_apply, Finance.simpleGains_def]
    congr 1
    refine sum_congr rfl fun j hj ↦ ?_
    have hle (i : ℕ) (hi : i ≤ n) : τ i ≤ T := hn ▸ hτ hi Set.self_mem_Iic hi
    rw [min_eq_left (hle _ (mem_range.1 hj)), min_eq_left (hle _ (mem_range.1 hj).le)]
  have hhold : StronglyMeasurable
      (Function.uncurry (Finance.simpleHolding τ n fun j ↦ V (τ j))) :=
    (Finance.isStronglyPredictable_simpleHolding fun j _ ↦ hVa (τ j)).mono ℱ.predictable_le_prod
  have hm : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦
      Finance.simpleHolding τ n (fun j ↦ V (τ j)) p.1 p.2 - H p.1 p.2) ((timeMeasure T).prod P) :=
    (hhold.sub (hI.isStronglyPredictable.mono ℱ.predictable_le_prod)).aestronglyMeasurable
  have hcongr : (fun p : ℝ≥0 × Ω ↦
      Finance.simpleHolding τ n (fun j ↦ V (τ j)) p.1 p.2 - H p.1 p.2)
      =ᵐ[(timeMeasure T).prod P] fun p ↦
      Finance.simpleHolding τ n (fun j ↦ V (τ j)) p.1 p.2 - V p.1 p.2 :=
    (hHV T).mono fun p hp ↦ congrArg (_ - ·) hp.symm
  have hlint : ∫⁻ p, ‖Finance.simpleHolding τ n (fun j ↦ V (τ j)) p.1 p.2 - H p.1 p.2‖ₑ ^ 2
      ∂(timeMeasure T).prod P =
      ∫⁻ p, ‖Finance.simpleHolding τ n (fun j ↦ V (τ j)) p.1 p.2 - V p.1 p.2‖ₑ ^ 2
      ∂(timeMeasure T).prod P := lintegral_congr_ae (hcongr.fun_comp (‖·‖ₑ ^ 2))
  rw [hgains, eLpNorm_simpleGains_sub_eq hW hHint hI hτ (fun j _ ↦ hVa (τ j)) (fun j _ ↦ hV₂ _) T,
    eLpNorm_two_sq_eq_lintegral hm, hlint,
    lintegral_prod _ ((hm.congr hcongr).aemeasurable.eNorm.pow_const 2)]
  refine lintegral_timeMeasure_le fun t ht ↦ ?_
  -- At a time in `(τ j, τ (j + 1)]` the error is a Brownian increment over at most `δ`.
  obtain ⟨j, hj, htj⟩ := exists_lt_mem_Ioc_of_mem_Ioc (τ := τ) (n := n) (by rwa [h0, hn])
  simp only [Finance.simpleHolding_of_mem_Ioc hτ hj htj]
  rw [hV.lintegral_enorm_sub_sq, dist_comm, ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (t : ℝ) ≤ τ j + δ := by exact_mod_cast htj.2.trans (hδ j hj)
  have h2 : (τ j : ℝ) < t := by exact_mod_cast htj.1
  rw [NNReal.dist_eq, abs_le]
  constructor <;> linarith [δ.coe_nonneg]

end IsItoIntegral

end TauCeti.Probability
