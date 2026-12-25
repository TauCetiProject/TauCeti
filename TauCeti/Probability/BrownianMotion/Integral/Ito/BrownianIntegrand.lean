/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Basic
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Probability.BrownianMotion.Integral.Ito.Isometry

/-!
# Itô integrals with a Brownian integrand

Let `V` be a pre-Brownian motion that is adapted to the filtration of the pre-Brownian motion `W`,
for example `W` itself or a Brownian motion independent of it, and let `H` be a predictable version
of `V`. Then `H` is square integrable on every finite horizon, and the left-point Riemann sums

`∑ j < n, V(τ j) (W(τ (j + 1)) - W(τ j))`

over a grid of `[0, T]` with mesh at most `δ` approximate the Itô integral `∫_(0, T] V dW` in mean
square with error at most `δ T`. No path continuity is assumed.

Both facts are special cases. A predictable version of any process with second moments bounded on
finite horizons is square integrable on finite horizons, and if `E |V(τ j) - V(t)|² ≤ c` for every
`t` in `(τ j, τ (j + 1)]`, then the error is at most `c T`.

## Main results

* `TauCeti.Probability.brownianIntegrable_of_ae_eq_of_lintegral_sq_le`: a predictable version of a
  process with second moments bounded on every finite horizon is Brownian-integrable.
* `ProbabilityTheory.IsPreBrownianReal.brownianIntegrable_of_ae_eq`: the case of a pre-Brownian
  motion.
* `TauCeti.Probability.IsItoIntegral.eLpNorm_sum_mul_sub_sub_sq_le_of_lintegral_sq_le`: the
  mean-square error of the left-point Riemann sums of an integrand with a mean-square modulus.
* `TauCeti.Probability.IsItoIntegral.eLpNorm_sum_mul_sub_sub_sq_le`: the case of a Brownian
  integrand.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {V W H I : ℝ≥0 → Ω → ℝ}

/-- **A criterion for Brownian integrability.** A predictable version of a process whose second
moments are bounded on every finite horizon is Brownian-integrable. -/
theorem brownianIntegrable_of_ae_eq_of_lintegral_sq_le [SFinite P]
    (hH : IsStronglyPredictable ℱ H)
    (hHV : ∀ T, Function.uncurry V =ᵐ[(timeMeasure T).prod P] Function.uncurry H)
    (hb : ∀ T : ℝ≥0, ∃ C : ℝ≥0, ∀ t ∈ Set.Ioc 0 T, ∫⁻ ω, ‖V t ω‖ₑ ^ 2 ∂P ≤ C) :
    BrownianIntegrable ℱ P H where
  isStronglyPredictable := hH
  memLp T := by
    obtain ⟨C, hC⟩ := hb T
    have hm : AEStronglyMeasurable (Function.uncurry H) ((timeMeasure T).prod P) :=
      (hH.mono ℱ.predictable_le_prod).aestronglyMeasurable
    have hle : ∫⁻ p, ‖Function.uncurry H p‖ₑ ^ 2 ∂(timeMeasure T).prod P ≤ C * T := by
      rw [lintegral_congr_ae ((hHV T).mono fun p hp ↦ by rw [← hp]),
        lintegral_prod _ ((hm.congr (hHV T).symm).aemeasurable.eNorm.pow_const 2)]
      exact lintegral_timeMeasure_le hC
    have hfin := hm.memLp_two_iff_lintegral_enorm_sq_lt_top.2
      (hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top))
    simpa only [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, timeMeasure_def]
      using hfin

/-- A predictable version of a pre-Brownian motion is square integrable on every finite horizon. -/
theorem _root_.ProbabilityTheory.IsPreBrownianReal.brownianIntegrable_of_ae_eq
    (hV : IsPreBrownianReal V P) (hH : IsStronglyPredictable ℱ H)
    (hHV : ∀ T, Function.uncurry V =ᵐ[(timeMeasure T).prod P] Function.uncurry H) :
    BrownianIntegrable ℱ P H := by
  have := (hV.hasLaw_eval 0).isProbabilityMeasure
  refine brownianIntegrable_of_ae_eq_of_lintegral_sq_le hH hHV fun T ↦ ⟨T, fun t ht ↦ ?_⟩
  have h0 : ∀ᵐ ω ∂P, ‖V t ω‖ₑ ^ 2 = ‖V t ω - V 0 ω‖ₑ ^ 2 :=
    hV.eval_zero_ae_eq_zero.mono fun ω hω ↦ by rw [hω, sub_zero]
  rw [lintegral_congr_ae h0, hV.lintegral_enorm_sub_sq]
  simpa [NNReal.dist_eq, ← ENNReal.ofReal_coe_nnreal] using
    ENNReal.ofReal_le_ofReal (NNReal.coe_le_coe.2 ht.2)

namespace IsItoIntegral

/-- **Mean-square error of left-point Riemann sums.** Let `I` be the Itô integral against `W` of a
predictable version `H` of the process `V`, whose values at the points of a grid of `[0, T]` are
square integrable and known at these times. If the mean-square distance of `V t` from the value at
the left endpoint of the cell of `t` is at most `c`, then the left-point Riemann sum of
`∫_(0, T] V dW` has mean-square error at most `c T`. -/
theorem eLpNorm_sum_mul_sub_sub_sq_le_of_lintegral_sq_le (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hH : BrownianIntegrable ℱ P H)
    (hHV : ∀ T, Function.uncurry V =ᵐ[(timeMeasure T).prod P] Function.uncurry H)
    {T : ℝ≥0} {c : ℝ≥0∞} {n : ℕ} {τ : ℕ → ℝ≥0} (hτ : MonotoneOn τ (Set.Iic n)) (h0 : τ 0 = 0)
    (hn : τ n = T) (hVa : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (V (τ j)))
    (hV₂ : ∀ j < n, MemLp (V (τ j)) 2 P)
    (hc : ∀ j < n, ∀ t ∈ Set.Ioc (τ j) (τ (j + 1)), ∫⁻ ω, ‖V (τ j) ω - V t ω‖ₑ ^ 2 ∂P ≤ c) :
    eLpNorm (fun ω ↦ ∑ j ∈ range n, V (τ j) ω * (W (τ (j + 1)) ω - W (τ j) ω) - I T ω) 2 P ^ 2 ≤
      c * T := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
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
    (Finance.isStronglyPredictable_simpleHolding hVa).mono ℱ.predictable_le_prod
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
  rw [hgains, eLpNorm_simpleGains_sub_eq hW hH hI hτ hVa hV₂ T,
    eLpNorm_two_sq_eq_lintegral hm, hlint,
    lintegral_prod _ ((hm.congr hcongr).aemeasurable.eNorm.pow_const 2)]
  refine lintegral_timeMeasure_le fun t ht ↦ ?_
  obtain ⟨j, hj, htj⟩ := exists_lt_mem_Ioc_of_mem_Ioc (τ := τ) (n := n) (by rwa [h0, hn])
  simpa only [Finance.simpleHolding_of_mem_Ioc hτ hj htj] using hc j hj t htj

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
  refine hI.eLpNorm_sum_mul_sub_sub_sq_le_of_lintegral_sq_le hW
    (hV.brownianIntegrable_of_ae_eq hI.isStronglyPredictable hHV) hHV hτ h0 hn
    (fun j _ ↦ hVa (τ j)) (fun j _ ↦ hV.memLp_eval _ (by simp)) fun j hj t ht ↦ ?_
  rw [hV.lintegral_enorm_sub_sq, dist_comm, ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (t : ℝ) ≤ τ j + δ := by exact_mod_cast ht.2.trans (hδ j hj)
  have h2 : (τ j : ℝ) < t := by exact_mod_cast ht.1
  rw [NNReal.dist_eq, abs_le]
  constructor <;> linarith [δ.coe_nonneg]

end IsItoIntegral

end TauCeti.Probability
