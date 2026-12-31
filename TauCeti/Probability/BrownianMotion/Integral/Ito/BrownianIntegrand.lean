/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Basic
import TauCeti.Probability.BrownianMotion.Integral.Ito.RiemannSum
import TauCeti.Topology.MetricSpace.Pseudo.Constructions

/-!
# Itô integrals with a Brownian integrand

Let `V` be a pre-Brownian motion that is adapted to the filtration of the pre-Brownian motion `W`,
for example `W` itself. A Brownian motion `V` independent of `W` is another example if the
filtration is large enough: it is not adapted to the natural filtration of `W`, but to its
enlargement by `V`, for which `W` is still a pre-Brownian motion
(`ProbabilityTheory.IsPreBrownianReal.isFilteredPreBrownianReal_natural_sup_const`). Let `H` be a
predictable version of `V`. Then `H` is square integrable on every finite horizon, and the
left-point Riemann sums

`∑ j < n, V(τ j) (W(τ (j + 1)) - W(τ j))`

over a grid of `[0, T]` with mesh at most `δ` approximate the Itô integral `∫_(0, T] V dW` in mean
square with error at most `δ T`. No path continuity is assumed.

Both facts are special cases of statements for a general integrand,
`MeasureTheory.IsStronglyPredictable.brownianIntegrable_of_ae_eq_of_lintegral_sq_le` and
`TauCeti.Probability.IsItoIntegral.eLpNorm_sum_mul_sub_sub_sq_le_of_lintegral_sq_le`.

## Main results

* `ProbabilityTheory.IsPreBrownianReal.brownianIntegrable_of_ae_eq`: a predictable version of a
  pre-Brownian motion is Brownian-integrable.
* `TauCeti.Probability.IsItoIntegral.eLpNorm_sum_mul_sub_sub_sq_le`: the mean-square error of the
  left-point Riemann sums of a Brownian integrand on a monotone grid.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {V W H I : ℝ≥0 → Ω → ℝ}

/-- A predictable version of a pre-Brownian motion is square integrable on every finite horizon. -/
theorem _root_.ProbabilityTheory.IsPreBrownianReal.brownianIntegrable_of_ae_eq
    (hV : IsPreBrownianReal V P) (hH : IsStronglyPredictable ℱ H)
    (hHV : ∀ T, Function.uncurry V =ᵐ[(timeMeasure T).prod P] Function.uncurry H) :
    BrownianIntegrable ℱ P H := by
  have := (hV.hasLaw_eval 0).isProbabilityMeasure
  refine hH.brownianIntegrable_of_ae_eq_of_lintegral_sq_le hHV fun T ↦ ⟨T, fun t ht ↦ ?_⟩
  have h0 : ∀ᵐ ω ∂P, ‖V t ω‖ₑ ^ 2 = ‖V t ω - V 0 ω‖ₑ ^ 2 :=
    hV.eval_zero_ae_eq_zero.mono fun ω hω ↦ by rw [hω, sub_zero]
  rw [lintegral_congr_ae h0, hV.lintegral_enorm_sub_sq]
  simpa [NNReal.dist_eq, ← ENNReal.ofReal_coe_nnreal] using
    ENNReal.ofReal_le_ofReal (NNReal.coe_le_coe.2 ht.2)

namespace IsItoIntegral

/-- **Mean-square error of left-point Riemann sums with a Brownian integrand.** Let `V` be a
pre-Brownian motion and `I` the Itô integral against `W` of a predictable version `H` of `V`. On a
grid of `[0, T]` with mesh at most `δ`, at whose points `V` is measurable for the filtration of `W`,
the left-point Riemann sum of `∫_(0, T] V dW` has mean-square error at most `δ T`. -/
theorem eLpNorm_sum_mul_sub_sub_sq_le (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hV : IsPreBrownianReal V P)
    (hHV : ∀ T, Function.uncurry V =ᵐ[(timeMeasure T).prod P] Function.uncurry H)
    {T δ : ℝ≥0} {n : ℕ} {τ : ℕ → ℝ≥0} (hVa : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (V (τ j)))
    (hτ : MonotoneOn τ (Set.Iic n)) (h0 : τ 0 = 0)
    (hn : τ n = T) (hδ : ∀ j < n, τ (j + 1) ≤ τ j + δ) :
    eLpNorm (fun ω ↦ ∑ j ∈ range n, V (τ j) ω * (W (τ (j + 1)) ω - W (τ j) ω) - I T ω) 2 P ^ 2 ≤
      δ * T := by
  refine hI.eLpNorm_sum_mul_sub_sub_sq_le_of_lintegral_sq_le hW
    (hV.brownianIntegrable_of_ae_eq hI.isStronglyPredictable hHV) (hHV T) hτ h0 hn
    hVa (fun j _ ↦ hV.memLp_eval _ (by simp)) fun j hj t ht ↦ ?_
  rw [hV.lintegral_enorm_sub_sq, dist_comm, NNReal.dist_eq_sub_of_le ht.1.le,
    ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal
    (sub_le_iff_le_add'.2 (by exact_mod_cast ht.2.trans (hδ j hj)))

end IsItoIntegral

end TauCeti.Probability
