/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.ExponentialMartingale
public import TauCeti.Probability.BrownianMotion.Integral.Ito.Isometry
import TauCeti.Probability.BrownianMotion.Integral.Exponential

/-!
# The exponential martingale as an Itô integral

For a Brownian motion `W` relative to a filtration and a real number `θ`, the exponential
martingale `Z_t = exp (θ W_t - θ² t / 2)` solves `dZ = θ Z dW`, that is,
`Z_t - 1 = ∫₀ᵗ θ Z dW`.

## Main result

* `TauCeti.Probability.IsFilteredPreBrownianReal.isItoIntegral_exponentialMartingale_sub_one`:
  for a predictable `W` with almost surely continuous paths, `Z - 1` is an Itô integral of `θ Z`.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition, Springer,
  1991, §3.5.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

open TauCeti TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- **The stochastic differential equation of the exponential martingale.** Let `W` be a predictable
pre-Brownian motion relative to the filtration, with almost surely continuous paths. Then
`Z_t = exp (θ W_t - θ² t / 2)` satisfies `Z_t - 1 = ∫₀ᵗ θ Z dW`: the process `Z - 1` is an Itô
integral of `θ Z` against `W`. -/
theorem TauCeti.Probability.IsFilteredPreBrownianReal.isItoIntegral_exponentialMartingale_sub_one
    (hW : IsFilteredPreBrownianReal ℱ W P) (hpred : IsStronglyPredictable ℱ W)
    (hc : ∀ᵐ ω ∂P, Continuous (W · ω)) (θ : ℝ) :
    IsItoIntegral ℱ P W (fun t ω ↦ θ * exponentialMartingale θ W t ω)
      (fun t ω ↦ exponentialMartingale θ W t ω - 1) := by
  refine (hW.isItoIntegral_iff_ae_eq_l2Integral
    ((hW.toIsPreBrownianReal.brownianIntegrable_exponentialMartingale hpred θ).const_mul θ) ?_).2
      fun T ↦ ?_
  · filter_upwards [hc] with ω hω
    simp only [exponentialMartingale_def]
    fun_prop
  · have h := hW.coeFn_l2Integral_smul_toLp_exponentialMartingale hpred θ T
    rw [← MemLp.toLp_const_smul] at h
    exact h.symm
