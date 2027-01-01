/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Probability.SDE.StrongSolution.Basic
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Probability.BrownianMotion.Integral.Ito.ProcessFormula

/-!
# Itô's formula for a strong solution

Let `X` be a strong solution of `dX = b(t, X) dt + σ(t, X) dW` with initial value `ξ`, where `W` is
a pre-Brownian motion relative to the filtration. Let `f t x` be of class `C¹` in `(t, x)` and of
class `C²` in `x`, with a jointly continuous second derivative in `x`. Then almost surely, for all
`t`,

`f t (X t) = f 0 ξ + ∫₀ᵗ (∂f/∂t + b ∂f/∂x + 1/2 σ² ∂²f/∂x²) (s, X s) ds + J t`,

where the local martingale `J` is an Itô integral of a predictable version of
`∂f/∂x (s, X s) σ(s, X s)` (`TauCeti.Probability.IsStrongSolution.exists_ito_formula`). No Lipschitz
or growth condition on the coefficients is needed once a solution is given.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, Theorem 3.3.6 and §5.1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability.IsStrongSolution

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W X : ℝ≥0 → Ω → ℝ} {b σ : ℝ≥0 → ℝ → ℝ} {ξ : Ω → ℝ} {f : ℝ → ℝ → ℝ}

/-- **Itô's formula for a strong solution.** Let `X` be a strong solution of
`dX = b(t, X) dt + σ(t, X) dW` with initial value `ξ`, for a pre-Brownian motion `W` relative to the
filtration. Let `f t x` be of class `C¹` in `(t, x)` and of class `C²` in `x`, with a jointly
continuous second derivative in `x`. There are a predictable version `G` of
`∂f/∂x (s, X s) σ(s, X s)` and a progressive Itô integral `J` of `G`, which is a local martingale,
such that almost surely `f t (X t)` is for all `t` the sum of `f 0 ξ`, of the time integral of
`∂f/∂t + b ∂f/∂x + 1/2 σ² ∂²f/∂x²` along `X`, and of `J t`. The integrand of the time integral is
integrable on finite horizons along almost every path. -/
theorem exists_ito_formula (hX : IsStrongSolution ℱ P W b σ ξ X)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hf₂ : ∀ t, ContDiff ℝ 2 (f t))
    (hf₂c : Continuous (Function.uncurry fun t ↦ iteratedDeriv 2 (f t))) :
    ∃ G J : ℝ≥0 → Ω → ℝ, IsItoIntegral ℱ P W G J ∧ IsStronglyProgressive ℱ J ∧
      Locally (fun Y ↦ Martingale Y ℱ P) ℱ J P ∧
      (∀ T, Function.uncurry (fun (t : ℝ≥0) ω ↦ deriv (f t) (X t ω) * σ t (X t ω))
        =ᵐ[(timeMeasure T).prod P] Function.uncurry G) ∧
      (∀ᵐ ω ∂P, ∀ T, Integrable (fun s : ℝ≥0 ↦ deriv (fun r ↦ f r (X s ω)) s +
        b s (X s ω) * deriv (f s) (X s ω) +
          1 / 2 * σ s (X s ω) ^ 2 * iteratedDeriv 2 (f s) (X s ω)) (timeMeasure T)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, f t (X t ω) = f 0 (ξ ω) +
        ∫ s, (deriv (fun r ↦ f r (X s ω)) s + b s (X s ω) * deriv (f s) (X s ω) +
          1 / 2 * σ s (X s ω) ^ 2 * iteratedDeriv 2 (f s) (X s ω)) ∂timeMeasure t + J t ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨H, I, hI, hH, heq⟩ := hX.exists_isItoIntegral
  have h0 := hX.eval_zero_ae_eq
  obtain ⟨G, J, hJ, hJp, hJm, hG, hint, hform⟩ := hI.exists_ito_formula_of_eq_add_integral hW
    hX.stronglyAdapted hX.ae_integrable_drift (by
      filter_upwards [heq, h0] with ω h h0 t
      rw [h0, h t]) hf hf₂ hf₂c
  -- The diffusion coefficient agrees with `H` at almost every time, along almost every path.
  have hσ : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (fun s ↦ deriv (fun r ↦ f r (X s ω)) s +
      b s (X s ω) * deriv (f s) (X s ω) + 1 / 2 * H s ω ^ 2 * iteratedDeriv 2 (f s) (X s ω))
      =ᵐ[timeMeasure T] fun s ↦ deriv (fun r ↦ f r (X s ω)) s +
        b s (X s ω) * deriv (f s) (X s ω) +
          1 / 2 * σ s (X s ω) ^ 2 * iteratedDeriv 2 (f s) (X s ω) := by
    filter_upwards [ae_all_iff.2 fun n : ℕ ↦ Measure.ae_ae_snd_of_ae_prod _ _ (hH n)] with ω hω T
    obtain ⟨n, hn⟩ := exists_nat_ge T
    filter_upwards [(timeMeasure_mono hn).absolutelyContinuous.ae_le (hω n)] with s hs
    simp only [Function.uncurry] at hs
    rw [hs]
  refine ⟨G, J, hJ, hJp, hJm, fun T ↦ ?_, ?_, ?_⟩
  · filter_upwards [hG T, hH T] with p h1 h2
    simp only [Function.uncurry] at h1 h2 ⊢
    rw [h2, h1]
  · filter_upwards [hint, hσ] with ω h1 h2 T using (h1 T).congr (h2 T)
  · filter_upwards [hform, hσ, h0] with ω h1 h2 h3 t
    rw [h1 t, h3, integral_congr_ae (h2 t)]

end TauCeti.Probability.IsStrongSolution
