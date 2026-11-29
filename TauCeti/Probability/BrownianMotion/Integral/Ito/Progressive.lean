/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Local
import TauCeti.Probability.BrownianMotion.Integral.Progressive

/-!
# Brownian Itô integral for strongly progressive integrands

Every strongly progressive integrand `H` with almost surely finite pathwise square energy on every
integer horizon admits a predictable representative `G` agreeing product-a.e. with `H` on every
finite horizon (`MeasureTheory.IsStronglyProgressive.exists_locallyBrownianIntegrable_ae_prod`)
and a strongly progressive continuous local-martingale Itô integral `I`
(`MeasureTheory.IsStronglyProgressive.exists_isItoIntegral`), unique up to indistinguishability
among all predictable representatives.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.2.D and §5.6.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace MeasureTheory.IsStronglyProgressive

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {W H : ℝ≥0 → Ω → ℝ}

/-- **Existence of the continuous Brownian Itô integral for strongly progressive integrands**:
against an a.s. continuous filtered pre-Brownian motion `W`, any strongly progressive integrand `H`
with a.s. finite pathwise square energy on every integer horizon admits a predictable representative
`G` agreeing product-a.e. with `H` on every horizon and a strongly progressive continuous
local-martingale Itô integral `I`, unique up to indistinguishability among all predictable
representatives. -/
theorem exists_isItoIntegral
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : IsStronglyProgressive ℱ H)
    (henergy : ∀ n : ℕ, ∀ᵐ ω ∂P,
      (∫⁻ t, ‖H t ω‖ₑ ^ 2 ∂TauCeti.Probability.timeMeasure n) < ∞) :
    ∃ G I : ℝ≥0 → Ω → ℝ, TauCeti.LocallyBrownianIntegrable ℱ P G ∧
      (∀ T : ℝ≥0, Function.uncurry G =ᵐ[(TauCeti.Probability.timeMeasure T).prod P]
        Function.uncurry H) ∧
      TauCeti.Probability.IsItoIntegral ℱ P W G I ∧ IsStronglyProgressive ℱ I ∧
      Locally (fun X ↦ Martingale X ℱ P) ℱ I P ∧
      ∀ ⦃G' I' : ℝ≥0 → Ω → ℝ⦄,
        (∀ T : ℝ≥0, Function.uncurry G' =ᵐ[(TauCeti.Probability.timeMeasure T).prod P]
          Function.uncurry H) →
        TauCeti.Probability.IsItoIntegral ℱ P W G' I' → I ≡ᵐ[P] I' := by
  let := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨G, hG, hGH⟩ := hH.exists_locallyBrownianIntegrable_ae_prod henergy
  obtain ⟨I, hI_ito, hI_prog, hI_loc⟩ := hG.exists_isItoIntegral hW hcont
  refine ⟨G, I, hG, hGH, hI_ito, hI_prog, hI_loc, fun G' I' hG'H hI' ↦ ?_⟩
  exact hI_ito.indist_of_ae_eq hW (fun T ↦ (hGH T).trans (hG'H T).symm) hI'

end MeasureTheory.IsStronglyProgressive
