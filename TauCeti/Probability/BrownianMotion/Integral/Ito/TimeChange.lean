/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Basic
import TauCeti.Probability.BrownianMotion.DambisDubinsSchwarz
import TauCeti.Probability.BrownianMotion.Integral.Ito.Local

/-!
# Itô integrals are time-changed Brownian motions

Let `W` be a pre-Brownian motion relative to a filtration `ℱ`, let `I` be an Itô integral of `H`
against `W` on `ℱ`, and let the energy `∫ s in (0, t], H s ^ 2` almost surely tend to infinity with
`t`. Then `I` is a Brownian motion run by its energy: there is a Brownian motion `B`, in general
different from `W`, such that almost surely `I t = B (∫ s in (0, t], H s ^ 2)` for all times `t`.

That an Itô integral is a local martingale on `ℱ` is known for strongly progressive integrals
(`TauCeti.Probability.IsItoIntegral.locally_martingale`), and the definition of an Itô integral does
not guarantee that `I` is strongly progressive. The proof therefore uses a strongly progressive Itô
integral of `H`, which is indistinguishable from `I`. It is a local martingale on `ℱ` whose
quadratic variation is the energy, and the theorem of Dambis, Dubins and Schwarz applies to it.

## Main results

* `TauCeti.Probability.IsItoIntegral.exists_isBrownianReal_ae_forall_eq_toNNReal_integral_sq`

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition, Springer,
  1991, §3.4.B.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability.IsItoIntegral

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W H I : ℝ≥0 → Ω → ℝ}

/-- **An Itô integral of infinite total energy is a time-changed Brownian motion.** Let `W` be a
pre-Brownian motion relative to the filtration `ℱ`, let `I` be an Itô integral of `H` against `W` on
`ℱ`, and let `∫ s in (0, t], H s ^ 2` almost surely tend to infinity as `t` does. Then there is a
Brownian motion `B` on the same probability space such that almost surely
`I t = B (∫ s in (0, t], H s ^ 2)` for all times `t`. Neither the integrator nor the integral need
have regular paths beyond what is part of the definition of an Itô integral, and the integral need
not be adapted. -/
theorem exists_isBrownianReal_ae_forall_eq_toNNReal_integral_sq
    (hI : IsItoIntegral ℱ P W H I) (hW : IsFilteredPreBrownianReal ℱ W P)
    (htop : ∀ᵐ ω ∂P, Tendsto (fun t ↦ ∫ s, H s ω ^ 2 ∂timeMeasure t) atTop atTop) :
    ∃ B : ℝ≥0 → Ω → ℝ, IsBrownianReal B P ∧
      ∀ᵐ ω ∂P, ∀ t, I t ω = B (∫ s, H s ω ^ 2 ∂timeMeasure t).toNNReal ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hH := hI.locallyBrownianIntegrable
  -- pass to a strongly progressive version `J` of the integral
  obtain ⟨J, hJ, hJprog, hJl⟩ := hH.exists_isItoIntegral hW
  obtain ⟨B, hB, hJB⟩ := hJl.exists_isBrownianReal_ae_forall_eq_toNNReal hJ.ae_continuous
    hJ.eval_zero_ae_eq_zero (hJ.locally_martingale_sq_sub hW hJprog)
    (hH.ae_monotone_integral_sq_timeMeasure.and hH.ae_continuous_integral_sq_timeMeasure)
    (.of_forall fun _ ↦ by simp) htop
  refine ⟨B, hB, ?_⟩
  filter_upwards [isItoIntegral_unique hW hI hJ, hJB] with ω h1 h2 t
  rw [h1, h2]

end TauCeti.Probability.IsItoIntegral
