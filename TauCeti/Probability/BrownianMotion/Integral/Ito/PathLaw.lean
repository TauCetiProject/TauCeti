/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import TauCeti.Probability.BrownianMotion.Integral.Ito.StochasticExponential
public import TauCeti.Probability.Process.Filtration.Measurable
import TauCeti.Probability.BrownianMotion.Integral.Ito.Novikov
import TauCeti.Probability.Process.PathLaw.ConsistentExtension
import TauCeti.Probability.Process.AccumulatedEnergy

/-!
# Girsanov's change of measure on the infinite horizon

Let `P` be a law on the space of continuous paths `[0, ∞) → E` in a Polish space, and let `I` be an
Itô integral of `H` against a pre-Brownian motion `W` relative to the natural filtration of the
path. If Novikov's condition holds on every finite horizon, then the stochastic exponential
`exp (I T - 1/2 ∫ s in (0, T], H s ^ 2)` is the density of a probability measure for every `T`, and
these measures agree on the events known to both. They are the restrictions of one probability
measure on the space of paths, which need not be absolutely continuous with respect to `P`. The path
space is what makes the extension possible: no density on the infinite horizon is required.

## Main results

* `exists_isProbabilityMeasure_forall_eq_withDensity_stochasticExponential_of_integrable_exp`, in
  the namespace `TauCeti.Probability.IsItoIntegral`: the extension under Novikov's condition.
* `exists_isProbabilityMeasure_forall_eq_withDensity_stochasticExponential`, in the same namespace:
  the case of an integrand which is bounded on every finite horizon.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.5.A, Corollary 5.2.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability.IsItoIntegral

variable {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
  {P : Measure C(ℝ≥0, E)} {W H I : ℝ≥0 → C(ℝ≥0, E) → ℝ}

/-- **Girsanov's change of measure on the infinite horizon**, under Novikov's condition on every
finite horizon. On the space of continuous paths there is one probability measure which, for every
`T`, has the stochastic exponential at `T` as density on the events known at time `T`. -/
theorem exists_isProbabilityMeasure_forall_eq_withDensity_stochasticExponential_of_integrable_exp
    (hI : IsItoIntegral (Filtration.naturalOfMeasurable (fun t (γ : C(ℝ≥0, E)) ↦ γ t)
      ContinuousMap.measurable_eval) P W H I)
    (hW : IsFilteredPreBrownianReal (Filtration.naturalOfMeasurable (fun t (γ : C(ℝ≥0, E)) ↦ γ t)
      ContinuousMap.measurable_eval) W P)
    (hN : ∀ T : ℝ≥0, Integrable (fun γ ↦ Real.exp ((∫ s, H s γ ^ 2 ∂timeMeasure T) / 2)) P) :
    ∃ μ : Measure C(ℝ≥0, E), IsProbabilityMeasure μ ∧ ∀ (T : ℝ≥0) (A : Set C(ℝ≥0, E)),
      MeasurableSet[Filtration.naturalOfMeasurable (fun t (γ : C(ℝ≥0, E)) ↦ γ t)
        ContinuousMap.measurable_eval T] A →
      μ A = P.withDensity (fun γ ↦ ENNReal.ofReal (stochasticExponential I H T γ)) A := by
  have (n : ℕ) : IsProbabilityMeasure
      (P.withDensity fun γ ↦ ENNReal.ofReal (stochasticExponential I H n γ)) :=
    hI.isProbabilityMeasure_withDensity_stochasticExponential_of_integrable_exp hW (hN n)
  obtain ⟨μ, hμ, hμA⟩ := exists_isProbabilityMeasure_forall_eq_of_consistent
    (fun n : ℕ ↦ P.withDensity fun γ ↦ ENNReal.ofReal (stochasticExponential I H n γ))
    fun n A hA ↦ hI.withDensity_stochasticExponential_apply_of_integrable_exp hW (hN (n + 1 : ℕ))
      (Nat.cast_le.2 n.le_succ) hA
  refine ⟨μ, hμ, fun T A hA ↦ ?_⟩
  rw [hμA ⌈T⌉₊ A (Filtration.mono _ (Nat.le_ceil T) A hA),
    hI.withDensity_stochasticExponential_apply_of_integrable_exp hW (hN _) (Nat.le_ceil T) hA]

/-- **Girsanov's change of measure on the infinite horizon**, for an integrand which is bounded on
every finite horizon. On the space of continuous paths there is one probability measure which, for
every `T`, has the stochastic exponential at `T` as density on the events known at time `T`. -/
theorem exists_isProbabilityMeasure_forall_eq_withDensity_stochasticExponential
    (hI : IsItoIntegral (Filtration.naturalOfMeasurable (fun t (γ : C(ℝ≥0, E)) ↦ γ t)
      ContinuousMap.measurable_eval) P W H I)
    (hW : IsFilteredPreBrownianReal (Filtration.naturalOfMeasurable (fun t (γ : C(ℝ≥0, E)) ↦ γ t)
      ContinuousMap.measurable_eval) W P)
    (hK : ∀ T : ℝ≥0, ∃ K : ℝ, ∀ᵐ p ∂(timeMeasure T).prod P, |H p.1 p.2| ≤ K) :
    ∃ μ : Measure C(ℝ≥0, E), IsProbabilityMeasure μ ∧ ∀ (T : ℝ≥0) (A : Set C(ℝ≥0, E)),
      MeasurableSet[Filtration.naturalOfMeasurable (fun t (γ : C(ℝ≥0, E)) ↦ γ t)
        ContinuousMap.measurable_eval T] A →
      μ A = P.withDensity (fun γ ↦ ENNReal.ofReal (stochasticExponential I H T γ)) A :=
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  hI.exists_isProbabilityMeasure_forall_eq_withDensity_stochasticExponential_of_integrable_exp hW
    fun T ↦ (hK T).elim fun _ h ↦ hI.isStronglyPredictable.integrable_exp_integral_sq_of_ae_abs_le h

end TauCeti.Probability.IsItoIntegral
