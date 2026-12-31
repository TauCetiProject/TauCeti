/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.StochasticExponential
import TauCeti.MeasureTheory.Function.ConditionalExpectation.WithDensity
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.BrownianMotion.Integral.Ito.Local
import TauCeti.Probability.Martingale.Local.Novikov

/-!
# Novikov's criterion for Itô integrals

Let `W` be a real Brownian motion, `H` a predictable process whose square is almost surely
integrable on every finite horizon, and `I` an Itô integral of `H` against `W`. If
`exp (1/2 ∫ s in (0, T], H s ^ 2)` is integrable, then the stochastic exponential
`exp (I t - 1/2 ∫ s in (0, t], H s ^ 2)` is a martingale up to time `T`. In particular its value at
`T` has expectation one, so that it is the density of a probability measure. This is the condition
under which Girsanov's theorem applies to integrands which need not be bounded.

An Itô integral is only determined up to indistinguishability and need not be adapted. The
filtration need not be complete or right-continuous.

## Main results

* `TauCeti.Probability.IsItoIntegral.condExp_stochasticExponential_of_integrable_exp`: the
  conditional expectation of the stochastic exponential at `T` given the σ-algebra at a time `s ≤ T`
  is its value at `s`.
* `TauCeti.Probability.IsItoIntegral.integral_stochasticExponential_of_integrable_exp`: the
  stochastic exponential at `T` has expectation one.
* `TauCeti.Probability.IsItoIntegral.martingale_stochasticExponential_of_integrable_exp`: if
  Novikov's condition holds on every horizon and `I` is adapted, then the stochastic exponential is
  a martingale.
* `isProbabilityMeasure_withDensity_stochasticExponential_of_integrable_exp`, in the namespace
  `TauCeti.Probability.IsItoIntegral`: the stochastic exponential at `T` is the density of
  a probability measure.
* `TauCeti.Probability.IsItoIntegral.withDensity_stochasticExponential_apply_of_integrable_exp`: on
  the events known at a time `s ≤ T`, this measure has the stochastic exponential at `s` as density.

The corresponding statements for integrands bounded on `(0, T]` are in
`TauCeti.Probability.BrownianMotion.Integral.Ito.StochasticExponential`.

## References

* A. A. Novikov, *On an identity for stochastic integrals*, Theory Probab. Appl. 17 (1972),
  717–720.
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.5.D.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti.Probability.IsItoIntegral

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W H I : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-- **Novikov's criterion for Itô integrals**, conditional form. Let `I` be an Itô integral of `H`
against Brownian motion such that `exp (1/2 ∫ s in (0, T], H s ^ 2)` is integrable, and let `s ≤ T`.
Then the conditional expectation given `ℱ s` of the stochastic exponential of `I` at `T` is its
value at `s`. The integral need not be adapted. -/
theorem condExp_stochasticExponential_of_integrable_exp (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hN : Integrable (fun ω ↦ Real.exp ((∫ s, H s ω ^ 2 ∂timeMeasure T) / 2)) P)
    {s : ℝ≥0} (hs : s ≤ T) :
    P[stochasticExponential I H T | ℱ s] =ᵐ[P] stochasticExponential I H s := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hH := hI.locallyBrownianIntegrable
  -- pass to a strongly progressive version `J` of the integral
  obtain ⟨J, hJ, hJprog, hJl⟩ := hH.exists_isItoIntegral hW
  have hIJ (t : ℝ≥0) : stochasticExponential I H t =ᵐ[P] stochasticExponential J H t := by
    filter_upwards [(isItoIntegral_unique hW hI hJ).ae_eq_eval t] with ω hω
    simp only [stochasticExponential_def, hω]
  have h0 : Integrable
      (fun ω ↦ Real.exp (J 0 ω - (∫ s, H s ω ^ 2 ∂timeMeasure 0) / 2)) P := by
    refine (integrable_const (1 : ℝ)).congr ?_
    filter_upwards [hJ.eval_zero_ae_eq_zero] with ω hω
    simp [hω]
  have hM := (hJprog.stronglyAdapted.martingale_stoppedProcess_exp_of_integrable_exp
    hH.isStronglyPredictable.stronglyAdapted_integral_sq_timeMeasure hJ.ae_continuous
    hH.ae_continuous_integral_sq_timeMeasure hH.ae_monotone_integral_sq_timeMeasure hJl
    (hJ.locally_martingale_sq_sub hW hJprog) h0 hN).condExp_ae_eq hs
  have hval {r : ℝ≥0} (hr : r ≤ T) : MeasureTheory.stoppedProcess
      (fun t ω ↦ Real.exp (J t ω - (∫ s, H s ω ^ 2 ∂timeMeasure t) / 2)) (fun _ ↦ T) r =
        stochasticExponential J H r :=
    funext fun ω ↦ (stoppedProcess_eq_of_le (τ := fun _ ↦ (T : WithTop ℝ≥0))
      (WithTop.coe_le_coe.2 hr)).trans (stochasticExponential_def J H r ω).symm
  rw [hval le_rfl, hval hs] at hM
  exact ((condExp_congr_ae (hIJ T)).trans hM).trans (hIJ s).symm

/-- **Novikov's criterion for Itô integrals.** Let `I` be an Itô integral of `H` against Brownian
motion. If `exp (1/2 ∫ s in (0, T], H s ^ 2)` is integrable, then the stochastic exponential of `I`
has expectation one at time `T`. -/
theorem integral_stochasticExponential_of_integrable_exp (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hN : Integrable (fun ω ↦ Real.exp ((∫ s, H s ω ^ 2 ∂timeMeasure T) / 2)) P) :
    ∫ ω, stochasticExponential I H T ω ∂P = 1 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [← integral_condExp (ℱ.le 0), integral_congr_ae
    ((hI.condExp_stochasticExponential_of_integrable_exp hW hN (zero_le : 0 ≤ T)).trans
      hI.stochasticExponential_apply_zero_ae_eq_one)]
  simp

/-- Let `I` be an adapted Itô integral of `H` against Brownian motion. If
`exp (1/2 ∫ s in (0, T], H s ^ 2)` is integrable for every `T`, then the stochastic exponential of
`I` is a martingale. -/
theorem martingale_stochasticExponential_of_integrable_exp (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hIa : StronglyAdapted ℱ I)
    (hN : ∀ T : ℝ≥0, Integrable (fun ω ↦ Real.exp ((∫ s, H s ω ^ 2 ∂timeMeasure T) / 2)) P) :
    Martingale (stochasticExponential I H) ℱ P :=
  ⟨hIa.stochasticExponential hI.isStronglyPredictable.isStronglyProgressive, fun {_ t} hst ↦
    hI.condExp_stochasticExponential_of_integrable_exp hW (hN t) hst⟩

/-- Under Novikov's condition on `(0, T]`, the measure whose density is the stochastic exponential
at `T` of an Itô integral against Brownian motion is a probability measure. -/
theorem isProbabilityMeasure_withDensity_stochasticExponential_of_integrable_exp
    (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hN : Integrable (fun ω ↦ Real.exp ((∫ s, H s ω ^ 2 ∂timeMeasure T) / 2)) P) :
    IsProbabilityMeasure
      (P.withDensity fun ω ↦ ENNReal.ofReal (stochasticExponential I H T ω)) :=
  isProbabilityMeasure_withDensity_ofReal
    (.of_forall fun ω ↦ (stochasticExponential_pos I H T ω).le)
    (hI.integral_stochasticExponential_of_integrable_exp hW hN)

/-- Assume Novikov's condition on `(0, T]`, and let `s ≤ T`. On the events known at time `s`, the
measures whose densities are the stochastic exponential at `T` and at `s` of an Itô integral against
Brownian motion agree. -/
theorem withDensity_stochasticExponential_apply_of_integrable_exp (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hN : Integrable (fun ω ↦ Real.exp ((∫ s, H s ω ^ 2 ∂timeMeasure T) / 2)) P)
    {s : ℝ≥0} (hs : s ≤ T) {B : Set Ω} (hB : MeasurableSet[ℱ s] B) :
    P.withDensity (fun ω ↦ ENNReal.ofReal (stochasticExponential I H T ω)) B =
      P.withDensity (fun ω ↦ ENNReal.ofReal (stochasticExponential I H s ω)) B := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have := hI.isProbabilityMeasure_withDensity_stochasticExponential_of_integrable_exp hW hN
  rw [withDensity_apply_eq_setLIntegral_of_ae_eq_condExp (ℱ.le s)
    (hI.aestronglyMeasurable_stochasticExponential hW.adapted T).aemeasurable.ennreal_ofReal ?_ hB,
    withDensity_apply _ (ℱ.le s B hB)]
  simpa only [ENNReal.toReal_ofReal (stochasticExponential_pos I H T _).le] using
    (hI.condExp_stochasticExponential_of_integrable_exp hW hN hs).symm

end TauCeti.Probability.IsItoIntegral
