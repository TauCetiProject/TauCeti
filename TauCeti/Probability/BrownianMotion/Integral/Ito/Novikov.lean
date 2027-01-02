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
import TauCeti.Probability.Martingale.CountableStopping
import TauCeti.Probability.Martingale.Local.Novikov

/-!
# Novikov's criterion for Itô integrals

Let `W` be a real Brownian motion, `H` a predictable process whose square is almost surely
integrable on every finite horizon, and `I` an Itô integral of `H` against `W`. If
`exp (1/2 ∫ s in (0, T], H s ^ 2)` is integrable, then for `s ≤ T` the conditional expectation given
`ℱ s` of the value at `T` of the stochastic exponential `exp (I t - 1/2 ∫ s in (0, t], H s ^ 2)` is
almost surely its value at `s`. In particular the value at `T` has expectation one, so that it is
the density of a probability measure. If `I` is adapted and the condition holds on every horizon,
then the stochastic exponential is a martingale.

Expectation one is what a change of measure of Girsanov type requires. Novikov's condition is a
sufficient criterion for it which does not need `H` to be bounded. It holds if `H` is bounded on
`(0, T]`, and the results are also stated for this case.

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
* `TauCeti.Probability.IsItoIntegral.map_withDensity_stochasticExponential_of_integrable_exp`: this
  change of measure preserves the law of a random variable known at time `0`.
* `TauCeti.Probability.IsItoIntegral.condExp_stochasticExponential`,
  `integral_stochasticExponential`, `martingale_stochasticExponential`,
  `isProbabilityMeasure_withDensity_stochasticExponential`,
  `withDensity_stochasticExponential_apply` and
  `map_withDensity_stochasticExponential`, in the same namespace: the forms of the results above
  for `H` bounded on `(0, T]`, where Novikov's condition holds by
  `MeasureTheory.IsStronglyPredictable.integrable_exp_integral_sq_of_ae_abs_le`.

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
  {W H I : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {K : ℝ}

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
    (hJ.locally_martingale_sq_sub hW hJprog) h0 hN).condExp_ae_eq_of_stoppedProcess_const_coe hs
  simp only [← stochasticExponential_def] at hM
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

/-- Under Novikov's condition on `(0, T]`, the change of measure whose density is the stochastic
exponential at `T` of an Itô integral against Brownian motion does not change the law of a random
variable known at time `0`. -/
theorem map_withDensity_stochasticExponential_of_integrable_exp {E : Type*} [MeasurableSpace E]
    {ξ : Ω → E} (hI : IsItoIntegral ℱ P W H I) (hW : IsFilteredPreBrownianReal ℱ W P)
    (hN : Integrable (fun ω ↦ Real.exp ((∫ s, H s ω ^ 2 ∂timeMeasure T) / 2)) P)
    (hξ : Measurable[ℱ 0] ξ) :
    (P.withDensity fun ω ↦ ENNReal.ofReal (stochasticExponential I H T ω)).map ξ = P.map ξ := by
  have hξm : Measurable ξ := hξ.mono (ℱ.le 0) le_rfl
  ext S hS
  rw [Measure.map_apply hξm hS, Measure.map_apply hξm hS,
    hI.withDensity_stochasticExponential_apply_of_integrable_exp hW hN zero_le (hξ hS),
    withDensity_congr_ae (g := 1), withDensity_one]
  filter_upwards [hI.stochasticExponential_apply_zero_ae_eq_one] with ω hω
  simp [hω]

/-! ### Bounded integrands -/

/-- Let `H` be bounded on `(0, T]`, and let `s ≤ T`. Then the conditional expectation given `ℱ s` of
the stochastic exponential at `T` of an Itô integral of `H` against Brownian motion is its value at
`s`. The integral need not be adapted. -/
theorem condExp_stochasticExponential (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hK : ∀ᵐ p ∂(timeMeasure T).prod P, |H p.1 p.2| ≤ K)
    {s : ℝ≥0} (hs : s ≤ T) :
    P[stochasticExponential I H T | ℱ s] =ᵐ[P] stochasticExponential I H s :=
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  hI.condExp_stochasticExponential_of_integrable_exp hW
    (hI.isStronglyPredictable.integrable_exp_integral_sq_of_ae_abs_le hK) hs

/-- Let `H` be bounded on `(0, T]`. Then the stochastic exponential of an Itô integral of `H`
against Brownian motion has expectation one at time `T`. -/
theorem integral_stochasticExponential (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hK : ∀ᵐ p ∂(timeMeasure T).prod P, |H p.1 p.2| ≤ K) :
    ∫ ω, stochasticExponential I H T ω ∂P = 1 :=
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  hI.integral_stochasticExponential_of_integrable_exp hW
    (hI.isStronglyPredictable.integrable_exp_integral_sq_of_ae_abs_le hK)

/-- **The stochastic exponential is a true martingale for bounded integrands.** Let `I` be an
adapted Itô integral of `H` against Brownian motion, and let `H` be bounded on every finite
horizon. Then `exp (I t - 1/2 ∫ s in (0, t], H s ^ 2)` is a martingale. -/
theorem martingale_stochasticExponential (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hIa : StronglyAdapted ℱ I)
    (hK : ∀ T : ℝ≥0, ∃ K : ℝ, ∀ᵐ p ∂(timeMeasure T).prod P, |H p.1 p.2| ≤ K) :
    Martingale (stochasticExponential I H) ℱ P :=
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  hI.martingale_stochasticExponential_of_integrable_exp hW hIa fun T ↦
    (hK T).elim fun _ h ↦ hI.isStronglyPredictable.integrable_exp_integral_sq_of_ae_abs_le h

/-- Let `H` be bounded on `(0, T]`. Then the measure whose density is the stochastic exponential at
`T` of an Itô integral of `H` against Brownian motion is a probability measure. -/
theorem isProbabilityMeasure_withDensity_stochasticExponential (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hK : ∀ᵐ p ∂(timeMeasure T).prod P, |H p.1 p.2| ≤ K) :
    IsProbabilityMeasure
      (P.withDensity fun ω ↦ ENNReal.ofReal (stochasticExponential I H T ω)) :=
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  hI.isProbabilityMeasure_withDensity_stochasticExponential_of_integrable_exp hW
    (hI.isStronglyPredictable.integrable_exp_integral_sq_of_ae_abs_le hK)

/-- Let `H` be bounded on `(0, T]`, and let `s ≤ T`. On the events known at time `s`, the measures
whose densities are the stochastic exponential at `T` and at `s` of an Itô integral of `H` against
Brownian motion agree. -/
theorem withDensity_stochasticExponential_apply (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hK : ∀ᵐ p ∂(timeMeasure T).prod P, |H p.1 p.2| ≤ K)
    {s : ℝ≥0} (hs : s ≤ T) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    P.withDensity (fun ω ↦ ENNReal.ofReal (stochasticExponential I H T ω)) A =
      P.withDensity (fun ω ↦ ENNReal.ofReal (stochasticExponential I H s ω)) A :=
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  hI.withDensity_stochasticExponential_apply_of_integrable_exp hW
    (hI.isStronglyPredictable.integrable_exp_integral_sq_of_ae_abs_le hK) hs hA

/-- Let `H` be bounded on `(0, T]`. Then the change of measure whose density is the stochastic
exponential at `T` of an Itô integral of `H` against Brownian motion does not change the law of a
random variable known at time `0`. -/
theorem map_withDensity_stochasticExponential {E : Type*} [MeasurableSpace E] {ξ : Ω → E}
    (hI : IsItoIntegral ℱ P W H I) (hW : IsFilteredPreBrownianReal ℱ W P)
    (hK : ∀ᵐ p ∂(timeMeasure T).prod P, |H p.1 p.2| ≤ K) (hξ : Measurable[ℱ 0] ξ) :
    (P.withDensity fun ω ↦ ENNReal.ofReal (stochasticExponential I H T ω)).map ξ = P.map ξ :=
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  hI.map_withDensity_stochasticExponential_of_integrable_exp hW
    (hI.isStronglyPredictable.integrable_exp_integral_sq_of_ae_abs_le hK) hξ

end TauCeti.Probability.IsItoIntegral
