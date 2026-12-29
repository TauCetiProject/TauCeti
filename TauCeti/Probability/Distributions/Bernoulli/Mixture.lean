/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monovary
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.MeasureTheory.Function.LpSeminorm.UnitInterval
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Integral.Prod.Chebyshev
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Bernoulli.Measurability
import TauCeti.Probability.Distributions.Bernoulli.StochasticOrder
import TauCeti.Probability.Distributions.PoissonBinomial.Count
import TauCeti.Probability.StochasticOrder.Coupling

/-!
# Mixtures of independent indicators

For a measure `π` on a parameter space, this file studies the mixture over `π` of the laws of
independent indicators `xᵢ` with success probabilities `p θ i`. Under the mixture, the
events `xᵢ = true` and `xᵢ = xⱼ = true`, for `i ≠ j`, have masses `∫ p θ i ∂π` and
`∫ p θ i * p θ j ∂π`. If all success probabilities are equal, the number of successes is distributed
as the mixture over `π` of binomial laws.

If `π` is a probability measure, the mixture is the joint law of indicators obtained by drawing `θ`
from `π` and then independent indicators with success probabilities `p θ i`, and these masses are
probabilities and means. If moreover each function `p · j` varies together with `p · i`, then
`xᵢ = true` suggests a favourable `θ`, and so makes the other indicators more likely. This file
makes that precise: if `xᵢ = true` has positive probability, conditioning on it moves the joint law
of the indicators upwards, by a coupling in which no indicator decreases. The coupling is obtained
from the coupling theorem for the stochastic order, so it is not explicit. The required inequality
`P(U) P(xᵢ = true) ≤ P(U ∩ {xᵢ = true})` for increasing events `U` follows from its version for
fixed `θ`, a case of Harris's inequality, by Chebyshev's association inequality.

## Main statements

* `TauCeti.Probability.measureReal_bind_pi_bernoulliMeasure_eval_eq_true` and
  `TauCeti.Probability.measureReal_bind_pi_bernoulliMeasure_eval_eq_true_and_eval_eq_true`: the
  masses of the events that one and that two distinct indicators are true.
* `TauCeti.Probability.hasLaw_card_filter_bind_pi_bernoulliMeasure`: with a common success
  probability `q θ`, the number of successes is distributed as a mixture of binomial laws.
* `TauCeti.Probability.measureReal_bind_pi_bernoulliMeasure_mul_le_measureReal_inter`: an
  increasing event and `xᵢ = true` are positively correlated.
* `TauCeti.Probability.exists_isCoupling_cond_ae_le_bind_pi_bernoulliMeasure`: the increasing
  coupling of the mixture with its law conditioned on `xᵢ = true`, if `P(xᵢ = true) > 0`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace TauCeti.Probability

variable {ι Θ : Type*} [Fintype ι] [MeasurableSpace Θ] {π : Measure Θ} {p : Θ → ι → I}

/-- Under the mixture over a measure `π` of laws of independent indicators, the event that the
`i`-th indicator is `true` has mass `∫ p θ i ∂π`. If `π` is a probability measure, this says that
the probability of the event is the mean success probability. -/
theorem measureReal_bind_pi_bernoulliMeasure_eval_eq_true
    (hp : ∀ i, AEMeasurable (fun θ ↦ p θ i) π) (i : ι) :
    (π.bind fun θ ↦ Measure.pi fun i ↦ bernoulliMeasure true false (p θ i)).real
      {x | x i = true} = ∫ θ, (p θ i : ℝ) ∂π := by
  rw [Measure.bind_apply_real (aemeasurable_pi_bernoulliMeasure (fun _ ↦ aemeasurable_const)
    (fun _ ↦ aemeasurable_const) hp) (Set.toFinite _).measurableSet
    (ae_of_all _ fun _ ↦ measure_ne_top _ _)]
  simp only [measureReal_pi_bernoulliMeasure_eval_eq_true]

/-- Under the mixture over a measure `π` of laws of independent indicators, the event that two
distinct indicators `i` and `j` are both `true` has mass `∫ p θ i * p θ j ∂π`. If `π` is a
probability measure, this says that the probability of the event is the mean of the product of the
two success probabilities. -/
theorem measureReal_bind_pi_bernoulliMeasure_eval_eq_true_and_eval_eq_true
    (hp : ∀ i, AEMeasurable (fun θ ↦ p θ i) π) {i j : ι} (hij : i ≠ j) :
    (π.bind fun θ ↦ Measure.pi fun i ↦ bernoulliMeasure true false (p θ i)).real
      {x | x i = true ∧ x j = true} = ∫ θ, (p θ i : ℝ) * p θ j ∂π := by
  rw [Measure.bind_apply_real (aemeasurable_pi_bernoulliMeasure (fun _ ↦ aemeasurable_const)
    (fun _ ↦ aemeasurable_const) hp) (Set.toFinite _).measurableSet
    (ae_of_all _ fun _ ↦ measure_ne_top _ _)]
  simp only [measureReal_pi_bernoulliMeasure_eval_eq_true_and_eval_eq_true _ hij]

/-- **Mixed binomial laws count successes.** Under the mixture over a measure `π` of the laws of
independent Bernoulli trials with distinct outcomes `a` and `b` and common success probability
`q θ`, the number of `a` outcomes is distributed as the mixture over `π` of the binomial laws with
success probability `q θ`. -/
theorem hasLaw_card_filter_bind_pi_bernoulliMeasure {α : Type*} [MeasurableSpace α]
    [DecidableEq α] {a b : α} (hab : a ≠ b) (ha : MeasurableSet {a}) {q : Θ → I}
    (hq : AEMeasurable q π) :
    HasLaw (fun x : ι → α ↦ (Finset.univ.filter fun i ↦ x i = a).card)
      (π.bind fun θ ↦ binomial (Fintype.card ι) (q θ))
      (π.bind fun θ ↦ Measure.pi fun _ : ι ↦ bernoulliMeasure a b (q θ)) := by
  have hm : Measurable fun x : ι → α ↦ (Finset.univ.filter fun i ↦ x i = a).card := by
    simp only [Finset.card_filter]
    exact Finset.measurable_sum _ fun i _ ↦
      .ite (ha.preimage (measurable_pi_apply i)) measurable_const measurable_const
  refine ⟨hm.aemeasurable, ?_⟩
  rw [Measure.map_bind (aemeasurable_pi_bernoulliMeasure (fun _ ↦ aemeasurable_const)
    (fun _ ↦ aemeasurable_const) fun _ ↦ hq) hm.aemeasurable]
  simp only [(hasLaw_card_filter_pi_bernoulliMeasure hab ha _).map_eq]

variable [IsProbabilityMeasure π]

/-- In a mixture of independent indicators whose success probabilities all vary together with that
of the `i`-th indicator, the event `xᵢ = true` is positively correlated with every increasing
event. -/
theorem measureReal_bind_pi_bernoulliMeasure_mul_le_measureReal_inter
    (hp : ∀ i, AEMeasurable (fun θ ↦ p θ i) π) {i : ι}
    (hmono : ∀ j, Monovary (fun θ ↦ p θ j) fun θ ↦ p θ i) {U : Set (ι → Bool)}
    (hU : IsUpperSet U) :
    (π.bind fun θ ↦ Measure.pi fun i ↦ bernoulliMeasure true false (p θ i)).real U *
        (π.bind fun θ ↦ Measure.pi fun i ↦ bernoulliMeasure true false (p θ i)).real
          {x | x i = true} ≤
      (π.bind fun θ ↦ Measure.pi fun i ↦ bernoulliMeasure true false (p θ i)).real
        (U ∩ {x | x i = true}) := by
  have hK := aemeasurable_pi_bernoulliMeasure (x := fun _ _ ↦ true) (y := fun _ _ ↦ false)
    (fun _ ↦ aemeasurable_const) (fun _ ↦ aemeasurable_const) hp
  have hint (s : Set (ι → Bool)) := integrable_measureReal_pi_bernoulliMeasure
    (x := fun _ _ ↦ true) (y := fun _ _ ↦ false) (fun _ ↦ aemeasurable_const)
    (fun _ ↦ aemeasurable_const) hp (Set.toFinite s).measurableSet
  rw [measureReal_bind_pi_bernoulliMeasure_eval_eq_true hp,
    Measure.bind_apply_real hK (Set.toFinite _).measurableSet
      (ae_of_all _ fun _ ↦ measure_ne_top _ _),
    Measure.bind_apply_real hK (Set.toFinite _).measurableSet
      (ae_of_all _ fun _ ↦ measure_ne_top _ _)]
  have hmv : Monovary
      (fun θ ↦ (Measure.pi fun i ↦ bernoulliMeasure true false (p θ i)).real U)
      fun θ ↦ (p θ i : ℝ) :=
    fun _ _ h ↦ monotone_measureReal_pi_bernoulliMeasure hU fun j ↦ hmono j h
  have hUi := (hint U).mul_of_top_left (hp i).memLp_coe_unitInterval
  have h := hmv.integral_mul_integral_le (hint U)
    ((hp i).memLp_coe_unitInterval.integrable le_rfl) hUi
  rw [probReal_univ, one_mul] at h
  refine h.trans (integral_mono hUi (hint _) fun θ ↦ ?_)
  have hV : IsUpperSet {x : ι → Bool | x i = true} := fun _ _ hxy hx ↦ hxy i hx
  simpa only [measureReal_pi_bernoulliMeasure_eval_eq_true] using
    measureReal_pi_bernoulliMeasure_mul_le_of_isUpperSet (p θ) hU hV

/-- **Mixtures of independent indicators have increasing couplings.** Draw `θ` from `π` and then
independent indicators with success probabilities `p θ i`. Fix `i` such that `xᵢ = true` has
positive probability, and suppose that every `p · j` varies together with `p · i`:
`p θ i < p θ' i` implies `p θ j ≤ p θ' j`. Then the joint law `ξ` of the indicators and its
conditioned law `ξ[· | xᵢ = true]` have a coupling under which, almost surely, no indicator
decreases. -/
theorem exists_isCoupling_cond_ae_le_bind_pi_bernoulliMeasure
    (hp : ∀ i, AEMeasurable (fun θ ↦ p θ i) π) {i : ι}
    (hmono : ∀ j, Monovary (fun θ ↦ p θ j) fun θ ↦ p θ i)
    (hi : (π.bind fun θ ↦ Measure.pi fun i ↦ bernoulliMeasure true false (p θ i))
      {x | x i = true} ≠ 0) :
    ∃ γ : Measure ((ι → Bool) × (ι → Bool)),
      IsCoupling γ (π.bind fun θ ↦ Measure.pi fun i ↦ bernoulliMeasure true false (p θ i))
        ((π.bind fun θ ↦ Measure.pi fun i ↦ bernoulliMeasure true false (p θ i))[|
          {x | x i = true}]) ∧
      ∀ᵐ z ∂γ, ∀ j, z.1 j ≤ z.2 j := by
  have := isProbabilityMeasure_bind (aemeasurable_pi_bernoulliMeasure
    (x := fun _ _ ↦ true) (y := fun _ _ ↦ false) (fun _ ↦ aemeasurable_const)
    (fun _ ↦ aemeasurable_const) hp) (ae_of_all _ fun _ ↦ inferInstance)
  have := cond_isProbabilityMeasure hi
  have : OrderClosedTopology Bool := ⟨isClosed_discrete _⟩
  refine (stochasticLE_iff_exists_isCoupling _ _).1 ((stochasticLE_def _ _).2 fun U _ hU ↦ ?_)
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def, cond_real_apply (Set.toFinite _).measurableSet.nullMeasurableSet,
    Set.inter_comm, le_div_iff₀ (measureReal_nonneg.lt_of_ne' ((measureReal_ne_zero_iff).2 hi))]
  exact measureReal_bind_pi_bernoulliMeasure_mul_le_measureReal_inter hp hmono hU

end TauCeti.Probability
