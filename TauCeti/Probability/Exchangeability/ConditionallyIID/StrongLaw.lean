/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Categorical.Basic
public import TauCeti.Probability.Exchangeability.ConditionallyIID.PathDisintegration
public import TauCeti.Probability.Process.Empirical.Measure
-- Non-public: the fibrewise strong law and its measurable tagged form are used only inside proofs.
import TauCeti.Probability.StrongLaw

/-!
# The conditional strong law of large numbers

A conditionally i.i.d. process obeys the strong law of large numbers **conditionally**: almost
surely, the averages of a bounded observable along the process converge to that observable's
integral against the *directing measure*, not against a deterministic law. Taking the observable to
be an indicator: for each *fixed* measurable set, the empirical frequency of that set converges
almost surely to the mass the directing measure gives it.

`ConditionallyIID/EmpiricalMeasure.lean` already gives the `L²` form of this, with the exact
finite-sample error. What is new here is almost-sure convergence, and the strengthening from a
single measurable set to a countable family of sets under one null set.

The quantifier order matters, and `∀ B, ∀ᵐ ω` is the strongest order available here: the null set
genuinely depends on the set tested. Setwise almost-sure convergence — one null set outside which
the empirical measures converge on *every* measurable set at once — is false as soon as the
directing measure is nonatomic, since the countable range of the sample path then carries empirical
mass `1` and directing mass `0`. Countability is exactly the room there is to improve the order,
and `tendsto_empiricalMeasure_apply_ae_forall` takes all of it.

## Main results

* `ConditionallyIIDWith.tendsto_average_ae` — the conditional strong law for a bounded measurable
  observable valued in a Banach space;
* `ConditionallyIIDWith.tendsto_integral_empiricalMeasure_ae` — its reading through
  `empiricalMeasure`;
* `ConditionallyIIDWith.tendsto_card_filter_div_ae` — the frequency of a fixed measurable set;
* `ConditionallyIIDWith.ae_tendsto_card_filter_div_weights` — the frequencies of all categories of
  a conditionally i.i.d. categorical process;
* `ConditionallyIIDWith.tendsto_empiricalMeasure_apply_ae` and
  `ConditionallyIIDWith.tendsto_empiricalMeasure_apply_ae_forall` — the empirical frequencies, for
  one fixed measurable set and for a countable family of them under a single null set;

The de Finetti endpoint of these — the same statement for an *exchangeable* process, where the
directing measure has to be produced first — is `deFinetti_tendsto_empiricalMeasure_apply` in
`DeFinetti/EmpiricalMeasure.lean`. It is kept out of this module so that the conditional strong law
does not drag the de Finetti summit into every importer's closure.

## Implementation

The conditional statement is reduced to an unconditional one by the full-path joint disintegration
`ConditionallyIIDWith.jointPathLaw_eq_iidMixtureLaw`: the law of the pair `(ν, X)` on
`ProbabilityMeasure α × (ℕ → α)` is the mixture `∫ δ_Q ⊗ Q^{⊗ℕ} d(μ.map ν)(Q)`. The event

```text
G = {(Q, x) | the averages of `f` along `x` converge to `∫ f dQ`}
```

is measurable, and every fibre `δ_Q ⊗ Q^{⊗ℕ}` of the mixture puts full mass on it. The general
product-space results are `measurableSet_tendsto_average_integral` and
`measure_compl_tendsto_average_integral_eq_zero` in `TauCeti.Probability.StrongLaw`. Mixing over
`Q` and transporting the resulting almost-sure statement back along `ω ↦ (ν ω, X · ω)` gives the
conditional strong law. No martingale or ergodic input is used: the joint disintegration already
carries all the conditional structure, and Mathlib's strong law does the analysis.

Boundedness of the observable is what makes the argument uniform in `Q`: it gives integrability
against *every* probability measure at once, and it is all the empirical-measure corollaries need.

This module supplies the topology-free fixed-set core of the empirical form of the
directing-measure theorem; weak empirical-measure convergence is the separate downstream theorem
`ConditionallyIIDWith.tendsto_empiricalMeasure_ae` in `ConditionallyIID/WeakConvergence.lean`,
which needs only a second-countable topology on `α` whose open sets are measurable. It tests
against a countable determining class, and `tendsto_empiricalMeasure_apply_ae_forall` is the
"one null set for a countable determining class" step it consumes.

## References

* O. Kallenberg, *Probabilistic Symmetries and Invariance Principles* (Springer, 2005), §1.1.

No material is adapted from `cameronfreer/exchangeability`, which does not treat empirical
measures.
-/

public section

noncomputable section

open Convexity Filter MeasureTheory ProbabilityTheory

open scoped NNReal Topology

namespace TauCeti

namespace Probability

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  {μ : Measure Ω} {X : ℕ → Ω → α} {ν : Ω → ProbabilityMeasure α}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

/-- **The conditional strong law of large numbers.** For a conditionally i.i.d. process and a
bounded measurable observable `f` valued in a Banach space, the averages of `f` along the process
converge almost surely to the integral of `f` against the directing measure.

The limit is random: it is `∫ f dν(ω)`. It reduces to a constant when the directing measure is
almost everywhere constant, but also for observables — `f = 0`, say — whose integral happens not to
see the randomness of `ν`. -/
theorem ConditionallyIIDWith.tendsto_average_ae [IsFiniteMeasure μ]
    (h : ConditionallyIIDWith μ X ν)
    {f : α → E} (hf : Measurable f) {C : ℝ} (hbdd : ∀ x, ‖f x‖ ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, f (X i ω)) atTop
      (𝓝 (∫ y, f y ∂(ν ω : Measure α))) := by
  -- The event, on the joint space of the directing measure and the path, that the averages
  -- converge to the integral against the first coordinate.
  set G : Set (ProbabilityMeasure α × (ℕ → α)) :=
    {z | Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, f (z.2 i)) atTop
      (𝓝 (∫ y, f y ∂(z.1 : Measure α)))} with hG
  have hGmeas : MeasurableSet G := by
    rw [hG]
    exact measurableSet_tendsto_average_integral hf
  -- Every fibre of the mixture is an i.i.d. law, where the strong law applies.
  have hfibre : ∀ Q : ProbabilityMeasure α,
      ((Measure.dirac Q).prod (Measure.infinitePi fun _ : ℕ => (Q : Measure α))) Gᶜ = 0 := by
    rw [hG]
    exact fun Q => measure_compl_tendsto_average_integral_eq_zero hf Q
      (Integrable.of_bound hf.aestronglyMeasurable C (.of_forall hbdd))
  have hker : Measurable fun Q : ProbabilityMeasure α =>
      (Measure.dirac Q).prod (Measure.infinitePi fun _ : ℕ => (Q : Measure α)) :=
    TauCeti.MeasureTheory.measurable_dirac_prod_infinitePi_const
      (id : ProbabilityMeasure α → ProbabilityMeasure α) measurable_id
  have hnull : jointPathLaw μ X ν Gᶜ = 0 := by
    rw [h.jointPathLaw_eq_iidMixtureLaw]
    simp only [iidMixtureLaw_def, id_eq]
    rw [Measure.bind_apply hGmeas.compl hker.aemeasurable]
    simp [hfibre]
  -- Transport the almost-sure statement back to the sample space.
  have hjointae : ∀ᵐ z ∂(μ.map fun ω => (ν ω, fun i => X i ω)), z ∈ G :=
    mem_ae_iff.mpr (by rwa [jointPathLaw_def] at hnull)
  have hmap : AEMeasurable
      (fun ω => (ν ω, fun i => X i ω) : Ω → ProbabilityMeasure α × (ℕ → α)) μ :=
    h.measurable_directing.aemeasurable.prodMk (AEMeasurable.of_eval h.aemeasurable)
  filter_upwards [(ae_map_iff hmap
    (p := fun z : ProbabilityMeasure α × (ℕ → α) => z ∈ G) hGmeas).mp hjointae] with ω hω
  simpa only [hG, Set.mem_ofPred_eq] using hω

/-- **The frequency of a measurable set.** For a conditionally i.i.d. process and a fixed
measurable set `B`, the frequency `#{i < n | X i ∈ B} / n` converges almost surely to the mass that
the directing measure gives to `B`. The null set depends on `B`. -/
theorem ConditionallyIIDWith.tendsto_card_filter_div_ae [IsFiniteMeasure μ]
    (h : ConditionallyIIDWith μ X ν) {B : Set α} [DecidablePred (· ∈ B)]
    (hB : MeasurableSet B) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (Finset.card {i ∈ Finset.range n | X i ω ∈ B} : ℝ) / n)
      atTop (𝓝 ((ν ω : Measure α).real B)) := by
  have hbdd : ∀ x, ‖B.indicator (1 : α → ℝ) x‖ ≤ 1 := fun x => by
    by_cases hx : x ∈ B <;> simp [hx]
  filter_upwards [h.tendsto_average_ae (measurable_one.indicator hB) hbdd] with ω hω
  rw [integral_indicator_one hB] at hω
  refine hω.congr fun n => ?_
  simp [Set.indicator_apply, div_eq_inv_mul]

/-- If, given a random point `Θ` of the simplex, the draws `X i` are i.i.d. with the categorical
law of `Θ`, then the frequencies of all categories converge almost surely to the weights of `Θ`. -/
theorem ConditionallyIIDWith.ae_tendsto_card_filter_div_weights [IsFiniteMeasure μ]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {X : ℕ → Ω → ι} {Θ : Ω → StdSimplex ℝ≥0 ι}
    (h : ConditionallyIIDWith μ X fun ω => ⟨categoricalMeasure (Θ ω), inferInstance⟩) :
    ∀ᵐ ω ∂μ, ∀ c, Tendsto
      (fun n : ℕ => (Finset.card {i ∈ Finset.range n | X i ω = c} : ℝ) / n) atTop
      (𝓝 ((Θ ω).weights c : ℝ)) := by
  refine ae_all_iff.2 fun c => ?_
  filter_upwards [h.tendsto_card_filter_div_ae (measurableSet_singleton c)] with ω hω
  simpa using hω

/-- **The conditional strong law, read through empirical measures.** The integral of a bounded
measurable observable against the empirical measure of a conditionally i.i.d. process converges
almost surely to its integral against the directing measure. -/
theorem ConditionallyIIDWith.tendsto_integral_empiricalMeasure_ae [IsFiniteMeasure μ]
    (h : ConditionallyIIDWith μ X ν)
    {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hbdd : ∀ x, |f x| ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ => ∫ y, f y ∂(empiricalMeasure (fun i => X i ω) n : Measure α)) atTop
      (𝓝 (∫ y, f y ∂(ν ω : Measure α))) := by
  have hbdd' : ∀ x, ‖f x‖ ≤ C := fun x => by simpa only [Real.norm_eq_abs] using hbdd x
  filter_upwards [h.tendsto_average_ae hf hbdd'] with ω hω
  -- `empiricalMeasure … n` averages the first `n + 1` terms, so the limit is along the shifted
  -- sequence.
  refine Tendsto.congr (fun n => ?_) (hω.comp (tendsto_add_atTop_nat 1))
  rw [Function.comp_apply, integral_empiricalMeasure hf.stronglyMeasurable]

/-- **Empirical frequencies converge almost surely, on each fixed measurable set.** For a
conditionally i.i.d. process and a fixed measurable set `B`, the empirical frequency of `B`
converges almost surely to the mass the directing measure gives it.

The null set depends on `B`, and outside a countable family of sets it must:
`tendsto_empiricalMeasure_apply_ae_forall` is as far as the quantifiers can be interchanged.

The `L²` form of the same convergence is
`ConditionallyIIDWith.tendsto_integral_empiricalMeasure_apply_sub_sq`, and
`ConditionallyIIDWith.integral_empiricalMeasure_apply_sub_sq` computes its exact finite-sample
error. -/
theorem ConditionallyIIDWith.tendsto_empiricalMeasure_apply_ae [IsFiniteMeasure μ]
    (h : ConditionallyIIDWith μ X ν)
    {B : Set α} (hB : MeasurableSet B) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ => ((empiricalMeasure (fun i => X i ω) n : Measure α) B).toReal) atTop
      (𝓝 (((ν ω : Measure α) B).toReal)) := by
  have hf : Measurable (B.indicator (1 : α → ℝ)) := measurable_one.indicator hB
  have hbdd : ∀ x, |B.indicator (1 : α → ℝ) x| ≤ 1 := fun x => by
    by_cases hx : x ∈ B <;> simp [hx]
  filter_upwards [h.tendsto_integral_empiricalMeasure_ae hf hbdd] with ω hω
  simpa only [integral_indicator_one hB, measureReal_def] using hω

/-- **A single null set serves a countable family of sets.** Almost surely, the empirical
frequencies of *every* member of a countable family of measurable sets converge simultaneously.

Interchanging the two quantifiers is not cosmetic: an upgrade of setwise convergence to convergence
in the weak topology on `ProbabilityMeasure α` tests against a countable determining class, and
needs the null set to be chosen before the class is inspected. -/
theorem ConditionallyIIDWith.tendsto_empiricalMeasure_apply_ae_forall [IsFiniteMeasure μ]
    {ι : Type*} [Countable ι] (h : ConditionallyIIDWith μ X ν)
    {B : ι → Set α} (hB : ∀ j, MeasurableSet (B j)) :
    ∀ᵐ ω ∂μ, ∀ j, Tendsto
      (fun n : ℕ => ((empiricalMeasure (fun i => X i ω) n : Measure α) (B j)).toReal) atTop
      (𝓝 (((ν ω : Measure α) (B j)).toReal)) :=
  ae_all_iff.2 fun j => h.tendsto_empiricalMeasure_apply_ae (hB j)

end Probability

end TauCeti
