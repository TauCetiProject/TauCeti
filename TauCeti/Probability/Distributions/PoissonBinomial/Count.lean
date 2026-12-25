/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.PoissonBinomial.Basic
public import TauCeti.Probability.Distributions.Bernoulli.UniqueSuccess
import TauCeti.Probability.Distributions.Binomial.Tail
import TauCeti.Probability.Independence.Basic

/-!
# Counts of independent events

The number of independent null-measurable events that occur has a Poisson-binomial law, also
within a finite subfamily of events. Its mass at one is the probability
`TauCeti.oneSuccessProb` of exactly one success. In particular, the number of independent
coordinates belonging to prescribed null-measurable sets has a Poisson-binomial law; both the
coordinate laws and the sets may vary. Counting real coordinates below a threshold supplies the
distribution function of an order statistic without requiring identical distributions or
excluding atoms.
When every set has probability `1/2`, the count has the binomial law `Bin(n, 1/2)`, and
`TauCeti.Probability.measure_card_filter_mem_ge` gives its upper tail as a sum of binomial
coefficients over `2ⁿ`, the null law of the sign test. For identically distributed Bernoulli trials
with distinct outcomes `a ≠ b` and success probability `p`,
`TauCeti.Probability.hasLaw_card_filter_pi_bernoulliMeasure` gives the binomial law `Bin(n, p)`
for the number of `a` outcomes, and
`TauCeti.Probability.integral_comp_card_filter_pi_bernoulliMeasure` transfers expectations of any
function of that count to `Bin(n, p)`.

The construction uses Mathlib's `hasLaw_indicator_one_bernoulliMeasure` and the independent
Bernoulli-sum characterization `iIndepFun.hasLaw_sum_poissonBinomialMeasure`.

## References

* Y. H. Wang, “On the number of successes in independent trials”, *Statistica Sinica* 3 (1993),
  295–312.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ProbabilityTheory

open TauCeti.Probability

/-- The number of independent null-measurable events that occur has the Poisson-binomial law
with success probabilities the masses of the events. Independence already makes the measure a
probability measure. -/
theorem iIndepSet.hasLaw_card_filter_mem
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω} {A : ι → Set Ω}
    [∀ i, DecidablePred (· ∈ A i)] (hindep : iIndepSet A P) (hA : ∀ i, NullMeasurableSet (A i) P) :
    HasLaw (fun ω ↦ #{i | ω ∈ A i})
      (poissonBinomialMeasure fun i ↦
        ⟨P.real (A i), measureReal_nonneg, by have := hindep.isProbabilityMeasure; simp⟩) P := by
  have := hindep.isProbabilityMeasure
  refine ((hindep.iIndepFun_indicator (β := ℕ) (m := ⊤)).hasLaw_sum_poissonBinomialMeasure
    fun i ↦ hasLaw_indicator_one_bernoulliMeasure (hA i)).congr (ae_of_all _ fun ω ↦ ?_)
  simp [Set.indicator_apply]

/-- The number of independent coordinates belonging to their prescribed null-measurable sets has
the Poisson-binomial law with success probabilities given by the coordinate event masses.
The coordinate spaces, laws, and sets may all vary with the index. -/
theorem iIndepFun.hasLaw_card_filter_mem
    {ι Ω : Type*} {α : ι → Type*} [Fintype ι] [MeasurableSpace Ω]
    [∀ i, MeasurableSpace (α i)] {P : Measure Ω} {μ : ∀ i, Measure (α i)} {X : ∀ i, Ω → α i}
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (μ i) P)
    {s : ∀ i, Set (α i)} [∀ i, DecidablePred (· ∈ s i)]
    (hs : ∀ i, NullMeasurableSet (s i) (μ i)) :
    HasLaw (fun ω ↦ #{i | X i ω ∈ s i})
      (poissonBinomialMeasure fun i ↦ ⟨(μ i).real (s i), measureReal_nonneg, by
        have := hindep.isProbabilityMeasure
        have := (hX i).isProbabilityMeasure_iff.1 this
        simp⟩) P := by
  -- The coordinate events are the events that the success indicators of the coordinates are `1`.
  have hI (i : ι) : AEMeasurable ((s i).indicator (1 : α i → ℕ)) (P.map (X i)) := by
    rw [(hX i).map_eq]
    exact aemeasurable_one.indicator₀ (hs i)
  have hpre (i : ι) : X i ⁻¹' s i = ((s i).indicator (1 : α i → ℕ) ∘ X i) ⁻¹' {1} := by
    ext ω
    simp [Set.indicator_apply]
  have hindep' : iIndepSet (fun i ↦ X i ⁻¹' s i) P := by
    rw [funext hpre]
    exact (hindep.comp₀ _ (fun i ↦ (hX i).aemeasurable) hI).iIndepSet_preimage
      fun _ ↦ measurableSet_singleton 1
  have hnull (i : ι) : NullMeasurableSet (X i ⁻¹' s i) P := by
    rw [hpre]
    exact ((hI i).comp_aemeasurable (hX i).aemeasurable).nullMeasurableSet_preimage
      (measurableSet_singleton 1)
  have hmass (i : ι) : P.real (X i ⁻¹' s i) = (μ i).real (s i) := by
    rw [measureReal_def, measureReal_def,
      ← Measure.map_apply₀ (hX i).aemeasurable
        (by rw [(hX i).map_eq]; exact hs i), (hX i).map_eq]
  -- Count the coordinate events, then replace their masses by those of the coordinate laws.
  classical
  have hlaw := (hindep'.hasLaw_card_filter_mem hnull).congr
    (Y := fun ω ↦ #{i | X i ω ∈ s i}) (ae_of_all _ fun ω ↦ by simp only [Set.mem_preimage])
  simpa only [hmass] using hlaw

open Classical in
/-- The number of events of a finite subfamily `s` that occur, when the events indexed by `s`
are independent and null-measurable, has the Poisson-binomial law of their masses. -/
theorem iIndepSet.hasLaw_card_filter_finset_mem
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : ι → Set Ω} {s : Finset ι}
    (hindep : iIndepSet (fun i : s ↦ A i) P)
    (hA : ∀ i ∈ s, NullMeasurableSet (A i) P) :
    HasLaw (fun ω ↦ #{i ∈ s | ω ∈ A i})
      (poissonBinomialMeasure fun i : s ↦
        ⟨P.real (A i), measureReal_nonneg, by have := hindep.isProbabilityMeasure; simp⟩) P := by
  refine (hindep.hasLaw_card_filter_mem fun i ↦ hA i i.property).congr (ae_of_all _ fun ω ↦ ?_)
  simp only [Finset.univ_eq_attach]
  rw [Finset.filter_attach (fun i ↦ ω ∈ A i), Finset.card_map, Finset.card_attach]

open Classical in
/-- **The probability of exactly one success.** If the events `A j` of trials `a, …, n - 1` are
independent and null-measurable, with probabilities `p j`, then `TauCeti.oneSuccessProb p a n` is
the probability that exactly one of them occurs. -/
theorem iIndepSet.measureReal_card_filter_eq_one_eq_oneSuccessProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A : ℕ → Set Ω} {p : ℕ → ℝ} {a n : ℕ}
    (hindep : iIndepSet (fun j : Finset.Ico a n ↦ A j) P)
    (hA : ∀ j ∈ Finset.Ico a n, NullMeasurableSet (A j) P)
    (hp : ∀ j ∈ Finset.Ico a n, p j = P.real (A j)) :
    P.real {ω | #{j ∈ Finset.Ico a n | ω ∈ A j} = 1} = TauCeti.oneSuccessProb p a n := by
  -- The probability of exactly one success is the mass at `1` of the law of the count.
  have hone := (hindep.hasLaw_card_filter_finset_mem hA).measureReal_eq (p := (· = 1)) .of_discrete
  rw [Set.ofPred_eq_eq_singleton] at hone
  calc P.real {ω | #{j ∈ Finset.Ico a n | ω ∈ A j} = 1}
      = ∑ j ∈ (Finset.Ico a n).attach, P.real (A j) *
          ∏ l ∈ (Finset.Ico a n).attach.erase j, (1 - P.real (A l)) := by
        -- Its Poisson-binomial mass at `1`, indexed by the trials `a, …, n - 1`.
        rw [hone, poissonBinomialMeasure_real_singleton_one, Finset.univ_eq_attach]
    _ = ∑ j ∈ (Finset.Ico a n).attach, p j * ∏ l ∈ (Finset.Ico a n).erase j, (1 - p l) := by
        -- Reindex the products over the trials `a, …, n - 1` and insert `p`.
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.prod_erase_attach (fun l ↦ 1 - P.real (A l)) j, hp j j.property]
        exact congrArg _
          (Finset.prod_congr rfl fun l hl ↦ by rw [hp l (Finset.mem_of_mem_erase hl)])
    _ = TauCeti.oneSuccessProb p a n :=
        (Finset.sum_attach _ fun j ↦ p j * ∏ l ∈ (Finset.Ico a n).erase j, (1 - p l)).trans
          (TauCeti.oneSuccessProb_def p a n).symm

end ProbabilityTheory

namespace TauCeti.Probability

/-- Under a product of probability laws, counting coordinates in prescribed null-measurable sets
gives the Poisson-binomial law of their event masses. Empty products give the count zero. -/
theorem hasLaw_card_filter_mem_pi
    {ι : Type*} {α : ι → Type*} [Fintype ι] [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {s : ∀ i, Set (α i)} [∀ i, DecidablePred (· ∈ s i)]
    (hs : ∀ i, NullMeasurableSet (s i) (μ i)) :
    HasLaw (fun x ↦ #{i | x i ∈ s i})
      (poissonBinomialMeasure fun i ↦ ⟨(μ i).real (s i), by simp⟩) (Measure.pi μ) := by
  exact (iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).hasLaw_card_filter_mem
    (fun i ↦ (measurePreserving_eval μ i).hasLaw) hs

/-- Under independent identically distributed Bernoulli trials with distinct outcomes `a ≠ b`,
measurable singleton `{a}`, and success probability `p`, the number of coordinates equal to `a`
has the binomial law `Bin(card ι, p)`. -/
theorem hasLaw_card_filter_pi_bernoulliMeasure {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    [DecidableEq α] {a b : α} (hab : a ≠ b) (ha : MeasurableSet {a}) (p : unitInterval) :
    HasLaw (fun x : ι → α ↦ #{i | x i = a}) (binomial (Fintype.card ι) p)
      (Measure.pi fun _ : ι ↦ bernoulliMeasure a b p) := by
  have hlaw := hasLaw_card_filter_mem_pi (fun _ : ι ↦ bernoulliMeasure a b p)
    (s := fun _ ↦ {a}) (fun _ ↦ ha.nullMeasurableSet)
  simpa only [bernoulliMeasure_real_apply_of_mem_of_notMem _ ha (Set.mem_singleton a)
    (Ne.symm hab), Subtype.coe_eta, poissonBinomialMeasure_const,
    Set.mem_singleton_iff] using hlaw

/-- Under independent identically distributed Bernoulli trials with distinct outcomes `a ≠ b`,
measurable singleton `{a}`, and success probability `p`, the expectation of any function `g` of the
number of `a` outcomes equals its expectation under `Bin(card ι, p)`. -/
theorem integral_comp_card_filter_pi_bernoulliMeasure {ι α E : Type*} [Fintype ι]
    [MeasurableSpace α] [DecidableEq α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : α} (hab : a ≠ b) (ha : MeasurableSet {a}) (p : unitInterval) (g : ℕ → E) :
    ∫ x : ι → α, g #{i | x i = a} ∂(Measure.pi fun _ : ι ↦ bernoulliMeasure a b p) =
      ∫ k, g k ∂binomial (Fintype.card ι) p :=
  (hasLaw_card_filter_pi_bernoulliMeasure hab ha p).integral_comp .of_discrete

/-- **The count of independent events of probability `1/2` is binomial**: if each law `P i` gives
its null-measurable set `s i` probability `1/2`, then the product law gives `k ≤ #{i | x i ∈ s i}`
probability `∑_{k ≤ j ≤ n} C(n, j) / 2ⁿ`, with `n` the number of coordinates. The coordinate
spaces, laws, and sets may all vary with the index. -/
theorem measure_card_filter_mem_ge
    {ι : Type*} {α : ι → Type*} [Fintype ι] [∀ i, MeasurableSpace (α i)]
    (P : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)]
    {s : ∀ i, Set (α i)} [∀ i, DecidablePred (· ∈ s i)]
    (hs : ∀ i, NullMeasurableSet (s i) (P i)) (hP : ∀ i, P i (s i) = 1 / 2) (k : ℕ) :
    (Measure.pi P) {x | k ≤ (Finset.univ.filter fun i ↦ x i ∈ s i).card} =
      ∑ j ∈ Finset.Icc k (Fintype.card ι),
        ((Fintype.card ι).choose j : ℝ≥0∞) / 2 ^ Fintype.card ι := by
  set N := Fintype.card ι
  have hlaw := hasLaw_card_filter_mem_pi P hs
  have hp : (fun i ↦ (⟨(P i).real (s i), by simp⟩ : unitInterval)) =
      fun _ ↦ unitInterval.half := by
    funext i
    ext
    simp [measureReal_def, hP i]
  rw [hp, poissonBinomialMeasure_const] at hlaw
  have hT : MeasurableSet {j : ℕ | k ≤ j} := measurableSet_le measurable_const measurable_id
  rw [hlaw.measure_eq (p := (k ≤ ·)) hT, ← ofReal_measureReal (measure_ne_top _ _),
    binomial_tail_eq_sum, unitInterval.coe_half,
    ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjN : j ≤ N := (Finset.mem_Icc.1 hj).2
  -- the binomial weight with `p = 1/2` is `C(N, j) / 2 ^ N`
  have hw : (N.choose j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2) ^ (N - j) = N.choose j / 2 ^ N := by
    have h : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
    rw [h, mul_assoc, pow_mul_pow_sub _ hjN]
    simp [div_eq_mul_inv]
  rw [hw, ENNReal.ofReal_div_of_pos (by positivity)]
  simp [ENNReal.ofReal_pow]

end TauCeti.Probability
