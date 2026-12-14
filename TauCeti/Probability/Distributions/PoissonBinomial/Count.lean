/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.PoissonBinomial.Basic
import TauCeti.Probability.Distributions.Binomial.Tail

/-!
# Counts of independent events

The number of independent coordinates belonging to prescribed measurable sets has a
Poisson-binomial law. Both the coordinate laws and the sets may vary. In particular, counting
real coordinates below a threshold supplies the distribution function of an order statistic
without requiring identical distributions or excluding atoms.
When every set has probability `1/2`, the count has the binomial law `Bin(n, 1/2)`, and
`TauCeti.Probability.measure_card_filter_mem_ge` gives its upper tail as a sum of binomial
coefficients over `2ⁿ`, the null law of the sign test.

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

/-- The number of independent coordinates belonging to their prescribed measurable sets has
the Poisson-binomial law with success probabilities given by the coordinate event masses.
The coordinate spaces, laws, and sets may all vary with the index. -/
theorem iIndepFun.hasLaw_card_filter_mem
    {ι Ω : Type*} {α : ι → Type*} [Fintype ι] [MeasurableSpace Ω]
    [∀ i, MeasurableSpace (α i)] {P : Measure Ω} {μ : ∀ i, Measure (α i)}
    [∀ i, IsProbabilityMeasure (μ i)] {X : ∀ i, Ω → α i}
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (μ i) P)
    {s : ∀ i, Set (α i)} [∀ i, DecidablePred (· ∈ s i)]
    (hs : ∀ i, MeasurableSet (s i)) :
    HasLaw (fun ω ↦ #{i | X i ω ∈ s i})
      (poissonBinomialMeasure fun i ↦ ⟨(μ i).real (s i), by simp⟩) P := by
  have hI := hindep.comp (fun i ↦ (s i).indicator (1 : α i → ℕ))
    (fun i ↦ measurable_one.indicator (hs i))
  have hlaw (i : ι) : HasLaw (fun ω ↦ (s i).indicator (1 : α i → ℕ) (X i ω))
      Ber((1 : ℕ), 0, ⟨(μ i).real (s i), by simp⟩) P :=
    (hasLaw_indicator_one_bernoulliMeasure (hs i).nullMeasurableSet).comp (hX i)
  refine (hI.hasLaw_sum_poissonBinomialMeasure hlaw).congr (ae_of_all _ fun ω ↦ ?_)
  simp [Set.indicator_apply]

end ProbabilityTheory

namespace TauCeti.Probability

/-- Under a product of probability laws, counting coordinates in prescribed measurable sets
gives the Poisson-binomial law of their event masses. Empty products give the count zero. -/
theorem hasLaw_card_filter_mem_pi
    {ι : Type*} {α : ι → Type*} [Fintype ι] [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {s : ∀ i, Set (α i)} [∀ i, DecidablePred (· ∈ s i)]
    (hs : ∀ i, MeasurableSet (s i)) :
    HasLaw (fun x ↦ #{i | x i ∈ s i})
      (poissonBinomialMeasure fun i ↦ ⟨(μ i).real (s i), by simp⟩) (Measure.pi μ) := by
  exact (iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).hasLaw_card_filter_mem
    (fun i ↦ (measurePreserving_eval μ i).hasLaw) hs

/-- **The count of independent observations in a set of probability `1/2` is binomial**: if
the laws `P i` give the measurable set `s` probability `1/2`, then the product law gives
`k ≤ #{i | x i ∈ s}` probability `∑_{k ≤ j ≤ n} C(n, j) / 2ⁿ`, with `n` the number of
observations. -/
theorem measure_card_filter_mem_ge {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (P : ι → Measure α) [∀ i, IsProbabilityMeasure (P i)] {s : Set α} [DecidablePred (· ∈ s)]
    (hs : MeasurableSet s) (hP : ∀ i, P i s = 1 / 2) (k : ℕ) :
    (Measure.pi P) {x | k ≤ (Finset.univ.filter fun i ↦ x i ∈ s).card} =
      ∑ j ∈ Finset.Icc k (Fintype.card ι),
        ((Fintype.card ι).choose j : ℝ≥0∞) / 2 ^ Fintype.card ι := by
  set N := Fintype.card ι
  have hlaw := hasLaw_card_filter_mem_pi P (s := fun _ ↦ s) fun _ ↦ hs
  have hp : (fun i ↦ (⟨(P i).real s, by simp⟩ : unitInterval)) =
      fun _ ↦ unitInterval.half := by
    funext i
    ext
    simp [measureReal_def, hP i]
  rw [hp, poissonBinomialMeasure_const] at hlaw
  have hT : MeasurableSet {j : ℕ | k ≤ j} := measurableSet_le measurable_const measurable_id
  -- The event is the preimage of `{j | k ≤ j}` under the count, by definition.
  rw [show {x : ι → α | k ≤ (Finset.univ.filter fun i ↦ x i ∈ s).card} =
      (fun x ↦ (Finset.univ.filter fun i ↦ x i ∈ s).card) ⁻¹' {j | k ≤ j} from rfl,
    ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hT, hlaw.map_eq,
    ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
    binomial_tail_eq_sum, unitInterval.coe_half,
    ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjN : j ≤ N := (Finset.mem_Icc.1 hj).2
  -- the binomial weight with `p = 1/2` is `C(N, j) / 2 ^ N`
  have hw : (N.choose j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2) ^ (N - j) = N.choose j / 2 ^ N := by
    norm_num
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hjN]
    simp [div_eq_mul_inv]
  rw [hw, ENNReal.ofReal_div_of_pos (by positivity)]
  simp [ENNReal.ofReal_pow]

end TauCeti.Probability
