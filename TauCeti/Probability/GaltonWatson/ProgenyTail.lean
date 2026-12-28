/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.TotalProgeny
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.RandomWalk.HittingTime
public import TauCeti.Probability.StochasticOrder.UpperSets
import TauCeti.MeasureTheory.Measure.TotalVariation.Coupling
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.ProductMeasure
import TauCeti.Probability.RandomWalk.ExplorationCoupling

/-!
# The walk form of the total progeny of a Galton–Watson process

Let `Z` be a Galton–Watson process with offspring law `ν`, with total progeny `T`, and let
`x₀, x₁, …` be independent offspring numbers of law `ν`, on any probability space. Read as the
numbers of children of the individuals of a family tree in the order in which they are explored,
one at a time, the exploration walk `1 + x₀ + ⋯ + x_{s-1} - s` counts the individuals found but
not yet explored after `s` of them have been explored. This file proves that `T` has the law of
the first time this walk reaches `0`, and so

  `P(T ≥ k) = P(s < 1 + x₀ + ⋯ + x_{s-1} for every s < k)`.

This is the form in which the total progeny is compared with the size of a cluster of a random
graph: the cluster is explored vertex by vertex, and the number of new vertices found at each step
is dominated by, or dominates, an offspring number. It also bounds the tail of `T` by a tail of a
convolution power, `P(T > t) ≤ ν^{*t}[t, ∞)`, to which Chernoff's bound applies.

Through the walk form, the comparison of exploration walks with coupled offspring numbers
(`TauCeti.Probability.abs_infinitePi_real_forall_lt_one_add_sum_sub_le`) compares the total
progenies `T` and `T'` of two offspring laws `ν` and `ν'`: with `d = tvDist ν ν' / 2`, the largest
difference `|ν(A) - ν'(A)|`,

  `|P(T ≥ k) - P(T' ≥ k)| ≤ d ∑_{s=1}^{k-1} P(T' ≥ s)`.

For `Bin(n, p)` and the Poisson law of mean `n p`, Le Cam's inequality gives the factor `n p²`. This
is how the binomial offspring laws that bound the components of the random graph `G(n, c/n)` are
replaced by Poisson laws.

## Main results

* `MeasureTheory.Measure.markovChainLaw_gwKernel_totalProgeny_eq_measure_firstHit`,
  `MeasureTheory.Measure.markovChainLaw_gwKernel_le_totalProgeny_eq` and
  `MeasureTheory.Measure.markovChainLaw_gwKernel_lt_totalProgeny_le_convolutionPower`: the
  results below for the Galton–Watson chain started from `j` individuals, whose exploration walk
  is `j + x₀ + ⋯ + x_{s-1} - s`.
* `MeasureTheory.Measure.markovChainLaw_gwKernel_le_totalProgeny_mono`: the tail of the total
  progeny increases with the offspring law, in the usual stochastic order.
* `MeasureTheory.Measure.IsGaltonWatson.measure_totalProgeny_eq_measure_firstHit`: `P(T = k)` is
  the probability that the exploration walk first reaches `0` at time `k`.
* `MeasureTheory.Measure.IsGaltonWatson.measure_le_totalProgeny_eq`: the walk form of the tail,
  `P(T ≥ k) = P(s < 1 + x₀ + ⋯ + x_{s-1} for every s < k)`, for every `k`.
* `MeasureTheory.Measure.IsGaltonWatson.measureReal_le_totalProgeny_eq_infinitePi`: the same, for
  the coordinates of the infinite product of copies of `ν` and with real-valued probabilities.
* `MeasureTheory.Measure.IsGaltonWatson.measure_lt_totalProgeny_le_convolutionPower`: the tail
  bound `P(T > t) ≤ ν^{*t}[t, ∞)`.
* `MeasureTheory.Measure.abs_markovChainLaw_gwKernel_real_le_totalProgeny_sub_le`: the
  comparison of the tails of the total progenies of two offspring laws.
* `MeasureTheory.Measure.abs_binomial_sub_poisson_totalProgeny_le`: binomial and Poisson total
  progeny, `|P_{Bin(n, p)}(T ≥ k) - P_{Po(n p)}(T ≥ k)| ≤ n p² ∑_{s=1}^{k-1} P_{Po(n p)}(T ≥ s)`.

## Implementation notes

The generations of `Z` and the walk are not coupled. By Dwass's formula from `j` individuals,
`MeasureTheory.Measure.natCast_mul_markovChainLaw_gwKernel_totalProgeny_eq`, and by the
hitting-time theorem `TauCeti.Probability.natCast_mul_measure_firstHit_eq_convolutionPower` for
the steps `xᵢ - 1`, both `k P_j(T = k)` and `k` times the probability that the walk from `j` first
reaches `0` at time `k` equal `j ν^{*k}{k - j}`. The tails then agree by induction on `k`, because
`{T ≥ k}` and `{s < j + x₀ + ⋯ + x_{s-1} for every s < k}` lose exactly these masses as `k`
increases. The statements for a Galton–Watson process are the case `j = 1`.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Cambridge University Press
  (2017), Theorems 3.13, 3.14 and 3.20, and the proof of Theorem 4.2.
* M. Dwass, *The total progeny in a branching process and a related random walk*, J. Appl. Probab.
  6 (1969), 682–686.
-/

public section

open Finset MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal

namespace MeasureTheory.Measure

variable {ν : Measure ℕ} [IsProbabilityMeasure ν] {Ω Ω' : Type*} [MeasurableSpace Ω]
  [MeasurableSpace Ω'] {Z : ℕ → Ω → ℕ} {μ : Measure Ω} {P : Measure Ω'} {X : ℕ → Ω' → ℕ}

/-! ### The chain started from `j` individuals -/

/-- **The total progeny as a first hitting time, from `j` individuals.** For the Galton–Watson
chain started from `j` individuals and independent offspring numbers `x₀, x₁, …` of law `ν`, the
total progeny `T` equals `k` with the probability that the exploration walk
`j + x₀ + ⋯ + x_{s-1} - s` first reaches `0` at time `k`: `s < j + x₀ + ⋯ + x_{s-1}` for every
`s < k`, and `j + x₀ + ⋯ + x_{k-1} = k`. -/
theorem markovChainLaw_gwKernel_totalProgeny_eq_measure_firstHit (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) ν P) (j k : ℕ) :
    markovChainLaw (dirac j) ν.gwKernel {x | totalProgeny x = k} =
      P {ω | (∀ s < k, s < j + ∑ i ∈ range s, X i ω) ∧ j + ∑ i ∈ range k, X i ω = k} := by
  rcases lt_or_ge k j with hkj | hjk
  · -- Both events are null: the total progeny is at least `j`, and the walk at time `k` is
    -- at least `j`.
    rw [markovChainLaw_gwKernel_totalProgeny_eq_zero_of_lt hkj, eq_comm]
    exact measure_mono_null (fun ω hω ↦ absurd hω.2 (by omega)) measure_empty
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- From no individuals, both events are certain.
    obtain rfl : j = 0 := by omega
    have : IsProbabilityMeasure P := (hX 0).isProbabilityMeasure_iff.2 inferInstance
    rw [markovChainLaw_dirac_zero_gwKernel_totalProgeny_eq]
    simp
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk.ne'
  refine (ENNReal.mul_right_inj hk0 (ENNReal.natCast_ne_top k)).1 ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [natCast_mul_markovChainLaw_gwKernel_totalProgeny_eq hjk,
    natCast_mul_measure_firstHit_eq_convolutionPower hind hX j m, Nat.add_sub_cancel_left]

/-- The walk `j + x₀ + ⋯ + x_{s-1} - s` moves down by at most one at each step, so if it is
positive before time `k`, then it is nonnegative at time `k`. -/
private theorem le_add_sum_range_of_forall_lt {x : ℕ → ℕ} {j k : ℕ}
    (hpos : ∀ s < k, s < j + ∑ i ∈ range s, x i) : k ≤ j + ∑ i ∈ range k, x i := by
  rcases k with _ | k
  · omega
  · have := hpos k k.lt_add_one
    rw [sum_range_succ]
    omega

/-- **The walk form of the tail of the total progeny, from `j` individuals.** For the
Galton–Watson chain started from `j` individuals and independent offspring numbers `x₀, x₁, …` of
law `ν`, the total progeny `T` is at least `k` with the probability that the exploration walk
stays positive before time `k`:

  `P_j(T ≥ k) = P(s < j + x₀ + ⋯ + x_{s-1} for every s < k)`.

The event on the right depends only on `x₀, …, x_{k-2}`. -/
theorem markovChainLaw_gwKernel_le_totalProgeny_eq (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) ν P) (j k : ℕ) :
    markovChainLaw (dirac j) ν.gwKernel {x | (k : ℕ∞) ≤ totalProgeny x} =
      P {ω | ∀ s < k, s < j + ∑ i ∈ range s, X i ω} := by
  have : IsProbabilityMeasure P := (hX 0).isProbabilityMeasure_iff.2 inferInstance
  induction k with
  | zero => simp
  | succ k ih =>
    -- The process: `{T ≥ k}` is the disjoint union of `{T ≥ k + 1}` and `{T = k}`.
    have hT : markovChainLaw (dirac j) ν.gwKernel {x | (k : ℕ∞) ≤ totalProgeny x} =
        markovChainLaw (dirac j) ν.gwKernel {x | ((k + 1 : ℕ) : ℕ∞) ≤ totalProgeny x} +
          markovChainLaw (dirac j) ν.gwKernel {x | totalProgeny x = k} := by
      rw [← measure_union _ (measurableSet_totalProgeny_eq _)]
      · congr 1
        ext x
        rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
          le_iff_lt_or_eq, Nat.cast_succ, ENat.add_one_le_iff (ENat.natCast_ne_top k), eq_comm]
      · refine Set.disjoint_left.2 fun x h₁ h₂ ↦ ?_
        simp only [Set.mem_ofPred_eq] at h₁ h₂
        rw [h₂, Nat.cast_le] at h₁
        omega
    -- The walk: staying positive before time `k` is staying positive before time `k + 1`, or
    -- first reaching `0` at time `k`.
    have hA : NullMeasurableSet {ω | k < j + ∑ i ∈ range k, X i ω} P :=
      (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hX i).aemeasurable).nullMeasurableSet_preimage
        (s := {n | k < j + n}) (Set.to_countable _).measurableSet
    have hW := measure_inter_add_sdiff₀ (μ := P) {ω | ∀ s < k, s < j + ∑ i ∈ range s, X i ω} hA
    have hinter : {ω | ∀ s < k, s < j + ∑ i ∈ range s, X i ω} ∩
        {ω | k < j + ∑ i ∈ range k, X i ω} = {ω | ∀ s < k + 1, s < j + ∑ i ∈ range s, X i ω} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Nat.forall_lt_succ_right]
    have hdiff : {ω | ∀ s < k, s < j + ∑ i ∈ range s, X i ω} \
        {ω | k < j + ∑ i ∈ range k, X i ω} =
          {ω | (∀ s < k, s < j + ∑ i ∈ range s, X i ω) ∧ j + ∑ i ∈ range k, X i ω = k} := by
      ext ω
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]
      exact and_congr_right fun hpos ↦
        ⟨fun hle ↦ le_antisymm hle (le_add_sum_range_of_forall_lt hpos), fun heq ↦ heq.le⟩
    rw [hinter, hdiff, ← markovChainLaw_gwKernel_totalProgeny_eq_measure_firstHit hind hX j k,
      ← ih, hT] at hW
    exact (ENNReal.add_left_inj (measure_ne_top _ _)).1 hW.symm

/-- **The total progeny is stochastically increasing in the offspring law.** If `ν` is below `ν'`
in the usual stochastic order, then for every `k` the Galton–Watson chain started from `j`
individuals has total progeny at least `k` with at most the probability under the offspring law `ν`
that it has under `ν'`. -/
theorem markovChainLaw_gwKernel_le_totalProgeny_mono {ν' : Measure ℕ} [IsProbabilityMeasure ν']
    (h : StochasticLE ν ν') (j k : ℕ) :
    markovChainLaw (dirac j) ν.gwKernel {x | (k : ℕ∞) ≤ totalProgeny x} ≤
      markovChainLaw (dirac j) ν'.gwKernel {x | (k : ℕ∞) ≤ totalProgeny x} := by
  have hiid := ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)
  have hiid' := ν'.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)
  rw [markovChainLaw_gwKernel_le_totalProgeny_eq hiid.iIndepFun hiid.hasLaw,
    markovChainLaw_gwKernel_le_totalProgeny_eq hiid'.iIndepFun hiid'.hasLaw]
  -- Compare the exploration walks step by step.
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne j 0 with rfl | hj
    · refine (measure_mono_null (fun x hx ↦ ?_) measure_empty).trans_le zero_le
      simpa using hx 0 k.succ_pos
    rw [infinitePi_setOf_forall_lt_add_sum_succ ν hj, infinitePi_setOf_forall_lt_add_sum_succ ν' hj]
    exact (lintegral_mono fun r ↦ ih (j - 1 + r)).trans (h.lintegral_le .of_discrete
      ((monotone_infinitePi_setOf_forall_lt_add_sum ν' k).comp (monotone_id.const_add _)))

/-- **A tail bound for the total progeny, from `j` individuals.** For the Galton–Watson chain
started from `j` individuals, the total progeny exceeds `t` with probability at most the
probability `ν^{*t}{n | t < j + n}` that `j` plus the sum of `t` independent offspring numbers
exceeds `t`. -/
theorem markovChainLaw_gwKernel_lt_totalProgeny_le_convolutionPower (j t : ℕ) :
    markovChainLaw (dirac j) ν.gwKernel {x | (t : ℕ∞) < totalProgeny x} ≤
      ν.convolutionPower t {n | t < j + n} := by
  -- Realize the offspring numbers as the coordinates of an infinite product.
  have hiid := ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)
  have hwalk := markovChainLaw_gwKernel_le_totalProgeny_eq hiid.iIndepFun hiid.hasLaw j (t + 1)
  have hS := ν.infinitePi_setOf_sum_mem (range t) (T := {n | t < j + n})
    MeasurableSet.of_discrete.nullMeasurableSet
  rw [card_range] at hS
  simp_rw [← ENat.add_one_le_iff (ENat.natCast_ne_top t)]
  rw [← Nat.cast_add_one, hwalk, ← hS]
  exact measure_mono fun x hx ↦ hx t t.lt_add_one

/-! ### Galton–Watson processes -/

/-- **The total progeny as a first hitting time.** For a Galton–Watson process `Z` with offspring
law `ν` and independent offspring numbers `x₀, x₁, …` of law `ν`, the total progeny `T` equals
`k` with the probability that the exploration walk `1 + x₀ + ⋯ + x_{s-1} - s` first reaches `0`
at time `k`: `s < 1 + x₀ + ⋯ + x_{s-1}` for every `s < k`, and `1 + x₀ + ⋯ + x_{k-1} = k`. -/
theorem IsGaltonWatson.measure_totalProgeny_eq_measure_firstHit (h : IsGaltonWatson ν Z μ)
    (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) ν P) (k : ℕ) :
    μ {ω | totalProgeny (fun n ↦ Z n ω) = k} =
      P {ω | (∀ s < k, s < 1 + ∑ i ∈ range s, X i ω) ∧ 1 + ∑ i ∈ range k, X i ω = k} := by
  rw [(isGaltonWatson_iff.1 h).measure_eq (measurableSet_totalProgeny_eq _),
    markovChainLaw_gwKernel_totalProgeny_eq_measure_firstHit hind hX]

/-- **The walk form of the tail of the total progeny.** For a Galton–Watson process `Z` with
offspring law `ν` and independent offspring numbers `x₀, x₁, …` of law `ν`, the total progeny `T`
is at least `k` with the probability that the exploration walk stays positive before time `k`:

  `P(T ≥ k) = P(s < 1 + x₀ + ⋯ + x_{s-1} for every s < k)`.

The event on the right depends only on `x₀, …, x_{k-2}`. -/
theorem IsGaltonWatson.measure_le_totalProgeny_eq (h : IsGaltonWatson ν Z μ)
    (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) ν P) (k : ℕ) :
    μ {ω | (k : ℕ∞) ≤ totalProgeny (fun n ↦ Z n ω)} =
      P {ω | ∀ s < k, s < 1 + ∑ i ∈ range s, X i ω} := by
  have hmeas : MeasurableSet {x : ℕ → ℕ | (k : ℕ∞) ≤ totalProgeny x} :=
    measurable_totalProgeny (t := Set.Ici _) .of_discrete
  rw [(isGaltonWatson_iff.1 h).measure_eq hmeas, markovChainLaw_gwKernel_le_totalProgeny_eq hind hX]

/-- **The walk form of the tail of the total progeny, for the infinite product.** For a
Galton–Watson process `Z` with offspring law `ν`, the total progeny `T` is at least `k` with the
probability that the exploration walk of the coordinates of the infinite product of copies of `ν`
stays positive before time `k`. This is `IsGaltonWatson.measure_le_totalProgeny_eq` for the
canonical independent offspring numbers, with real-valued probabilities. -/
theorem IsGaltonWatson.measureReal_le_totalProgeny_eq_infinitePi (h : IsGaltonWatson ν Z μ)
    (k : ℕ) :
    μ.real {ω | (k : ℕ∞) ≤ totalProgeny (fun n ↦ Z n ω)} =
      (infinitePi fun _ : ℕ ↦ ν).real {x | ∀ s < k, s < 1 + ∑ i ∈ range s, x i} := by
  have hiid := ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)
  rw [measureReal_def, h.measure_le_totalProgeny_eq hiid.iIndepFun hiid.hasLaw k, measureReal_def]

/-- **A tail bound for the total progeny.** For a Galton–Watson process with offspring law `ν`,
the total progeny exceeds `t` with probability at most the probability `ν^{*t}[t, ∞)` that `t`
independent offspring numbers add up to at least `t`. -/
theorem IsGaltonWatson.measure_lt_totalProgeny_le_convolutionPower (h : IsGaltonWatson ν Z μ)
    (t : ℕ) :
    μ {ω | (t : ℕ∞) < totalProgeny (fun n ↦ Z n ω)} ≤ ν.convolutionPower t (Set.Ici t) := by
  have hset : {n | t < 1 + n} = Set.Ici t := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    omega
  have hmeas : MeasurableSet {x : ℕ → ℕ | (t : ℕ∞) < totalProgeny x} :=
    measurable_totalProgeny (t := Set.Ioi _) .of_discrete
  rw [(isGaltonWatson_iff.1 h).measure_eq hmeas, ← hset]
  exact markovChainLaw_gwKernel_lt_totalProgeny_le_convolutionPower 1 t

end MeasureTheory.Measure

namespace MeasureTheory.Measure

/-! ### Comparison of two offspring laws -/

/-- The walk form `MeasureTheory.Measure.markovChainLaw_gwKernel_le_totalProgeny_eq` of the tail of
the total progeny from one individual, realized with the coordinates of the infinite product of
copies of `ν`, with probabilities in `ℝ`. -/
private theorem markovChainLaw_gwKernel_real_le_totalProgeny_eq (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (k : ℕ) :
    (markovChainLaw (dirac 1) ν.gwKernel).real {x | (k : ℕ∞) ≤ totalProgeny x} =
      (infinitePi fun _ : ℕ ↦ ν).real {x | ∀ s < k, s < 1 + ∑ i ∈ Finset.range s, x i} := by
  have hiid := ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)
  rw [measureReal_def, markovChainLaw_gwKernel_le_totalProgeny_eq hiid.iIndepFun hiid.hasLaw,
    measureReal_def]

/-- **Comparison of the tails of two total progenies.** For the Galton–Watson chains with offspring
laws `ν` and `ν'` started from one individual, the probabilities that the total progeny is at least
`k` differ by at most `tvDist ν ν' / 2`, the largest difference `|ν(A) - ν'(A)|`, times the sum
over `1 ≤ s < k` of the probabilities that the total progeny with offspring law `ν'` is at least
`s`. -/
theorem abs_markovChainLaw_gwKernel_real_le_totalProgeny_sub_le (ν ν' : Measure ℕ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] (k : ℕ) :
    |(markovChainLaw (dirac 1) ν.gwKernel).real {x | (k : ℕ∞) ≤ totalProgeny x} -
        (markovChainLaw (dirac 1) ν'.gwKernel).real {x | (k : ℕ∞) ≤ totalProgeny x}| ≤
      tvDist ν ν' / 2 * ∑ s ∈ Finset.Ico 1 k,
        (markovChainLaw (dirac 1) ν'.gwKernel).real {x | (s : ℕ∞) ≤ totalProgeny x} := by
  simp only [markovChainLaw_gwKernel_real_le_totalProgeny_eq]
  -- A maximal coupling of `ν` and `ν'` disagrees with probability `tvDist ν ν' / 2`.
  obtain ⟨γ, hγ, hγne⟩ :=
    (TauCeti.isLeast_measureReal_ne_of_isCoupling (μ := ν) (ν := ν') (by simp)).1
  rw [← hγne]
  exact abs_infinitePi_real_forall_lt_one_add_sum_sub_le hγ k

/-- **Binomial and Poisson total progeny.** The total progenies `T` of the Galton–Watson processes
with offspring laws `Bin(n, p)` and `Po(n p)` satisfy

  `|P_{Bin(n, p)}(T ≥ k) - P_{Po(n p)}(T ≥ k)| ≤ n p² ∑_{s=1}^{k-1} P_{Po(n p)}(T ≥ s)`. -/
theorem abs_binomial_sub_poisson_totalProgeny_le (n : ℕ) (p : unitInterval) (k : ℕ) :
    |(markovChainLaw (dirac 1) (binomial n p).gwKernel).real {x | (k : ℕ∞) ≤ totalProgeny x} -
        (markovChainLaw (dirac 1) (poissonMeasure (n * unitInterval.toNNReal p)).gwKernel).real
          {x | (k : ℕ∞) ≤ totalProgeny x}| ≤
      n * (p : ℝ) ^ 2 * ∑ s ∈ Finset.Ico 1 k,
        (markovChainLaw (dirac 1) (poissonMeasure (n * unitInterval.toNNReal p)).gwKernel).real
          {x | (s : ℕ∞) ≤ totalProgeny x} := by
  simp only [markovChainLaw_gwKernel_real_le_totalProgeny_eq]
  -- The means agree, so the term `|n p - r|` of the comparison with `Po(r)` vanishes.
  simpa using abs_infinitePi_binomial_real_forall_lt_one_add_sum_sub_poissonMeasure_le n p
    (n * unitInterval.toNNReal p) k

end MeasureTheory.Measure
