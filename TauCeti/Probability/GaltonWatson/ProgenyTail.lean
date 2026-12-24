/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.TotalProgeny
public import TauCeti.Probability.RandomWalk.HittingTime
import TauCeti.Probability.Independence.IdenticallyDistributed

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

## Main results

* `MeasureTheory.Measure.IsGaltonWatson.measure_totalProgeny_eq_measure_firstHit`: `P(T = k)` is
  the probability that the exploration walk first reaches `0` at time `k`.
* `MeasureTheory.Measure.IsGaltonWatson.measure_le_totalProgeny_eq`: the walk form of the tail,
  `P(T ≥ k) = P(s < 1 + x₀ + ⋯ + x_{s-1} for every s < k)`, for every `k`.
* `MeasureTheory.Measure.IsGaltonWatson.measure_lt_totalProgeny_le_convolutionPower`: the tail
  bound `P(T > t) ≤ ν^{*t}[t, ∞)`.

## Implementation notes

The generations of `Z` and the walk are not coupled. By Dwass's formula
`MeasureTheory.Measure.IsGaltonWatson.natCast_mul_measure_totalProgeny_eq` and by the hitting-time
theorem `TauCeti.Probability.natCast_mul_measure_firstHit_eq_convolutionPower` for the steps
`xᵢ - 1`, both `k P(T = k)` and `k` times the probability that the walk first reaches `0` at
time `k` equal `ν^{*k}{k - 1}`. The tails then agree by induction on `k`, because `{T ≥ k}` and
`{s < 1 + x₀ + ⋯ + x_{s-1} for every s < k}` lose exactly these masses as `k` increases.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Cambridge University Press
  (2017), Theorems 3.13 and 3.14, and the proof of Theorem 4.2.
* M. Dwass, *The total progeny in a branching process and a related random walk*, J. Appl. Probab.
  6 (1969), 682–686.
-/

public section

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace MeasureTheory.Measure

variable {ν : Measure ℕ} [IsProbabilityMeasure ν] {Ω Ω' : Type*} [MeasurableSpace Ω]
  [MeasurableSpace Ω'] {Z : ℕ → Ω → ℕ} {μ : Measure Ω} {P : Measure Ω'} {X : ℕ → Ω' → ℕ}

/-- **The total progeny as a first hitting time.** For a Galton–Watson process `Z` with offspring
law `ν` and independent offspring numbers `x₀, x₁, …` of law `ν`, the total progeny `T` equals
`k` with the probability that the exploration walk `1 + x₀ + ⋯ + x_{s-1} - s` first reaches `0`
at time `k`: `s < 1 + x₀ + ⋯ + x_{s-1}` for every `s < k`, and `1 + x₀ + ⋯ + x_{k-1} = k`. -/
theorem IsGaltonWatson.measure_totalProgeny_eq_measure_firstHit (h : IsGaltonWatson ν Z μ)
    (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) ν P) (k : ℕ) :
    μ {ω | totalProgeny (fun n ↦ Z n ω) = k} =
      P {ω | (∀ s < k, s < 1 + ∑ i ∈ range s, X i ω) ∧ 1 + ∑ i ∈ range k, X i ω = k} := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- Both events are null: the process starts from one individual, and the walk from `1`.
    rw [(isGaltonWatson_iff.1 h).measure_eq (measurableSet_totalProgeny_eq _),
      markovChainLaw_gwKernel_totalProgeny_eq_zero_of_lt zero_lt_one]
    simp
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk.ne'
  refine (ENNReal.mul_right_inj hk0 (ENNReal.natCast_ne_top k)).1 ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [h.natCast_mul_measure_totalProgeny_eq hk, natCast_mul_measure_firstHit_eq_convolutionPower
    hind hX 1 m, Nat.cast_one, one_mul, Nat.add_sub_cancel_left]

/-- The walk `1 + x₀ + ⋯ + x_{s-1} - s` moves down by at most one at each step, so if it is positive
before time `k`, then it is nonnegative at time `k`. -/
private theorem le_one_add_sum_range_of_forall_lt {x : ℕ → ℕ} {k : ℕ}
    (hpos : ∀ s < k, s < 1 + ∑ i ∈ range s, x i) : k ≤ 1 + ∑ i ∈ range k, x i := by
  rcases k with _ | k
  · omega
  · have := hpos k k.lt_add_one
    rw [sum_range_succ]
    omega

/-- **The walk form of the tail of the total progeny.** For a Galton–Watson process `Z` with
offspring law `ν` and independent offspring numbers `x₀, x₁, …` of law `ν`, the total progeny `T`
is at least `k` with the probability that the exploration walk stays positive before time `k`:

  `P(T ≥ k) = P(s < 1 + x₀ + ⋯ + x_{s-1} for every s < k)`.

The event on the right depends only on `x₀, …, x_{k-2}`. -/
theorem IsGaltonWatson.measure_le_totalProgeny_eq (h : IsGaltonWatson ν Z μ)
    (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) ν P) (k : ℕ) :
    μ {ω | (k : ℕ∞) ≤ totalProgeny (fun n ↦ Z n ω)} =
      P {ω | ∀ s < k, s < 1 + ∑ i ∈ range s, X i ω} := by
  have hlaw := isGaltonWatson_iff.1 h
  have hmeas (c : ℕ∞) : MeasurableSet {x : ℕ → ℕ | c ≤ totalProgeny x} :=
    measurable_totalProgeny (t := Set.Ici c) .of_discrete
  have : IsProbabilityMeasure μ := hlaw.isProbabilityMeasure_iff.2 inferInstance
  have : IsProbabilityMeasure P := (hX 0).isProbabilityMeasure_iff.2 inferInstance
  induction k with
  | zero =>
    rw [hlaw.measure_eq (hmeas _)]
    simp
  | succ k ih =>
    -- The process: `{T ≥ k}` is the disjoint union of `{T ≥ k + 1}` and `{T = k}`.
    have hT : μ {ω | (k : ℕ∞) ≤ totalProgeny (fun n ↦ Z n ω)} =
        μ {ω | ((k + 1 : ℕ) : ℕ∞) ≤ totalProgeny (fun n ↦ Z n ω)} +
          μ {ω | totalProgeny (fun n ↦ Z n ω) = k} := by
      rw [hlaw.measure_eq (hmeas _), hlaw.measure_eq (hmeas _),
        hlaw.measure_eq (measurableSet_totalProgeny_eq _),
        ← measure_union _ (measurableSet_totalProgeny_eq _)]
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
    have hA : NullMeasurableSet {ω | k < 1 + ∑ i ∈ range k, X i ω} P :=
      (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hX i).aemeasurable).nullMeasurableSet_preimage
        (s := {n | k < 1 + n}) (Set.to_countable _).measurableSet
    have hW := measure_inter_add_sdiff₀ (μ := P) {ω | ∀ s < k, s < 1 + ∑ i ∈ range s, X i ω} hA
    have hinter : {ω | ∀ s < k, s < 1 + ∑ i ∈ range s, X i ω} ∩
        {ω | k < 1 + ∑ i ∈ range k, X i ω} = {ω | ∀ s < k + 1, s < 1 + ∑ i ∈ range s, X i ω} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Nat.forall_lt_succ_right]
    have hdiff : {ω | ∀ s < k, s < 1 + ∑ i ∈ range s, X i ω} \
        {ω | k < 1 + ∑ i ∈ range k, X i ω} =
          {ω | (∀ s < k, s < 1 + ∑ i ∈ range s, X i ω) ∧ 1 + ∑ i ∈ range k, X i ω = k} := by
      ext ω
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]
      exact and_congr_right fun hpos ↦
        ⟨fun hle ↦ le_antisymm hle (le_one_add_sum_range_of_forall_lt hpos), fun heq ↦ heq.le⟩
    rw [hinter, hdiff, ← h.measure_totalProgeny_eq_measure_firstHit hind hX k, ← ih, hT] at hW
    exact (ENNReal.add_left_inj (measure_ne_top _ _)).1 hW.symm

/-- **A tail bound for the total progeny.** For a Galton–Watson process with offspring law `ν`,
the total progeny exceeds `t` with probability at most the probability `ν^{*t}[t, ∞)` that `t`
independent offspring numbers add up to at least `t`. -/
theorem IsGaltonWatson.measure_lt_totalProgeny_le_convolutionPower (h : IsGaltonWatson ν Z μ)
    (t : ℕ) :
    μ {ω | (t : ℕ∞) < totalProgeny (fun n ↦ Z n ω)} ≤ ν.convolutionPower t (Set.Ici t) := by
  -- Realize the offspring numbers as the coordinates of an infinite product.
  have hiid := ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)
  have hwalk := h.measure_le_totalProgeny_eq hiid.iIndepFun hiid.hasLaw (t + 1)
  have hsum := ν.hasLaw_finset_sum_infinitePi_convolutionPower (range t)
  rw [card_range] at hsum
  simp_rw [← ENat.add_one_le_iff (ENat.natCast_ne_top t)]
  have hS : infinitePi (fun _ ↦ ν) {x : ℕ → ℕ | t ≤ ∑ i ∈ range t, x i} =
      ν.convolutionPower t (Set.Ici t) :=
    hsum.measure_eq (p := fun n ↦ t ≤ n) .of_discrete
  rw [← Nat.cast_add_one, hwalk, ← hS]
  refine measure_mono fun x hx ↦ ?_
  have := hx t t.lt_add_one
  simp only [Set.mem_ofPred_eq]
  omega

end MeasureTheory.Measure
