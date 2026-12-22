/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.CoverTime
public import Mathlib.NumberTheory.Harmonic.Defs
import TauCeti.NumberTheory.Harmonic.FinsetRecursion
import TauCeti.Probability.MarkovChain.StrongMarkov.Lintegral

/-!
# Matthews' bounds on the mean cover time

For a Markov chain, write `t_hit = ⨆ a, ⨆ b, E_a τ_b` for the largest mean hitting time and
`H_k = 1 + 1/2 + ... + 1/k`. The upper bound is Matthews' bound for a finite set: for every
initial probability law and every finite set `B` of states, the mean cover time of `B` satisfies
`E τ_cov^B ≤ t_hit * H_#B`. On a finite state space with `n` states, from every starting state
`x`, the state `x` is visited at time `0`, and this gives `E_x τ_cov ≤ t_hit * H_(n - 1)`.

The proof here uses no random ordering of the states. For a finite set `B` of states and `y ∈ B`,
let `T = τ_cov^(B \ {y})`. Along each path, `τ_cov^B = T + 1{T < τ_y} * τ_y ∘ θ_T`, and the
events `{τ_cov^(B \ {y}) < τ_y}`, `y ∈ B`, are pairwise disjoint: on each path only the state of
`B` that is visited last can occur. The strong Markov property at `T` bounds the mean of the
second term by `t_hit * ℙ(T < τ_y)`. A sum over `y ∈ B` gives
`#B * E τ_cov^B ≤ ∑ y ∈ B, E τ_cov^(B \ {y}) + t_hit`, and an induction on `#B`
(`TauCeti.le_mul_harmonic_card_of_card_mul_le_sum_erase`) gives `E τ_cov^B ≤ t_hit * H_#B`.

The lower bound is Matthews' lower bound: for every initial probability law and every finite set
`A` of states, `t_min^A * H_(#A - 1) ≤ E τ_cov^A`, where `t_min^A` is the infimum of the
`E_a τ_b` over distinct `a`, `b` in `A`. Its proof runs the same argument in reverse. At time `T`
the chain is at a state of `B \ {y}`, so the strong Markov property bounds the mean of the second
term below by `t_min^B * ℙ(T < τ_y)`; if `#B ≥ 2` and `B` is covered almost surely, exactly one of
the events `{T < τ_y}` occurs, and `∑ y ∈ B, E τ_cov^(B \ {y}) + t_min^B ≤ #B * E τ_cov^B`. An
induction on `#B` (`TauCeti.mul_harmonic_card_le_of_sum_erase_le_card_mul`) gives
`t * H_#B ≤ E τ_cov^B` when `t` is at most `t_min^B` and the mean time to hit each state of `B` from
the start. From a state `x ∈ A`, this applies to `B = A \ {x}`, and the strong Markov property at
the first entrance time of `A` extends the bound to every initial law.

No irreducibility is needed: if some state does not reach some other state, then
`t_hit = ⊤`, and the upper bound is trivial for `n ≥ 2`; the lower bound is trivial when `A` is
covered with probability less than `1`.

## Main statements

* `ProbabilityTheory.Kernel.meanCoverTime_le_mul_harmonic`: for every initial probability law
  and every finite set `B`, `E τ_cov^B ≤ t_hit * H_#B`.
* `ProbabilityTheory.Kernel.meanCoverTime_dirac_univ_le_mul_harmonic`: its corollary
  `E_x τ_cov ≤ t_hit * H_(n - 1)` from a fixed state `x` on `n` states.
* `ProbabilityTheory.Kernel.card_mul_meanCoverTime_le`: the recursion
  `#B * E τ_cov^B ≤ ∑ y ∈ B, E τ_cov^(B \ {y}) + t_hit`.
* `ProbabilityTheory.Kernel.meanCoverTime_le_meanCoverTime_erase_add`: the step at one state.
* `ProbabilityTheory.Kernel.mul_harmonic_le_meanCoverTime`: Matthews' lower bound
  `t_min^A * H_(#A - 1) ≤ E τ_cov^A` for every initial probability law.
* `ProbabilityTheory.Kernel.mul_harmonic_le_meanCoverTime_of_le`: the bound `t * H_#B ≤ E τ_cov^B`
  when every state of `B` takes mean time at least `t` to hit, from the start and from the other
  states of `B`.
* `ProbabilityTheory.Kernel.iInf_meanCoverTime_dirac_le`: the mean cover time of a nonempty set
  `A` is at least its least mean cover time from a state of `A`.
* `ProbabilityTheory.Kernel.sum_meanCoverTime_erase_add_le_card_mul`: the recursion
  `∑ y ∈ B, E τ_cov^(B \ {y}) + t_min^B ≤ #B * E τ_cov^B` for `#B ≥ 2`.
* `ProbabilityTheory.Kernel.meanCoverTime_erase_add_le`: its step at one state.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov chains and mixing times*,
  second edition, American Mathematical Society, 2017, Theorem 11.2 and Proposition 11.4.
* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  Theorem 2.22 and Section 2.7.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Finset
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S] {κ : Kernel S S}
  [IsMarkovKernel κ] {ν : Measure S}

/-- **One step of Matthews' bound.** Covering `B` takes, in mean, at most the mean time to cover
`B.erase y`, plus `t_hit` times the probability that `y` is not yet visited at that time. -/
theorem meanCoverTime_le_meanCoverTime_erase_add [DecidableEq S] {B : Finset S} {y : S}
    (hB : ∀ z ∈ B.erase y, MeasurableSet ({z} : Set S)) (hy : MeasurableSet ({y} : Set S)) :
    κ.meanCoverTime ν B ≤ κ.meanCoverTime ν (B.erase y) +
      (⨆ a, ⨆ b, κ.meanHittingTime (Measure.dirac a) {b}) * markovChainLaw ν κ
        {ω | coverTime (B.erase y) ω < Function.hittingAfter ω {y} 0} := by
  set t := ⨆ a, ⨆ b, κ.meanHittingTime (Measure.dirac a) {b}
  set T := coverTime (B.erase y)
  set E := {ω | T ω < Function.hittingAfter ω {y} 0}
  set P := markovChainLaw ν κ
  have hT := isStoppingTime_coverTime (B.erase y) hB
  have hEF : MeasurableSet[hT.measurableSpace] E := measurableSet_coverTime_lt_hittingAfter hB hy
  have hE : MeasurableSet E := hT.measurableSpace_le _ hEF
  have hEsub : E ∩ {ω | T ω ≠ ⊤} = E :=
    Set.inter_eq_left.mpr fun _ hω => hω.out.ne_top
  have hg : Measurable fun w : ℕ → S =>
      ENat.toENNReal (Function.hittingAfter w {y} 0) :=
    (measurable_of_countable fun t : WithTop ℕ => ENat.toENNReal t).comp
      (measurable_hittingAfter_coord hy 0)
  have hTm : Measurable fun ω => ENat.toENNReal (T ω) :=
    (measurable_of_countable fun t : WithTop ℕ => ENat.toENNReal t).comp
      (measurable_coverTime hB)
  -- The strong Markov property at `T` bounds the mean of the second term by `t * P E`.
  have hsecond : ∫⁻ ω, E.indicator (fun w => ENat.toENNReal
      (Function.hittingAfter (stoppedValue (fun n => (shift S)^[n]) T w) {y} 0))
      ω ∂P ≤ t * P E := by
    rw [lintegral_indicator hE, ← hEsub,
      Measure.setLIntegral_stoppedValue_shift_iterate_markovChainLaw ν κ hT hEF hg]
    refine (setLIntegral_mono measurable_const fun ω _ => ?_).trans_eq
      (MeasureTheory.setLIntegral_const _ _)
    rw [← meanHittingTime_def]
    exact le_iSup₂ (f := fun a b => κ.meanHittingTime (Measure.dirac a) {b}) _ y
  rw [meanCoverTime_def]
  calc ∫⁻ ω, ENat.toENNReal (coverTime B ω) ∂P
      ≤ ∫⁻ ω, (ENat.toENNReal (T ω) + E.indicator (fun w => ENat.toENNReal
          (Function.hittingAfter (stoppedValue (fun n => (shift S)^[n]) T w) {y} 0)) ω) ∂P :=
        lintegral_mono fun ω => toENNReal_coverTime_le_add_indicator B y ω
    _ ≤ κ.meanCoverTime ν (B.erase y) + t * P E := by
        rw [lintegral_add_left hTm, meanCoverTime_def]
        gcongr

/-- **The recursion of Matthews' bound.** For an initial probability law and a finite set `B`,
`#B * E τ_cov^B ≤ ∑ y ∈ B, E τ_cov^(B \ {y}) + t_hit`. -/
theorem card_mul_meanCoverTime_le [IsProbabilityMeasure ν] [DecidableEq S] {B : Finset S}
    (hB : ∀ y ∈ B, MeasurableSet ({y} : Set S)) :
    (#B : ℝ≥0∞) * κ.meanCoverTime ν B ≤ ∑ y ∈ B, κ.meanCoverTime ν (B.erase y) +
      ⨆ a, ⨆ b, κ.meanHittingTime (Measure.dirac a) {b} := by
  set t := ⨆ a, ⨆ b, κ.meanHittingTime (Measure.dirac a) {b}
  have hdisj := pairwiseDisjoint_setOf_coverTime_erase_lt B
  have hmeas : ∀ y ∈ B, MeasurableSet
      {ω | coverTime (B.erase y) ω < Function.hittingAfter ω {y} 0} :=
    fun y hy => (isStoppingTime_coverTime (B.erase y) fun z hz => hB z (mem_of_mem_erase hz))
      |>.measurableSpace_le _ (measurableSet_coverTime_lt_hittingAfter
        (fun z hz => hB z (mem_of_mem_erase hz)) (hB y hy))
  have hprob : ∑ y ∈ B, markovChainLaw ν κ
      {ω | coverTime (B.erase y) ω < Function.hittingAfter ω {y} 0} ≤ 1 := by
    rw [← measure_biUnion_finset hdisj hmeas]
    exact prob_le_one
  calc (#B : ℝ≥0∞) * κ.meanCoverTime ν B = ∑ _y ∈ B, κ.meanCoverTime ν B := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ B, (κ.meanCoverTime ν (B.erase y) + t * markovChainLaw ν κ
          {ω | coverTime (B.erase y) ω < Function.hittingAfter ω {y} 0}) :=
        Finset.sum_le_sum fun y hy => meanCoverTime_le_meanCoverTime_erase_add
          (fun z hz => hB z (mem_of_mem_erase hz)) (hB y hy)
    _ ≤ ∑ y ∈ B, κ.meanCoverTime ν (B.erase y) + t := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        gcongr
        exact (mul_le_mul_right hprob t).trans_eq (mul_one t)

/-- **Matthews' bound for a finite set.** For an initial probability law and a finite set `B` of
states, `E τ_cov^B ≤ t_hit * H_#B`, where `t_hit` is the supremum of the `E_a τ_b`. -/
theorem meanCoverTime_le_mul_harmonic [IsProbabilityMeasure ν] {B : Finset S}
    (hB : ∀ y ∈ B, MeasurableSet ({y} : Set S)) :
    κ.meanCoverTime ν B ≤
      (⨆ a, ⨆ b, κ.meanHittingTime (Measure.dirac a) {b}) * ENNReal.ofReal (harmonic #B) := by
  classical
  -- The recursion holds for the subsets of `B`; the other sets get the value `0`.
  have h := TauCeti.le_mul_harmonic_card_of_card_mul_le_sum_erase
    (f := fun C => if C ⊆ B then κ.meanCoverTime ν C else 0)
    (t := ⨆ a, ⨆ b, κ.meanHittingTime (Measure.dirac a) {b}) (by simp) (fun C _ => ?_) B
  · simpa only [subset_refl, ↓reduceIte] using h
  by_cases hC : C ⊆ B
  · simp only [hC, ↓reduceIte, fun y => (erase_subset y C).trans hC]
    exact card_mul_meanCoverTime_le fun y hy => hB y (hC hy)
  · simp only [hC, ↓reduceIte, mul_zero, zero_le]

/-- **Matthews' upper bound on the mean cover time.** On a finite state space with `n` states,
from every starting state `x`, `E_x τ_cov ≤ t_hit * (1 + 1/2 + ... + 1/(n - 1))`, where
`t_hit = max_{a, b} E_a τ_b`. -/
theorem meanCoverTime_dirac_univ_le_mul_harmonic [MeasurableSingletonClass S] [Fintype S]
    (κ : Kernel S S) [IsMarkovKernel κ] (x : S) :
    κ.meanCoverTime (Measure.dirac x) univ ≤
      (⨆ a, ⨆ b, κ.meanHittingTime (Measure.dirac a) {b}) *
        ENNReal.ofReal (harmonic (Fintype.card S - 1)) := by
  classical
  rw [← insert_erase (mem_univ x), meanCoverTime_dirac_insert_self (measurableSet_singleton x),
    ← card_univ, ← card_erase_of_mem (mem_univ x)]
  exact meanCoverTime_le_mul_harmonic fun y _ => measurableSet_singleton y

/-- **One step of Matthews' lower bound.** For `y ∈ B` with `B.erase y` nonempty, covering `B`
takes, in mean, at least the mean time to cover `B.erase y`, plus the least mean time to hit `y`
from a state of `B.erase y` times the probability that `y` is not yet visited at that time. -/
theorem meanCoverTime_erase_add_le [DecidableEq S] {B : Finset S} {y : S} (hyB : y ∈ B)
    (hne : (B.erase y).Nonempty) (hB : ∀ z ∈ B.erase y, MeasurableSet ({z} : Set S))
    (hy : MeasurableSet ({y} : Set S)) :
    κ.meanCoverTime ν (B.erase y) +
        (⨅ a ∈ B.erase y, κ.meanHittingTime (Measure.dirac a) {y}) * markovChainLaw ν κ
          {ω | coverTime (B.erase y) ω < Function.hittingAfter ω {y} 0} ≤
      κ.meanCoverTime ν B := by
  set t := ⨅ a ∈ B.erase y, κ.meanHittingTime (Measure.dirac a) {y}
  set T := coverTime (B.erase y)
  set E := {ω | T ω < Function.hittingAfter ω {y} 0}
  set P := markovChainLaw ν κ
  have hT := isStoppingTime_coverTime (B.erase y) hB
  have hEF : MeasurableSet[hT.measurableSpace] E := measurableSet_coverTime_lt_hittingAfter hB hy
  have hE : MeasurableSet E := hT.measurableSpace_le _ hEF
  have hEsub : E ∩ {ω | T ω ≠ ⊤} = E :=
    Set.inter_eq_left.mpr fun _ hω => hω.out.ne_top
  have hg : Measurable fun w : ℕ → S =>
      ENat.toENNReal (Function.hittingAfter w {y} 0) :=
    (measurable_of_countable fun t : WithTop ℕ => ENat.toENNReal t).comp
      (measurable_hittingAfter_coord hy 0)
  have hTm : Measurable fun ω => ENat.toENNReal (T ω) :=
    (measurable_of_countable fun t : WithTop ℕ => ENat.toENNReal t).comp
      (measurable_coverTime hB)
  -- The strong Markov property at `T` bounds the mean of the second term below by `t * P E`, since
  -- at time `T` the chain is at a state of `B.erase y`.
  have hsecond : t * P E ≤ ∫⁻ ω, E.indicator (fun w => ENat.toENNReal
      (Function.hittingAfter (stoppedValue (fun n => (shift S)^[n]) T w) {y} 0)) ω ∂P := by
    rw [lintegral_indicator hE, ← hEsub,
      Measure.setLIntegral_stoppedValue_shift_iterate_markovChainLaw ν κ hT hEF hg, hEsub,
      ← MeasureTheory.setLIntegral_const]
    refine setLIntegral_mono' hE fun ω hω => ?_
    rw [← meanHittingTime_def]
    exact iInf₂_le (f := fun a _ => κ.meanHittingTime (Measure.dirac a) {y}) _
      (apply_untopA_coverTime_mem hne hω.out.ne_top)
  rw [meanCoverTime_def κ ν B,
    lintegral_congr fun ω => toENNReal_coverTime_eq_add_indicator hyB ω,
    lintegral_add_left hTm, ← meanCoverTime_def]
  gcongr

/-- **The recursion of Matthews' lower bound.** For an initial probability law and a finite set
`B` with at least two states, `∑ y ∈ B, E τ_cov^(B \ {y}) + t_min^B ≤ #B * E τ_cov^B`, where
`t_min^B` is the infimum of the `E_a τ_b` over distinct `a`, `b` in `B`. -/
theorem sum_meanCoverTime_erase_add_le_card_mul [IsProbabilityMeasure ν] [DecidableEq S]
    {B : Finset S} (hB : ∀ y ∈ B, MeasurableSet ({y} : Set S)) (hcard : 1 < #B) :
    ∑ y ∈ B, κ.meanCoverTime ν (B.erase y) +
        ⨅ a ∈ B, ⨅ b ∈ B, ⨅ (_ : a ≠ b), κ.meanHittingTime (Measure.dirac a) {b} ≤
      (#B : ℝ≥0∞) * κ.meanCoverTime ν B := by
  set t := ⨅ a ∈ B, ⨅ b ∈ B, ⨅ (_ : a ≠ b), κ.meanHittingTime (Measure.dirac a) {b}
  set P := markovChainLaw ν κ
  set E : S → Set (ℕ → S) :=
    fun y => {ω | coverTime (B.erase y) ω < Function.hittingAfter ω {y} 0}
  by_cases htop : κ.meanCoverTime ν B = ⊤
  · rw [htop, ENNReal.mul_top (by exact_mod_cast (zero_lt_one.trans hcard).ne')]
    exact le_top
  have hmeas : ∀ y ∈ B, MeasurableSet (E y) :=
    fun y hy => (isStoppingTime_coverTime (B.erase y) fun z hz => hB z (mem_of_mem_erase hz))
      |>.measurableSpace_le _ (measurableSet_coverTime_lt_hittingAfter
        (fun z hz => hB z (mem_of_mem_erase hz)) (hB y hy))
  -- The mean cover time is finite, so `B` is covered almost surely, and then one of the
  -- pairwise disjoint events `E y` occurs: their probabilities add up to `1`.
  have hcov : ∀ᵐ ω ∂P, coverTime B ω ≠ ⊤ := by
    filter_upwards [ae_lt_top ((measurable_of_countable fun t : WithTop ℕ => ENat.toENNReal t).comp
      (measurable_coverTime hB)) (by rwa [meanCoverTime_def] at htop)] with ω hω
    exact (ENat.toENNReal_lt_top.mp hω).ne
  have hprob : ∑ y ∈ B, P (E y) = 1 := by
    rw [← measure_biUnion_finset (pairwiseDisjoint_setOf_coverTime_erase_lt B) hmeas]
    refine le_antisymm prob_le_one ?_
    rw [← measure_univ (μ := P)]
    refine measure_mono_ae (hcov.mono fun ω hω _ => ?_)
    obtain ⟨y, hy, h⟩ := exists_coverTime_erase_lt_hittingAfter hcard hω
    exact Set.mem_biUnion hy h
  have ht : ∀ y ∈ B, t ≤ ⨅ a ∈ B.erase y, κ.meanHittingTime (Measure.dirac a) {y} :=
    fun y hy => le_iInf₂ fun a ha => (iInf₂_le a (mem_of_mem_erase ha)).trans
      ((iInf₂_le y hy).trans (iInf_le _ (ne_of_mem_erase ha)))
  calc ∑ y ∈ B, κ.meanCoverTime ν (B.erase y) + t
      = ∑ y ∈ B, (κ.meanCoverTime ν (B.erase y) + t * P (E y)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hprob, mul_one]
    _ ≤ ∑ _y ∈ B, κ.meanCoverTime ν B := by
        refine Finset.sum_le_sum fun y hy => ?_
        have hne : (B.erase y).Nonempty := by
          rw [← card_pos, card_erase_of_mem hy]
          omega
        refine le_trans ?_ (meanCoverTime_erase_add_le hy hne
          (fun z hz => hB z (mem_of_mem_erase hz)) (hB y hy))
        gcongr
        exact ht y hy
    _ = (#B : ℝ≥0∞) * κ.meanCoverTime ν B := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **Matthews' lower bound for a target that is hit late from the start.** Let `B` be a finite
set of states and `t` a number at most the mean time to hit each state of `B` from the initial
law, and at most every `E_a τ_b` for distinct `a`, `b` in `B`. Then the mean cover time of `B` is
at least `t * H_#B`. -/
theorem mul_harmonic_le_meanCoverTime_of_le [IsProbabilityMeasure ν] {B : Finset S}
    (hB : ∀ y ∈ B, MeasurableSet ({y} : Set S)) {t : ℝ≥0∞}
    (hν : ∀ y ∈ B, t ≤ κ.meanHittingTime ν {y})
    (hab : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → t ≤ κ.meanHittingTime (Measure.dirac a) {b}) :
    t * ENNReal.ofReal (harmonic #B) ≤ κ.meanCoverTime ν B := by
  classical
  -- The recursion holds for the subsets of `B`; the other sets get the value `⊤`.
  have h := TauCeti.mul_harmonic_card_le_of_sum_erase_le_card_mul
    (f := fun C => if C ⊆ B then κ.meanCoverTime ν C else ⊤) (t := t) (fun C hC => ?_) B
  · simpa only [subset_refl, ↓reduceIte] using h
  by_cases hCB : C ⊆ B
  · simp only [hCB, ↓reduceIte, fun y => (erase_subset y C).trans hCB]
    rcases (Nat.one_le_iff_ne_zero.mpr (card_ne_zero.mpr hC)).eq_or_lt with hcard | hcard
    · obtain ⟨y, rfl⟩ := card_eq_one.mp hcard.symm
      simpa using hν y (hCB (mem_singleton_self y))
    · refine le_trans ?_ (sum_meanCoverTime_erase_add_le_card_mul (fun y hy => hB y (hCB hy))
        hcard)
      gcongr
      exact le_iInf₂ fun a ha => le_iInf₂ fun b hb => le_iInf fun hab' =>
        hab a (hCB ha) b (hCB hb) hab'
  · simp only [hCB, ↓reduceIte]
    rw [ENNReal.mul_top (by exact_mod_cast (card_pos.mpr hC).ne')]
    exact le_top

/-- **Starting in the target.** For an initial probability law and a nonempty finite set `A` of
states, the mean cover time of `A` is at least its least mean cover time from a state of `A`: by
the strong Markov property at the first entrance time of `A`, covering `A` takes at least as long
as covering it again from the state where the chain first enters `A`. -/
theorem iInf_meanCoverTime_dirac_le [IsProbabilityMeasure ν] {A : Finset S} (hne : A.Nonempty)
    (hA : ∀ y ∈ A, MeasurableSet ({y} : Set S)) :
    ⨅ x ∈ A, κ.meanCoverTime (Measure.dirac x) A ≤ κ.meanCoverTime ν A := by
  set c := ⨅ x ∈ A, κ.meanCoverTime (Measure.dirac x) A
  set P := markovChainLaw ν κ
  set τ : (ℕ → S) → WithTop ℕ := fun ω => Function.hittingAfter ω (A : Set S) 0
  have hAm : MeasurableSet (A : Set S) := by
    convert A.measurableSet_biUnion hA
    ext
    simp
  have hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => S)) τ :=
    Filtration.adapted_piLE.isStoppingTime_hittingAfter hAm
  have hτtop : MeasurableSet {ω | τ ω = ⊤} :=
    (measurableSet_singleton ⊤).preimage (hτ.measurable' (m := inferInstance))
  have hg : Measurable fun w : ℕ → S => ENat.toENNReal (coverTime A w) :=
    (measurable_of_countable fun t : WithTop ℕ => ENat.toENNReal t).comp (measurable_coverTime hA)
  by_cases hfin : P {ω | τ ω = ⊤} = 0
  · have hP : P {ω | τ ω ≠ ⊤} = 1 := by
      rw [← Set.compl_ofPred, prob_compl_eq_one_iff hτtop]
      exact hfin
    calc c = ∫⁻ _ in Set.univ ∩ {ω | τ ω ≠ ⊤}, c ∂P := by
          rw [MeasureTheory.setLIntegral_const, Set.univ_inter, hP, mul_one]
      _ ≤ ∫⁻ ω in Set.univ ∩ {ω | τ ω ≠ ⊤},
            ∫⁻ w, ENat.toENNReal (coverTime A w)
              ∂markovChainLaw (Measure.dirac (stoppedValue (fun n x => x n) τ ω)) κ ∂P := by
          refine setLIntegral_mono' (MeasurableSet.univ.inter hτtop.compl) fun ω hω => ?_
          rw [← meanCoverTime_def]
          exact iInf₂_le _ (Function.hittingAfter_mem_of_ne_top hω.2)
      _ = ∫⁻ ω in Set.univ ∩ {ω | τ ω ≠ ⊤},
            ENat.toENNReal (coverTime A (stoppedValue (fun n => (shift S)^[n]) τ ω)) ∂P :=
          (Measure.setLIntegral_stoppedValue_shift_iterate_markovChainLaw ν κ hτ
            MeasurableSet.univ hg).symm
      _ ≤ ∫⁻ ω in Set.univ ∩ {ω | τ ω ≠ ⊤}, ENat.toENNReal (coverTime A ω) ∂P := by
          refine setLIntegral_mono' (MeasurableSet.univ.inter hτtop.compl) fun ω hω => ?_
          obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hω.2
          have hθ : stoppedValue (fun n => (shift S)^[n]) τ ω = (shift S)^[n] ω := by
            simp only [stoppedValue, ← hn, WithTop.untopA, WithTop.untopD_coe]
          rw [hθ, coverTime_eq_coverTime_shift_iterate_add hne hn.le]
          exact le_self_add.trans_eq (ENat.toENNReal_add _ _).symm
      _ ≤ κ.meanCoverTime ν A :=
          (setLIntegral_le_lintegral _ _).trans_eq (meanCoverTime_def κ ν A).symm
  · -- If `A` is missed with positive probability, then so is some state of `A`.
    have hsub : {ω | τ ω = ⊤} ⊆ {ω | ENat.toENNReal (coverTime A ω) = ⊤} := fun ω hω => by
      obtain ⟨y, hy⟩ := hne
      rw [Set.mem_ofPred_eq] at hω ⊢
      exact ENat.toENNReal_eq_top.mpr (top_le_iff.mp (hω.ge.trans
        ((Function.hittingAfter_set_antitone ω 0 (Set.singleton_subset_iff.mpr hy)).trans
          (hittingAfter_le_coverTime hy ω))))
    rw [meanCoverTime_def, lintegral_eq_top_of_measure_eq_top_ne_zero hg.aemeasurable
      fun h => hfin (measure_mono_null hsub h)]
    exact le_top

/-- **Matthews' lower bound.** For an initial probability law and a finite set `A` of states, the
mean cover time of `A` is at least `t_min^A * (1 + 1/2 + ... + 1/(#A - 1))`, where `t_min^A` is
the infimum of the `E_a τ_b` over distinct `a`, `b` in `A`. -/
theorem mul_harmonic_le_meanCoverTime [IsProbabilityMeasure ν] {A : Finset S}
    (hA : ∀ y ∈ A, MeasurableSet ({y} : Set S)) :
    (⨅ a ∈ A, ⨅ b ∈ A, ⨅ (_ : a ≠ b), κ.meanHittingTime (Measure.dirac a) {b}) *
      ENNReal.ofReal (harmonic (#A - 1)) ≤ κ.meanCoverTime ν A := by
  classical
  set t := ⨅ a ∈ A, ⨅ b ∈ A, ⨅ (_ : a ≠ b), κ.meanHittingTime (Measure.dirac a) {b}
  have ht : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → t ≤ κ.meanHittingTime (Measure.dirac a) {b} :=
    fun a ha b hb hab => (iInf₂_le a ha).trans ((iInf₂_le b hb).trans (iInf_le _ hab))
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  refine le_trans (le_iInf₂ fun x hx => ?_) (iInf_meanCoverTime_dirac_le hne hA)
  -- From a state `x ∈ A`, visited at time `0`, covering `A` is covering `A.erase x`, a set whose
  -- states are all hit late from `x`.
  have hcover : κ.meanCoverTime (Measure.dirac x) A =
      κ.meanCoverTime (Measure.dirac x) (A.erase x) := by
    rw [← meanCoverTime_dirac_insert_self (hA x hx) (A.erase x), insert_erase hx]
  rw [hcover, ← card_erase_of_mem hx]
  exact mul_harmonic_le_meanCoverTime_of_le (fun y hy => hA y (mem_of_mem_erase hy))
    (fun y hy => ht x hx y (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm)
    fun a ha b hb hab => ht a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) hab

end ProbabilityTheory.Kernel
