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
# Matthews' upper bound on the mean cover time

For a Markov chain, write `t_hit = ⨆ a, ⨆ b, E_a τ_b` for the largest mean hitting time and
`H_k = 1 + 1/2 + ... + 1/k`. The main statement is Matthews' bound for a finite set: for every
initial probability law and every finite set `B` of states, the mean cover time of `B` satisfies
`E τ_cov^B ≤ t_hit * H_#B`. On a finite state space with `n` states, from every starting state
`x`, the state `x` is visited at time `0`, and this gives `E_x τ_cov ≤ t_hit * H_(n - 1)`.

The proof here uses no random ordering of the states. For a finite set `B` of states and `y ∈ B`,
let `T = τ_cov^(B \ {y})`. Along each path, `τ_cov^B ≤ T + 1{T < τ_y} * τ_y ∘ θ_T`, and the
events `{τ_cov^(B \ {y}) < τ_y}`, `y ∈ B`, are pairwise disjoint: on each path only the state of
`B` that is visited last can occur. The strong Markov property at `T` bounds the mean of the
second term by `t_hit * ℙ(T < τ_y)`. A sum over `y ∈ B` gives
`#B * E τ_cov^B ≤ ∑ y ∈ B, E τ_cov^(B \ {y}) + t_hit`, and an induction on `#B`
(`TauCeti.le_mul_harmonic_card_of_card_mul_le_sum_erase`) gives `E τ_cov^B ≤ t_hit * H_#B`.

No irreducibility is needed: if some state does not reach some other state, then
`t_hit = ⊤`, and the bound is trivial for `n ≥ 2`.

## Main statements

* `ProbabilityTheory.Kernel.meanCoverTime_le_mul_harmonic`: for every initial probability law
  and every finite set `B`, `E τ_cov^B ≤ t_hit * H_#B`.
* `ProbabilityTheory.Kernel.meanCoverTime_dirac_univ_le_mul_harmonic`: its corollary
  `E_x τ_cov ≤ t_hit * H_(n - 1)` from a fixed state `x` on `n` states.
* `ProbabilityTheory.Kernel.card_mul_meanCoverTime_le`: the recursion
  `#B * E τ_cov^B ≤ ∑ y ∈ B, E τ_cov^(B \ {y}) + t_hit`.
* `ProbabilityTheory.Kernel.meanCoverTime_le_meanCoverTime_erase_add`: the step at one state.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov chains and mixing times*,
  second edition, American Mathematical Society, 2017, Theorem 11.2.
* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  Theorem 2.22.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Finset
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] {κ : Kernel S S}
  [IsMarkovKernel κ] {ν : Measure S}

/-- **One step of Matthews' bound.** Covering `B` takes, in mean, at most the mean time to cover
`B.erase y`, plus `t_hit` times the probability that `y` is not yet visited at that time. -/
theorem meanCoverTime_le_meanCoverTime_erase_add [DecidableEq S] (B : Finset S) (y : S) :
    κ.meanCoverTime ν B ≤ κ.meanCoverTime ν (B.erase y) +
      (⨆ a, ⨆ b, κ.meanHittingTime (Measure.dirac a) {b}) * markovChainLaw ν κ
        {ω | coverTime (B.erase y) ω < hittingAfter (fun n (w : ℕ → S) => w n) {y} 0 ω} := by
  set t := ⨆ a, ⨆ b, κ.meanHittingTime (Measure.dirac a) {b}
  set T := coverTime (B.erase y)
  set E := {ω | T ω < hittingAfter (fun n (w : ℕ → S) => w n) {y} 0 ω}
  set P := markovChainLaw ν κ
  have hT := isStoppingTime_coverTime (B.erase y) fun z _ => measurableSet_singleton z
  have hEF : MeasurableSet[hT.measurableSpace] E := measurableSet_coverTime_lt_hittingAfter
    (fun z _ => measurableSet_singleton z) (measurableSet_singleton y)
  have hE : MeasurableSet E := hT.measurableSpace_le _ hEF
  have hEsub : E ∩ {ω | T ω ≠ ⊤} = E :=
    Set.inter_eq_left.mpr fun _ hω => hω.out.ne_top
  have hg : Measurable fun w : ℕ → S =>
      ENat.toENNReal (hittingAfter (fun n (w : ℕ → S) => w n) {y} 0 w) :=
    (measurable_of_countable fun t : WithTop ℕ => ENat.toENNReal t).comp
      (measurable_hittingAfter_coord (measurableSet_singleton y) 0)
  have hTm : Measurable fun ω => ENat.toENNReal (T ω) :=
    (measurable_of_countable fun t : WithTop ℕ => ENat.toENNReal t).comp
      (measurable_coverTime fun z _ => measurableSet_singleton z)
  -- The strong Markov property at `T` bounds the mean of the second term by `t * P E`.
  have hsecond : ∫⁻ ω, E.indicator (fun w => ENat.toENNReal
      (hittingAfter (fun n (w : ℕ → S) => w n) {y} 0 (stoppedValue (fun n => (shift S)^[n]) T w)))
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
          (hittingAfter (fun n (w : ℕ → S) => w n) {y} 0
            (stoppedValue (fun n => (shift S)^[n]) T w))) ω) ∂P :=
        lintegral_mono fun ω => toENNReal_coverTime_le_add_indicator B y ω
    _ ≤ κ.meanCoverTime ν (B.erase y) + t * P E := by
        rw [lintegral_add_left hTm, meanCoverTime_def]
        gcongr

/-- **The recursion of Matthews' bound.** For an initial probability law and a finite set `B`,
`#B * E τ_cov^B ≤ ∑ y ∈ B, E τ_cov^(B \ {y}) + t_hit`. -/
theorem card_mul_meanCoverTime_le [IsProbabilityMeasure ν] [DecidableEq S] (B : Finset S) :
    (#B : ℝ≥0∞) * κ.meanCoverTime ν B ≤ ∑ y ∈ B, κ.meanCoverTime ν (B.erase y) +
      ⨆ a, ⨆ b, κ.meanHittingTime (Measure.dirac a) {b} := by
  set t := ⨆ a, ⨆ b, κ.meanHittingTime (Measure.dirac a) {b}
  have hdisj := pairwiseDisjoint_setOf_coverTime_erase_lt B
  have hmeas : ∀ y ∈ B, MeasurableSet
      {ω | coverTime (B.erase y) ω < hittingAfter (fun n (w : ℕ → S) => w n) {y} 0 ω} :=
    fun y _ => (isStoppingTime_coverTime (B.erase y) fun z _ => measurableSet_singleton z)
      |>.measurableSpace_le _ (measurableSet_coverTime_lt_hittingAfter
        (fun z _ => measurableSet_singleton z) (measurableSet_singleton y))
  have hprob : ∑ y ∈ B, markovChainLaw ν κ
      {ω | coverTime (B.erase y) ω < hittingAfter (fun n (w : ℕ → S) => w n) {y} 0 ω} ≤ 1 := by
    rw [← measure_biUnion_finset hdisj hmeas]
    exact prob_le_one
  calc (#B : ℝ≥0∞) * κ.meanCoverTime ν B = ∑ _y ∈ B, κ.meanCoverTime ν B := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ B, (κ.meanCoverTime ν (B.erase y) + t * markovChainLaw ν κ
          {ω | coverTime (B.erase y) ω < hittingAfter (fun n (w : ℕ → S) => w n) {y} 0 ω}) :=
        Finset.sum_le_sum fun y _ => meanCoverTime_le_meanCoverTime_erase_add B y
    _ ≤ ∑ y ∈ B, κ.meanCoverTime ν (B.erase y) + t := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        gcongr
        exact (mul_le_mul_right hprob t).trans_eq (mul_one t)

/-- **Matthews' bound for a finite set.** For an initial probability law and a finite set `B` of
states, `E τ_cov^B ≤ t_hit * H_#B`, where `t_hit` is the supremum of the `E_a τ_b`. -/
theorem meanCoverTime_le_mul_harmonic [IsProbabilityMeasure ν] (B : Finset S) :
    κ.meanCoverTime ν B ≤
      (⨆ a, ⨆ b, κ.meanHittingTime (Measure.dirac a) {b}) * ENNReal.ofReal (harmonic #B) := by
  classical
  exact TauCeti.le_mul_harmonic_card_of_card_mul_le_sum_erase meanCoverTime_empty
    (fun B _ => card_mul_meanCoverTime_le B) B

/-- **Matthews' upper bound on the mean cover time.** On a finite state space with `n` states,
from every starting state `x`, `E_x τ_cov ≤ t_hit * (1 + 1/2 + ... + 1/(n - 1))`, where
`t_hit = max_{a, b} E_a τ_b`. -/
theorem meanCoverTime_dirac_univ_le_mul_harmonic [Fintype S] (κ : Kernel S S) [IsMarkovKernel κ]
    (x : S) :
    κ.meanCoverTime (Measure.dirac x) univ ≤
      (⨆ a, ⨆ b, κ.meanHittingTime (Measure.dirac a) {b}) *
        ENNReal.ofReal (harmonic (Fintype.card S - 1)) := by
  classical
  rw [← insert_erase (mem_univ x), meanCoverTime_dirac_insert_self, ← card_univ,
    ← card_erase_of_mem (mem_univ x)]
  exact meanCoverTime_le_mul_harmonic _

end ProbabilityTheory.Kernel
