/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.Probability.MarkovChain.CoverTime
import TauCeti.Combinatorics.SimpleGraph.Walk.DoubleTracing

/-!
# The spanning tree bound on the mean cover time

Let `G` be a connected graph on the finite state space of a Markov chain, for instance a tree. From
every starting state `x`, the mean cover time is at most the sum of the mean hitting times along
the edges of `G`, each edge taken in both directions:

`E_x τ_cov ≤ ∑_{(a, b) : a ~ b in G} E_a τ_b`.

The graph `G` need not be related to the transitions of the chain. When `G` is a tree on `n` states
the sum has `2 (n - 1)` terms.

The mean time to cover a finite set `A` satisfies a triangle inequality: the chain covers `A` at
the latest when, after its first visit to a state `y`, it has covered `A` afresh, and by the strong
Markov property the mean time this takes from `y` is `E_y τ_cov^A`. So
`E_ν τ_cov^A ≤ E_ν τ_y + E_y τ_cov^A` for every state `y`. Applied along a walk `x = v_0, …, v_k` in
a graph on the states, this bounds the mean time for the chain started at `x` to cover the vertices
of the walk by `∑ i, E_{v_{i-1}} τ_{v_i}`. A closed walk that crosses every edge of `G` once in each
direction visits every state, and gives the bound.

## Main statements

* `ProbabilityTheory.Kernel.meanCoverTime_le_meanHittingTime_add`: the triangle inequality
  `E_ν τ_cov^A ≤ E_ν τ_y + E_y τ_cov^A`.
* `ProbabilityTheory.Kernel.meanCoverTime_dirac_support_le_sum_darts`: from the first vertex of a
  walk, the mean time to cover the vertices of the walk is at most the sum of the mean hitting times
  along its steps.
* `ProbabilityTheory.Kernel.meanCoverTime_dirac_univ_le_sum_dart`: **the spanning tree bound**, for
  every connected graph on the states.

## References

* R. Aleliunas, R. M. Karp, R. J. Lipton, L. Lovász and C. Rackoff, Random walks, universal
  traversal sequences, and the complexity of maze problems, *20th Annual Symposium on Foundations
  of Computer Science* (1979), 218–223.
* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov chains and mixing times*,
  second edition, American Mathematical Society, 2017, §11.4, Theorem 11.5.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Finset
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S]

/-- **The triangle inequality for mean cover times.** From any initial probability law, the mean
time to cover a finite set `A` is at most the mean time to hit a state `y` plus the mean time to
cover `A` from `y`. For `A = {z}` this is the triangle inequality `E_ν τ_z ≤ E_ν τ_y + E_y τ_z` for
mean hitting times. -/
theorem meanCoverTime_le_meanHittingTime_add {κ : Kernel S S} [IsMarkovKernel κ] {ν : Measure S}
    [IsProbabilityMeasure ν] {A : Finset S} (hA : ∀ z ∈ A, MeasurableSet ({z} : Set S)) {y : S}
    (hy : MeasurableSet ({y} : Set S)) :
    κ.meanCoverTime ν A ≤ κ.meanHittingTime ν {y} + κ.meanCoverTime (Measure.dirac y) A := by
  set τ : (ℕ → S) → WithTop ℕ := fun ω => Function.hittingAfter ω {y} 0
  set θ := stoppedValue (fun n => (shift S)^[n]) τ
  have hτ : Measurable τ := measurable_hittingAfter_coord hy 0
  have hθ : Measurable θ :=
    measurable_stoppedValue_of_countable (fun n => measurable_shift_iterate n) hτ
  have hτm : Measurable fun ω => ENat.toENNReal (τ ω) :=
    (measurable_of_countable fun t : WithTop ℕ => ENat.toENNReal t).comp hτ
  have hg : Measurable fun ω : ℕ → S => ENat.toENNReal (coverTime A ω) :=
    (measurable_of_countable fun t : WithTop ℕ => ENat.toENNReal t).comp (measurable_coverTime hA)
  -- At time `τ` the chain is at `y`, so its path from then on is that of the chain from `y`.
  have hfuture : ∫⁻ ω in {ω | τ ω ≠ ⊤}, ENat.toENNReal (coverTime A (θ ω)) ∂markovChainLaw ν κ ≤
      κ.meanCoverTime (Measure.dirac y) A := by
    have hlaw := Measure.markovChainLaw_restrict_map_successiveVisit_eq_smul ν κ hy 0
    simp only [successiveVisit_zero] at hlaw
    rw [← MeasureTheory.lintegral_map hg hθ, hlaw, lintegral_smul_measure, smul_eq_mul,
      meanCoverTime_def]
    exact mul_le_of_le_one_left' prob_le_one
  calc κ.meanCoverTime ν A
      ≤ ∫⁻ ω, ENat.toENNReal (τ ω) + {ω | τ ω ≠ ⊤}.indicator
          (fun ω => ENat.toENNReal (coverTime A (θ ω))) ω ∂markovChainLaw ν κ := by
        rw [meanCoverTime_def]
        refine lintegral_mono fun ω => ?_
        rcases eq_or_ne (τ ω) ⊤ with h | h
        · rw [ENat.toENNReal_eq_top.2 h, top_add]
          exact le_top
        obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h
        have hθω : θ ω = (shift S)^[n] ω := stoppedValue_of_eq hn.symm
        rw [Set.indicator_of_mem h, hθω, ← hn, add_comm]
        exact (ENat.toENNReal_mono (coverTime_le_coverTime_shift_iterate_add A ω n)).trans_eq
          (ENat.toENNReal_add _ _)
    _ ≤ κ.meanHittingTime ν {y} + κ.meanCoverTime (Measure.dirac y) A := by
        rw [lintegral_add_left hτm,
          lintegral_indicator (measurableSet_hittingAfter_coord_ne_top hy 0), ← meanHittingTime_def]
        gcongr

variable (κ : Kernel S S) [IsMarkovKernel κ] {G : SimpleGraph S}

/-- **Covering a walk.** For a walk in a graph on the states, from `x`, the mean time for the chain
started at `x` to visit every vertex of the walk is at most the sum, over the steps from `a` to `b`
of the walk, of the mean time to hit `b` from `a`. -/
theorem meanCoverTime_dirac_support_le_sum_darts [DecidableEq S] {x y : S} (p : G.Walk x y)
    (hp : ∀ z ∈ p.support, MeasurableSet ({z} : Set S)) :
    κ.meanCoverTime (Measure.dirac x) p.support.toFinset ≤
      (p.darts.map fun d => κ.meanHittingTime (Measure.dirac d.fst) {d.snd}).sum := by
  induction p with
  | @nil u => simp [meanHittingTime_dirac_of_mem (hp u (by simp)) (Set.mem_singleton u)]
  | @cons u v w h p ih =>
    obtain ⟨hu, hp⟩ : MeasurableSet {u} ∧ ∀ z ∈ p.support, MeasurableSet {z} := by simpa using hp
    -- The start `u` is covered at time `0`; go to `v` first and then cover the rest of the walk.
    have h := (meanCoverTime_le_meanHittingTime_add (κ := κ) (ν := Measure.dirac u)
      (A := p.support.toFinset) (by simpa using hp) (hp v p.start_mem_support)).trans
        (add_le_add le_rfl (ih hp))
    simpa [hu] using h

/-- **The spanning tree bound for a Markov chain.** On a finite state space let `G` be a connected
graph on the states, for instance a tree. From every starting state `x`, the mean cover time is at
most the sum of the mean hitting times `E_a τ_b` over the ordered pairs `(a, b)` of adjacent
vertices of `G`. The edges of `G` need not be transitions of the chain. -/
theorem meanCoverTime_dirac_univ_le_sum_dart [Fintype S] [MeasurableSingletonClass S]
    [DecidableRel G.Adj] (hG : G.Preconnected) (x : S) :
    κ.meanCoverTime (Measure.dirac x) univ ≤
      ∑ d : G.Dart, κ.meanHittingTime (Measure.dirac d.fst) {d.snd} := by
  classical
  obtain ⟨p, hnodup, hmem⟩ := hG.exists_walk_nodup_darts_and_forall_mem x
  have hsupp : p.support.toFinset = univ :=
    eq_univ_of_forall fun v => List.mem_toFinset.2 (hG.mem_support_of_forall_mem_darts hmem v)
  have hdarts : p.darts.toFinset = univ := eq_univ_of_forall fun d => List.mem_toFinset.2 (hmem d)
  rw [← hsupp, ← hdarts, List.sum_toFinset _ hnodup]
  exact κ.meanCoverTime_dirac_support_le_sum_darts p fun z _ => measurableSet_singleton z

end ProbabilityTheory.Kernel
