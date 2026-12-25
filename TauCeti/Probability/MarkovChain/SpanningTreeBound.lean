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

The mean time to cover a finite set `A` satisfies the triangle inequality
`E_ν τ_cov^A ≤ E_ν τ_y + E_y τ_cov^A` for every state `y`
(`ProbabilityTheory.Kernel.meanCoverTime_le_meanHittingTime_add`). Applied along a walk
`x = v_0, …, v_k` in a graph on the states, this bounds the mean time for the chain started at `x`
to cover the vertices of the walk by `∑ i, E_{v_{i-1}} τ_{v_i}`. A closed walk that crosses every
edge of `G` once in each direction visits every state, and gives the bound.

## Main statements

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

open MeasureTheory Finset

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ] {G : SimpleGraph S}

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
