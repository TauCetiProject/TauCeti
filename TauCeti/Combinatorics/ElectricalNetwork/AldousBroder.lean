/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.FirstEntranceTree
public import TauCeti.Combinatorics.ElectricalNetwork.UniformSpanningTree
import Mathlib.MeasureTheory.Integral.Indicator
import TauCeti.Combinatorics.ElectricalNetwork.RootedTreeChain

/-!
# The Aldous–Broder theorem

Run the random walk of a connected finite electrical network until it has visited every vertex, and
keep, for each vertex other than the starting one, the edge by which the walk first entered it.
These edges form a spanning tree, the first-entrance tree `TauCeti.firstEntranceTree` of the path.
The **Aldous–Broder theorem** says that this tree has the law of the weighted uniform spanning tree
`TauCeti.ElectricalNetwork.ust`: each spanning tree `T` occurs with probability `w(T) / Z`, where
`w(T) = ∏_{e ∈ T} c e` and `Z` is the sum of these weights. The law does not depend on where the
walk starts. For the network `SimpleGraph.unitNetwork G` of a graph `G`, with conductance `1` on the
edges and no loops, the walk is the simple random walk on `G` and the tree is uniform among the
spanning trees of `G`.

## The proof

The weight `c(r) w(T)` of rooted spanning trees is stationary for the chain that moves the root by
the walk (`TauCeti.ElectricalNetwork.sum_cond_mul_prod_edgeCond_treeStep`). As `c(r, r')` is
symmetric, this says that the weights `w` are preserved by the following step, for the walk started
at any vertex `x`: let the walk go from `x` to `y`, and move the root of a tree from `y` back to
`x`. Iterating with the Markov property, for every `n` and every spanning tree `T'`,

`∑_T w(T) P_x(moving the root of T back along ω from time n to time 0 gives T') = w(T')`.

Once `ω` has visited every vertex by time `n`, moving the root of any spanning tree back along `ω`
gives the first-entrance tree of `ω`, whatever `T` was
(`Finset.treeStepBack_eq_firstEntranceTree`). The walk visits every vertex almost surely, so in the
limit `n → ∞` the identity becomes `Z P_x(first-entrance tree = T') = w(T')`.

This argument looks at the walk from a fixed time back to its start, as in coupling from the past.
It needs neither the reversal of the stationary walk nor the uniqueness of the stationary law of the
chain of rooted trees.

## Main results

* `TauCeti.ElectricalNetwork.map_firstEntranceTree`: the **Aldous–Broder theorem**.
* `TauCeti.ElectricalNetwork.map_firstEntranceTree_ne_ust`: it fails on every network that is not
  preconnected.
* `SimpleGraph.markovChainLaw_firstEntranceTree_unitNetwork`: the first-entrance tree of the simple
  random walk is uniform among the spanning trees.

## References

* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  §4.4, Corollary 4.9.
* D. J. Aldous, *The random walk construction of uniform spanning trees and uniform labelled trees*,
  SIAM J. Discrete Math. 3 (1990), 450–465.
* A. Z. Broder, *Generating random spanning trees*, 30th Annual Symposium on Foundations of
  Computer Science (1989), 442–447.
* J. G. Propp and D. B. Wilson, *How to get a perfectly random sample from a generic Markov chain
  and generate a random spanning tree of a directed graph*, J. Algorithms 27 (1998), 170–217, for
  coupling from the past.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph TauCeti.Probability
open scoped ENNReal Topology

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]
  (N : ElectricalNetwork V) [DecidableRel N.graph.Adj]

/-- **The tree weights are preserved by a step of the walk.** If the walk goes from `x` to `y` and
the root of a spanning tree moves from `y` back to `x`, the weights `w(T)` of the spanning trees are
carried to themselves. This is the stationarity of the rooted weight `c(r) w(T)`, read through the
symmetry of the conductances. -/
private theorem sum_walk_mul_sum_treeStep (x : V) {T' : Finset (Sym2 V)}
    (hT' : T' ∈ N.graph.spanningTrees) :
    ∑ y, N.walk x {y} * ∑ T ∈ N.graph.spanningTrees with treeStep T y x = T',
        ENNReal.ofReal (∏ e ∈ T, N.edgeCond e) =
      ENNReal.ofReal (∏ e ∈ T', N.edgeCond e) := by
  have hw (T : Finset (Sym2 V)) : 0 ≤ ∏ e ∈ T, N.edgeCond e :=
    prod_nonneg fun e _ => N.edgeCond_nonneg e
  rcases (N.weight_nonneg x).eq_or_lt with hx | hx
  · -- The walk stays at a vertex of weight `0`.
    rw [sum_eq_single_of_mem x (mem_univ x) fun y _ hyx => by
      simp [N.walk_apply_of_weight_eq_zero hx.symm, hyx.symm]]
    simp [N.walk_apply_of_weight_eq_zero hx.symm, filter_eq', hT']
  · -- Multiply by `c(x)`, and use `c(x) p(x, y) = c(y, x)`.
    refine (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 hx).ne' ENNReal.ofReal_ne_top).1 ?_
    rw [← ENNReal.ofReal_mul hx.le, ← N.sum_cond_mul_prod_edgeCond_treeStep x hT', mul_sum,
      ENNReal.ofReal_sum_of_nonneg fun y _ => sum_nonneg fun T _ =>
        mul_nonneg (N.nonneg y x) (hw T)]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_assoc, N.ofReal_weight_mul_walk_apply_singleton, N.symm x y, ← mul_sum,
      ENNReal.ofReal_mul (N.nonneg y x), ENNReal.ofReal_sum_of_nonneg fun T _ => hw T]

/-- **One step of the walk.** The probability that moving the root of `T` back from time `n + 1`
along the walk from `x` gives `T'`, through the first step of the walk: the walk goes to some `y`,
moving the root back along the walk from `y` gives a spanning tree `S`, and
`treeStep S y x = T'`. -/
private theorem markovChainLaw_treeStepBack_succ {T : Finset (Sym2 V)}
    (hT : T ∈ N.graph.spanningTrees) (T' : Finset (Sym2 V)) (n : ℕ) (x : V) :
    markovChainLaw (Measure.dirac x) N.walk {ω | T.treeStepBack (n + 1) ω = T'} =
      ∑ y, N.walk x {y} * ∑ S ∈ N.graph.spanningTrees with treeStep S y x = T',
        markovChainLaw (Measure.dirac y) N.walk {ω | T.treeStepBack n ω = S} := by
  set E : Set (ℕ → V) := {ω | treeStep (T.treeStepBack n ω) (ω 0) x = T'}
  have hE : MeasurableSet E :=
    ((measurable_of_countable fun q : Finset (Sym2 V) × V => treeStep q.1 q.2 x).comp
      ((measurable_treeStepBack T n).prodMk (measurable_pi_apply 0)))
      (measurableSet_singleton T')
  -- Almost surely the walk starts at `x`, and the event is about the walk seen from time `1`.
  have h₁ : markovChainLaw (Measure.dirac x) N.walk {ω | T.treeStepBack (n + 1) ω = T'} =
      markovChainLaw (Measure.dirac x) N.walk ((shift V)^[1] ⁻¹' E) := by
    refine measure_congr ?_
    filter_upwards [markovChainLaw_dirac_ae_apply_zero N.walk x] with ω hω
    rw [Set.mem_preimage, shift_iterate_eq_reindex 1, treeStepBack_succ, hω, Set.mem_ofPred_eq]
  rw [h₁, markovChainLaw_dirac_preimage_shift_iterate N.walk 1 hE, pow_one, lintegral_fintype]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_comm]
  congr 1
  -- For the walk from `y`, split the event by the spanning tree reached.
  simp only [← Set.preimage_singleton]
  rw [sum_measure_preimage_singleton _ fun S _ =>
    measurable_treeStepBack T n (measurableSet_singleton S)]
  refine measure_congr ?_
  filter_upwards [markovChainLaw_dirac_ae_apply_zero N.walk y,
    N.walk.ae_forall_apply_singleton_ne_zero (Measure.dirac y)] with ω hω hstep
  have hmem := treeStepBack_mem_spanningTrees hT (n := n) fun k _ hk =>
    N.adj_of_walk_apply_singleton_ne_zero hk (hstep k)
  simp [E, hω, -mem_spanningTrees, hmem]

/-- **The tree weights are preserved by the walk.** Give each spanning tree `T` the weight `w(T)`
and move its root back along the walk from `x`, from time `n` to time `0`. Then each spanning tree
`T'` receives the weight `w(T')`. -/
private theorem sum_mul_markovChainLaw_treeStepBack {T' : Finset (Sym2 V)}
    (hT' : T' ∈ N.graph.spanningTrees) (n : ℕ) (x : V) :
    ∑ T ∈ N.graph.spanningTrees, ENNReal.ofReal (∏ e ∈ T, N.edgeCond e) *
        markovChainLaw (Measure.dirac x) N.walk {ω | T.treeStepBack n ω = T'} =
      ENNReal.ofReal (∏ e ∈ T', N.edgeCond e) := by
  induction n generalizing T' x with
  | zero =>
    rw [sum_eq_single_of_mem T' hT' fun T _ hT => by simp [hT]]
    simp
  | succ n ih =>
    rw [← N.sum_walk_mul_sum_treeStep x hT',
      sum_congr rfl fun T hT => by rw [N.markovChainLaw_treeStepBack_succ hT T' n x, mul_sum]]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_congr rfl fun S hS => ih (mem_filter.1 hS).1 y, sum_comm, mul_sum]
    exact sum_congr rfl fun T _ => by rw [mul_left_comm, mul_sum]

/-- The law of the first-entrance tree of the walk from a vertex, multiplied out: the probability
that it is the spanning tree `T'`, times the total weight of the spanning trees, is the weight of
`T'`. -/
private theorem sum_mul_markovChainLaw_firstEntranceTree {T' : Finset (Sym2 V)}
    (hT' : T' ∈ N.graph.spanningTrees) (x : V) :
    ENNReal.ofReal (∑ T ∈ N.graph.spanningTrees, ∏ e ∈ T, N.edgeCond e) *
        markovChainLaw (Measure.dirac x) N.walk {ω | firstEntranceTree ω = T'} =
      ENNReal.ofReal (∏ e ∈ T', N.edgeCond e) := by
  have hN : N.graph.Preconnected := (spanningTrees_nonempty_iff.1 ⟨_, hT'⟩).preconnected
  -- Almost surely, `T.treeStepBack n` is the first-entrance tree from the cover time on.
  have hlim : ∀ T ∈ N.graph.spanningTrees, Tendsto
      (fun n => markovChainLaw (Measure.dirac x) N.walk {ω | T.treeStepBack n ω = T'}) atTop
      (𝓝 (markovChainLaw (Measure.dirac x) N.walk {ω | firstEntranceTree ω = T'})) := by
    intro T hT
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _
      (measurable_firstEntranceTree (measurableSet_singleton T'))
      (fun n => measurable_treeStepBack T n (measurableSet_singleton T')) ?_
    filter_upwards [N.ae_forall_exists_apply_eq hN (Measure.dirac x)] with ω hcover
    choose τ hτ using hcover
    filter_upwards [eventually_ge_atTop (univ.sup τ)] with n hn
    rw [treeStepBack_eq_firstEntranceTree hT fun u =>
      ⟨τ u, (le_sup (mem_univ u)).trans hn, hτ u⟩]
  have h := tendsto_finsetSum N.graph.spanningTrees fun T hT =>
    ENNReal.Tendsto.const_mul (hlim T hT)
      (.inr (ENNReal.ofReal_ne_top (r := ∏ e ∈ T, N.edgeCond e)))
  simp only [N.sum_mul_markovChainLaw_treeStepBack hT'] at h
  rw [ENNReal.ofReal_sum_of_nonneg fun T _ => prod_nonneg fun e _ => N.edgeCond_nonneg e, sum_mul]
  exact tendsto_nhds_unique h tendsto_const_nhds

omit [DecidableRel N.graph.Adj] in
/-- **The Aldous–Broder theorem.** On a preconnected network, in particular on a connected one, the
first-entrance tree of the random walk, from any starting vertex and more generally from any initial
probability law, has the law of the weighted uniform spanning tree. Without preconnectedness there
is no spanning tree and `N.ust = 0`, while the first-entrance tree still has a probability law. -/
theorem map_firstEntranceTree (hN : N.graph.Preconnected) (ν : Measure V)
    [IsProbabilityMeasure ν] :
    (markovChainLaw ν N.walk).map firstEntranceTree = N.ust := by
  classical
  -- For the walk from a vertex, compare the masses of the edge sets.
  have hdirac (x : V) :
      (markovChainLaw (Measure.dirac x) N.walk).map firstEntranceTree = N.ust := by
    have hZ := N.sum_prod_edgeCond_pos_iff.2 { preconnected := hN, nonempty := ⟨x⟩ }
    refine Measure.ext_of_singleton fun T => ?_
    rw [Measure.map_apply measurable_firstEntranceTree (measurableSet_singleton T)]
    by_cases hT : T ∈ N.graph.spanningTrees
    · rw [N.ust_singleton_of_mem hT, ENNReal.ofReal_div_of_pos hZ, ENNReal.eq_div_iff
        (ENNReal.ofReal_pos.2 hZ).ne' ENNReal.ofReal_ne_top]
      exact N.sum_mul_markovChainLaw_firstEntranceTree hT x
    · rw [N.ust_singleton_of_notMem hT]
      refine measure_mono_null (fun ω hω => ?_)
        (N.ae_firstEntranceTree_mem_spanningTrees hN (Measure.dirac x))
      exact fun h => hT (Set.mem_singleton_iff.1 hω ▸ h)
  -- The walk with initial law `ν` is the mixture over `ν` of the walks from the vertices.
  rw [Measure.markovChainLaw_eq_comp,
    Measure.map_bind (Kernel.aemeasurable _) measurable_firstEntranceTree.aemeasurable]
  simp only [Kernel.markovChainKernel_apply, hdirac, Measure.bind_const, measure_univ, one_smul]

omit [DecidableRel N.graph.Adj] in
/-- On a preconnected network, the first-entrance tree of the walk is the edge set `T` with the
probability that `T` has under the weighted uniform spanning tree. -/
theorem markovChainLaw_firstEntranceTree_eq (hN : N.graph.Preconnected) (ν : Measure V)
    [IsProbabilityMeasure ν] (T : Finset (Sym2 V)) :
    markovChainLaw ν N.walk {ω | firstEntranceTree ω = T} = N.ust {T} := by
  rw [← N.map_firstEntranceTree hN ν,
    Measure.map_apply measurable_firstEntranceTree (measurableSet_singleton T),
    Set.preimage_singleton]

omit [DecidableRel N.graph.Adj] in
/-- On a network that is not preconnected, the first-entrance tree of the walk does not have the law
of the weighted uniform spanning tree: that is the zero measure, as there is no spanning tree. -/
theorem map_firstEntranceTree_ne_ust (hN : ¬N.graph.Preconnected) (ν : Measure V)
    [IsProbabilityMeasure ν] :
    (markovChainLaw ν N.walk).map firstEntranceTree ≠ N.ust := by
  rw [N.ust_eq_zero_of_not_connected fun h => hN h.preconnected]
  exact IsProbabilityMeasure.ne_zero _

end TauCeti.ElectricalNetwork

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The simple random walk draws a uniform spanning tree.** Each spanning tree of a graph is the
first-entrance tree of the simple random walk with probability one over the number of spanning
trees. -/
theorem markovChainLaw_firstEntranceTree_unitNetwork {T : Finset (Sym2 V)}
    (hT : T ∈ G.spanningTrees) (ν : Measure V) [IsProbabilityMeasure ν] :
    markovChainLaw ν G.unitNetwork.walk {ω | TauCeti.firstEntranceTree ω = T} =
      (G.numSpanningTrees : ℝ≥0∞)⁻¹ := by
  classical
  have hG : G.Preconnected := (spanningTrees_nonempty_iff.1 ⟨_, hT⟩).preconnected
  have hS : G.unitNetwork.graph.spanningTrees = G.spanningTrees := by
    ext; simp [subset_iff]
  -- Every spanning tree has weight `1`, so the total weight is the number of spanning trees.
  have hw : ∀ T ∈ G.spanningTrees, ∏ e ∈ T, G.unitNetwork.edgeCond e = 1 := by
    refine fun T hT => prod_eq_one fun e he => ?_
    have hadj := mem_edgeFinset.1 ((mem_spanningTrees.1 hT).1 he)
    induction e using Sym2.ind with
    | _ x y => simpa using hadj
  have hZ : ∑ T ∈ G.unitNetwork.graph.spanningTrees, ∏ e ∈ T, G.unitNetwork.edgeCond e =
      G.numSpanningTrees := by
    simp [hS, sum_congr rfl hw, numSpanningTrees_def]
  have hpos : (0 : ℝ) < G.numSpanningTrees := by
    rw [numSpanningTrees_def]
    exact_mod_cast card_pos.2 ⟨T, hT⟩
  have hust : G.unitNetwork.ust {T} = ENNReal.ofReal (G.numSpanningTrees : ℝ)⁻¹ := by
    rw [G.unitNetwork.ust_singleton_of_mem (hS ▸ hT), hZ, hw T hT, one_div]
  rw [G.unitNetwork.markovChainLaw_firstEntranceTree_eq (by simpa using hG), hust,
    ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_natCast]

end SimpleGraph
