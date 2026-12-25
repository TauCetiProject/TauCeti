/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.ProductMeasure

/-!
# Independent edge clocks for binomial random graphs

Under `TauCeti.RandomGraph.clocks`, each unordered pair has an independent uniform arrival
time in `[0, 1]`. The graph `TauCeti.RandomGraph.atTime U t` joins distinct vertices whose
clock reads at most `t` (`TauCeti.RandomGraph.atTime_adj`). Tied edges enter together.
`TauCeti.RandomGraph.edgeSet_atTime` gives the set of all such unordered pairs.
For every choice of clocks, the graph grows monotonically (`TauCeti.RandomGraph.atTime_monotone`).
At each fixed time it is measurable in the clocks (`TauCeti.RandomGraph.measurable_atTime`).

For a countable vertex type `V` and each fixed `t`, `TauCeti.RandomGraph.law_atTime` gives
the law `SimpleGraph.binomialRandom V t`. The strict and closed thresholds give the same
graph almost surely for each fixed time. At an edge's own arrival time, only the closed
threshold includes that edge.

Reading the clocks along an injective map of pairs gives independent uniform clocks again
(`TauCeti.RandomGraph.measurePreserving_comp_clocks`); in particular, permuting the pairs
preserves their law. On a countable vertex type, almost surely all clocks lie strictly between
zero and one and are distinct (`TauCeti.RandomGraph.ae_forall_mem_Ioo_clocks`,
`TauCeti.RandomGraph.ae_injective_clocks`).

## References

* N. Curien, *A random walk among random graphs*, arXiv:2412.19752v1, p. 78,
  coupling after Definition 4.7.
-/

public section

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval

namespace TauCeti.RandomGraph

variable {V : Type*}

/-- The joint law of independent uniform clocks on unordered pairs, including the diagonal. -/
noncomputable def clocks (V : Type*) : Measure (Sym2 V → I) :=
  Measure.infinitePi fun _ => (volume : Measure I)

/-- The clock law as a product of unit interval measures. -/
theorem clocks_def (V : Type*) :
    clocks V = Measure.infinitePi fun _ => (volume : Measure I) := (rfl)

instance isProbabilityMeasure_clocks (V : Type*) : IsProbabilityMeasure (clocks V) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : Sym2 V => (volume : Measure I)))

/-- Reading the clocks of `W` along an injective map from the pairs of `V` gives the clocks of
`V`. In particular the law of the clocks is invariant under all permutations of the pairs. -/
theorem measurePreserving_comp_clocks {W : Type*} {f : Sym2 V → Sym2 W}
    (hf : Function.Injective f) :
    MeasurePreserving (fun (U : Sym2 W → I) e => U (f e)) (clocks W) (clocks V) := by
  rw [clocks_def, clocks_def]
  exact measurePreserving_infinitePi_comp_of_injective _ hf

/-- On a countable vertex type, almost surely no clock rings at time zero or at time one. -/
theorem ae_forall_mem_Ioo_clocks [Countable V] : ∀ᵐ U ∂clocks V, ∀ e, U e ∈ Set.Ioo 0 1 := by
  rw [clocks_def]
  refine ae_all_iff.2 fun e =>
    (measurePreserving_eval_infinitePi (fun _ => volume) e).quasiMeasurePreserving.ae ?_
  filter_upwards [Measure.ae_ne (volume : Measure I) 0, Measure.ae_ne (volume : Measure I) 1]
    with t h0 h1
  exact ⟨unitInterval.pos_iff_ne_zero.2 h0, unitInterval.lt_one_iff_ne_one.2 h1⟩

/-- On a countable vertex type, almost surely no two clocks ring at the same time. -/
theorem ae_injective_clocks [Countable V] : ∀ᵐ U ∂clocks V, Function.Injective U := by
  rw [clocks_def]
  exact Probability.ae_injective_infinitePi fun _ => volume

/-- The graph of pairs whose clocks have rung by time `t`. Diagonal clocks are ignored. -/
def atTime (U : Sym2 V → I) (t : I) : SimpleGraph V :=
  fromEdgeSet {e | U e ≤ t}

/-- The graph at time `t` is spanned by the closed sublevel set of the clocks. -/
theorem atTime_def (U : Sym2 V → I) (t : I) :
    atTime U t = fromEdgeSet {e | U e ≤ t} := (rfl)

/-- Two vertices are adjacent at time `t` exactly when their clock has rung and they differ. -/
@[simp]
theorem atTime_adj (U : Sym2 V → I) (t : I) (x y : V) :
    (atTime U t).Adj x y ↔ U s(x, y) ≤ t ∧ x ≠ y := by
  rw [atTime_def, fromEdgeSet_adj, Set.mem_ofPred_eq]

/-- The edges at time `t` are the pairs whose clocks have rung by `t`, excluding the diagonal. -/
@[simp]
theorem edgeSet_atTime (U : Sym2 V → I) (t : I) :
    (atTime U t).edgeSet = {e | U e ≤ t} \ Sym2.diagSet := by
  rw [atTime_def, edgeSet_fromEdgeSet]

/-- For any fixed clocks, the graph is monotone in time. -/
theorem atTime_monotone (U : Sym2 V → I) : Monotone (atTime U) := by
  intro s t hst
  rw [atTime_def, atTime_def]
  exact fromEdgeSet_mono (Set.ofPred_subset_ofPred.mpr fun _ he => he.trans hst)

/-- Every edge present at time `s` is still present at time `t ≥ s`. -/
@[gcongr]
theorem atTime_le_atTime {U : Sym2 V → I} {s t : I} (hst : s ≤ t) :
    atTime U s ≤ atTime U t :=
  atTime_monotone U hst

/-- At each fixed time, the graph is a measurable function of the clocks. -/
@[fun_prop]
theorem measurable_atTime (t : I) : Measurable fun U : Sym2 V → I => atTime U t := by
  simp only [atTime_def]
  fun_prop

/-- At each fixed time `t`, independent uniform edge clocks give the binomial graph
law with parameter `t` on any countable vertex type. -/
@[simp]
theorem law_atTime [Countable V] (t : I) :
    (clocks V).map (fun U => atTime U t) = binomialRandom V t := by
  apply measurableEmbedding_edgeSet.map_injective
  rw [clocks_def, Measure.map_map measurable_edgeSet (measurable_atTime t),
    binomialRandom_map_edgeSet, ← map_infinitePi_volume_eq_setBernoulli]
  apply Measure.map_congr
  -- Countably many clocks almost surely avoid this fixed time simultaneously.
  filter_upwards [ae_all_iff.2 fun e : Sym2 V =>
    (measurePreserving_eval_infinitePi (fun _ => volume) e).quasiMeasurePreserving.ae
      (Measure.ae_ne (volume : Measure I) t)] with U hU
  ext e
  simp [(hU e).le_iff_lt, and_comm]

end TauCeti.RandomGraph
