/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.Basic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.DeleteEdges
import TauCeti.MeasureTheory.MeasurableSpace.SimpleGraph
import TauCeti.Probability.Percolation.TranslationInvariant

/-!
# The zero–one law for an infinite open cluster

In Bernoulli bond percolation on `ℤ^d`, the probability that some open cluster is infinite is `0`
or `1`. Deleting finitely many edges from a graph neither creates nor destroys an infinite
connected component (`SimpleGraph.exists_supp_infinite_deleteEdges_iff`), so the event does not
depend on the states of finitely many edges, and Kolmogorov's zero–one law for Bernoulli random
sets (`ProbabilityTheory.setBernoulli_eq_zero_or_one_of_diff_mem_iff`) applies.

Which of the two values occurs is decided by the percolation probability `θ(p)`: an infinite open
cluster exists almost surely when `θ(p) > 0`, and almost surely not when `θ(p) = 0`. The event
contains the event that the cluster of the origin is infinite, and it is the countable union over
`x ∈ ℤ^d` of the events that the cluster of `x` is infinite, each of probability `θ(p)` by
translation invariance.

## Main results

* `TauCeti.bondPercolation_setOf_exists_supp_infinite_eq_zero_or_one` — the zero–one law: some
  open cluster is infinite with probability `0` or `1`;
* `TauCeti.bondPercolation_setOf_exists_supp_infinite_eq_zero_iff` — this probability is `0`
  exactly when `θ(p) = 0`;
* `TauCeti.bondPercolation_setOf_exists_supp_infinite_eq_one_iff` — this probability is `1`
  exactly when `θ(p) > 0`.

## References

* G. Grimmett, *Probability on Graphs*, 2nd ed., Cambridge University Press, 2018, p. 90, and
  Exercise 5.8.
* H. Duminil-Copin, *Introduction to Bernoulli percolation*, lecture notes, IHÉS, 2018,
  Lemma 2.8 and Corollary 2.9.
-/

public section

open MeasureTheory Measure ProbabilityTheory unitInterval SimpleGraph

namespace TauCeti

variable {d : ℕ}

/-- **The zero–one law for an infinite cluster.** In Bernoulli bond percolation on `ℤ^d`, the
probability that some open cluster is infinite is `0` or `1`. -/
theorem bondPercolation_setOf_exists_supp_infinite_eq_zero_or_one (p : I) :
    bondPercolation d p {G | ∃ x, (G.connectedComponentMk x).supp.Infinite} = 0 ∨
      bondPercolation d p {G | ∃ x, (G.connectedComponentMk x).supp.Infinite} = 1 := by
  rw [bondPercolation_apply p measurableSet_setOf_exists_supp_infinite]
  refine setBernoulli_eq_zero_or_one_of_diff_mem_iff
    (measurable_fromEdgeSet measurableSet_setOf_exists_supp_infinite) (fun s t => ?_) p
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, ← deleteEdges_fromEdgeSet]
  exact exists_supp_infinite_deleteEdges_iff t.finite_toSet

/-- In Bernoulli bond percolation on `ℤ^d`, some open cluster is infinite with probability `0`
exactly when the open cluster of the origin is infinite with probability `0`: `θ(p) = 0`. -/
theorem bondPercolation_setOf_exists_supp_infinite_eq_zero_iff (p : I) :
    bondPercolation d p {G | ∃ x, (G.connectedComponentMk x).supp.Infinite} = 0 ↔
      percolationProb d p = 0 := by
  have hx (x : Fin d → ℤ) : bondPercolation d p {G | (G.connectedComponentMk x).supp.Infinite} =
      0 ↔ percolationProb d p = 0 := by
    rw [← bondPercolation_real_setOf_supp_infinite_eq_percolationProb p x, measureReal_eq_zero_iff]
  refine ⟨fun h => (hx 0).1 <| measure_mono_null
    (Set.ofPred_subset_ofPred.2 fun _ hG => ⟨0, hG⟩) h, fun h => ?_⟩
  simpa only [Set.ofPred_exists] using measure_iUnion_null fun x => (hx x).2 h

/-- In Bernoulli bond percolation on `ℤ^d`, some open cluster is infinite with probability `1`
exactly when the open cluster of the origin is infinite with positive probability: `θ(p) > 0`. -/
theorem bondPercolation_setOf_exists_supp_infinite_eq_one_iff (p : I) :
    bondPercolation d p {G | ∃ x, (G.connectedComponentMk x).supp.Infinite} = 1 ↔
      0 < percolationProb d p := by
  rw [(percolationProb_nonneg d p).lt_iff_ne', Ne,
    ← bondPercolation_setOf_exists_supp_infinite_eq_zero_iff]
  rcases bondPercolation_setOf_exists_supp_infinite_eq_zero_or_one (d := d) p with h | h <;>
    simp [h]

end TauCeti
