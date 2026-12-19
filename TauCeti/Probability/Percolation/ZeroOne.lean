/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.Basic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.MeasureTheory.MeasurableSpace.SimpleGraph
import TauCeti.Probability.Percolation.TranslationInvariant

/-!
# The zero–one law for an infinite open cluster

In Bernoulli bond percolation on `ℤ^d`, the event that some open cluster is infinite has
probability `0` or `1`. Opening or closing finitely many edges does not create or destroy an
infinite cluster: an infinite cluster that loses finitely many edges splits into finitely many
pieces, one of which is infinite (`SimpleGraph.exists_supp_infinite_of_finite_edgeSet_sdiff`). The
event is therefore a tail event of the independent edge variables, and Kolmogorov's zero–one law
for Bernoulli random sets (`ProbabilityTheory.setBernoulli_eq_zero_or_one`) applies.

Which of the two values occurs is decided by the percolation probability `θ(p)`: the event
contains the event that the open cluster of the origin is infinite, and it is the countable union
over the points `x` of the events that the open cluster of `x` is infinite, each of which has
probability `θ(p)` by translation invariance. So an infinite open cluster exists almost surely
when `θ(p) > 0`, and almost never when `θ(p) = 0`.

## Main results

* `TauCeti.bondPercolation_setOf_exists_supp_infinite_eq_zero_or_one` — the probability that some
  open cluster is infinite is `0` or `1`;
* `TauCeti.bondPercolation_setOf_exists_supp_infinite_eq_zero_iff` — it is `0` exactly when
  `θ(p) = 0`;
* `TauCeti.bondPercolation_setOf_exists_supp_infinite_eq_one_iff` — it is `1` exactly when
  `θ(p) > 0`.

## References

* G. Grimmett, *Probability on Graphs*, 2nd ed., Cambridge University Press, 2018, p. 90 and
  Exercise 5.8.
* H. Duminil-Copin, *Introduction to Bernoulli percolation*, lecture notes, IHÉS, 2018, Lemma 2.8
  and Corollary 2.9.
-/

public section

open MeasureTheory Measure ProbabilityTheory SimpleGraph unitInterval

namespace TauCeti

/-- **The zero–one law for an infinite open cluster.** In Bernoulli bond percolation on `ℤ^d`, the
probability that some open cluster is infinite is `0` or `1`. -/
theorem bondPercolation_setOf_exists_supp_infinite_eq_zero_or_one (d : ℕ) (p : I) :
    bondPercolation d p {G | ∃ u, (G.connectedComponentMk u).supp.Infinite} = 0 ∨
      bondPercolation d p {G | ∃ u, (G.connectedComponentMk u).supp.Infinite} = 1 := by
  rw [bondPercolation_apply p measurableSet_setOf_exists_supp_infinite]
  refine setBernoulli_eq_zero_or_one
    (measurable_fromEdgeSet measurableSet_setOf_exists_supp_infinite) (fun s t hst hs => ?_) p
  -- The edges of `fromEdgeSet s` that are not edges of `fromEdgeSet t` lie in `s ∆ t`.
  refine exists_supp_infinite_of_finite_edgeSet_sdiff (hst.subset fun e he => ?_) hs
  simp only [edgeSet_fromEdgeSet, Set.mem_sdiff, not_and, not_not] at he
  exact Set.mem_symmDiff.2 (Or.inl ⟨he.1.1, fun het => he.1.2 (he.2 het)⟩)

/-- The probability that some open cluster is infinite vanishes exactly when the percolation
probability does: an infinite open cluster almost never exists iff `θ(p) = 0`. -/
theorem bondPercolation_setOf_exists_supp_infinite_eq_zero_iff (d : ℕ) (p : I) :
    bondPercolation d p {G | ∃ u, (G.connectedComponentMk u).supp.Infinite} = 0 ↔
      percolationProb d p = 0 := by
  rw [percolationProb_def, measureReal_eq_zero_iff, Set.ofPred_exists, measure_iUnion_null_iff]
  refine ⟨fun h => h 0, fun h x => ?_⟩
  -- By translation invariance, the open cluster of `x` is infinite with probability `θ(p)`.
  rw [← measureReal_eq_zero_iff, bondPercolation_real_setOf_supp_infinite_eq_percolationProb,
    percolationProb_def, measureReal_eq_zero_iff, h]

/-- An infinite open cluster exists almost surely exactly when the percolation probability is
positive: the probability that some open cluster is infinite is `1` iff `θ(p) > 0`. -/
theorem bondPercolation_setOf_exists_supp_infinite_eq_one_iff (d : ℕ) (p : I) :
    bondPercolation d p {G | ∃ u, (G.connectedComponentMk u).supp.Infinite} = 1 ↔
      0 < percolationProb d p := by
  rw [(percolationProb_nonneg d p).lt_iff_ne', ne_eq,
    ← bondPercolation_setOf_exists_supp_infinite_eq_zero_iff]
  rcases bondPercolation_setOf_exists_supp_infinite_eq_zero_or_one d p with h | h <;> simp [h]

end TauCeti
