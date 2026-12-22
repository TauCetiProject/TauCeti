/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.Basic
import TauCeti.MeasureTheory.MeasurableSpace.SimpleGraph

/-!
# Monotonicity of bond percolation in the parameter

An increasing event of bond percolation is an upper set of configurations: if it contains a
configuration, it contains every configuration with more open edges. Through the monotone
coupling of Bernoulli random sets, `ProbabilityTheory.stochasticLE_setBernoulli`, bond percolation
is nondecreasing in the parameter `p` for the stochastic order `TauCeti.StochasticLE`: the
probability of a measurable increasing event is nondecreasing in `p`.

The event that the open cluster of the origin is infinite is increasing, so the percolation
probability `θ` is nondecreasing. With the definition of the critical probability `p_c(d)` as the
supremum of the parameters with `θ(p) = 0`, this splits the parameters into the two phases:
`θ(p) = 0` below `p_c(d)` and `θ(p) > 0` above it. Nothing is claimed at `p = p_c(d)`.

## Main results

* `TauCeti.stochasticLE_bondPercolation` — a measurable increasing event has probability
  nondecreasing in `p`;
* `TauCeti.percolationProb_mono` — `θ` is nondecreasing;
* `TauCeti.percolationProb_eq_zero_of_lt_criticalProb` — `θ(p) = 0` when `p < p_c(d)`;
* `TauCeti.percolationProb_pos_of_criticalProb_lt` — `θ(p) > 0` when `p_c(d) < p`.

## References

* G. Grimmett, *Probability on Graphs*, 2nd ed., Cambridge University Press, 2018, Section 3.4,
  Theorem 3.27, and p. 40, the display after (3.1).
* H. Duminil-Copin, *Introduction to Bernoulli percolation*, lecture notes, IHÉS, 2018,
  Corollary 2.2 and the remark after it.
-/

public section

open MeasureTheory Measure ProbabilityTheory unitInterval SimpleGraph

namespace TauCeti

variable {d : ℕ}

/-- Bond percolation is stochastically nondecreasing in the parameter: if `p ≤ q`, every
measurable increasing event, an upper set of configurations, has probability at `p` at most its
probability at `q`. -/
theorem stochasticLE_bondPercolation (d : ℕ) {p q : I} (hpq : p ≤ q) :
    StochasticLE (bondPercolation d p) (bondPercolation d q) := by
  rw [bondPercolation_def, bondPercolation_def]
  exact (stochasticLE_setBernoulli hpq).map measurable_fromEdgeSet fun _ _ => fromEdgeSet_mono

/-- The percolation probability `θ` is nondecreasing in the parameter `p`. -/
theorem percolationProb_mono (d : ℕ) : Monotone (percolationProb d) := fun p q hpq => by
  have hS : IsUpperSet {G : SimpleGraph (Fin d → ℤ) | (G.connectedComponentMk 0).supp.Infinite} :=
    fun _ H hGH hG => hG.mono <| ConnectedComponent.connectedComponentMk_supp_subset_supp hGH
      (H.connectedComponentMk 0) ConnectedComponent.connectedComponentMk_mem
  rw [percolationProb_def, percolationProb_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    ((stochasticLE_bondPercolation d hpq).measure_le (measurableSet_setOf_supp_infinite 0) hS)

/-- Below the critical probability there is almost surely no infinite open cluster at the origin:
if `p < p_c(d)` then `θ(p) = 0`. -/
theorem percolationProb_eq_zero_of_lt_criticalProb {p : I} (hp : (p : ℝ) < criticalProb d) :
    percolationProb d p = 0 := by
  rw [criticalProb_def] at hp
  obtain ⟨_, ⟨q, hq, rfl⟩, hpq⟩ :=
    exists_lt_of_lt_csSup (.image _ ⟨0, percolationProb_zero_right d⟩) hp
  exact le_antisymm (hq ▸ percolationProb_mono d hpq.le) (percolationProb_nonneg d p)

/-- Above the critical probability the open cluster of the origin is infinite with positive
probability: if `p_c(d) < p` then `0 < θ(p)`. -/
theorem percolationProb_pos_of_criticalProb_lt {p : I} (hp : criticalProb d < p) :
    0 < percolationProb d p :=
  (percolationProb_nonneg d p).lt_of_ne' fun h => (le_criticalProb h).not_gt hp

end TauCeti
