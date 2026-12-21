/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.Basic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.MeasureTheory.MeasurableSpace.SimpleGraph
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic

/-!
# Comparison of dimensions in bond percolation

Extending points by zero along an injection of the coordinates embeds `ℤ^d` into `ℤ^{d'}` as an
induced subgraph of the lattice (`TauCeti.latticeGraph_comap_extend`). Pulling Bernoulli bond
percolation on `ℤ^{d'}` back along this embedding gives Bernoulli bond percolation on `ℤ^d`, since
the lattice edges of the copy of `ℤ^d` are sampled independently with the same parameter. An open
walk in the copy is an open walk in `ℤ^{d'}`, so an infinite open cluster of the origin in the copy
gives one in `ℤ^{d'}`. Hence the percolation probability is nondecreasing in the dimension, and
the critical probability is nonincreasing in it.

## Main results

* `TauCeti.bondPercolation_map_comap_extend` — the restriction of bond percolation on `ℤ^{d'}` to
  a copy of `ℤ^d` is bond percolation on `ℤ^d`;
* `TauCeti.percolationProb_le_of_le` — `θ_d(p) ≤ θ_{d'}(p)` when `d ≤ d'`;
* `TauCeti.criticalProb_antitone` — `p_c(d') ≤ p_c(d)` when `d ≤ d'`.

## References

* G. Grimmett, *Probability on Graphs*, 2nd ed., Cambridge University Press, 2018, Section 3.2,
  inequality (3.6), p. 41.
-/

public section

open MeasureTheory Measure ProbabilityTheory SimpleGraph unitInterval

namespace TauCeti

variable {d d' : ℕ}

/-- Pulling Bernoulli bond percolation on `ℤ^{d'}` back to the copy of `ℤ^d` obtained by
extending points by zero along an injection `s` of the coordinates gives Bernoulli bond
percolation on `ℤ^d`. -/
theorem bondPercolation_map_comap_extend {s : Fin d → Fin d'} (hs : Function.Injective s)
    (p : I) :
    (bondPercolation d' p).map (SimpleGraph.comap fun x : Fin d → ℤ => Function.extend s x 0) =
      bondPercolation d p := by
  rw [bondPercolation_def, bondPercolation_def, ← latticeGraph_comap_extend hs]
  exact map_comap_map_fromEdgeSet_setBernoulli (latticeGraph d')
    ⟨_, Function.extend_injective hs 0⟩ p

/-- **Comparison of dimensions.** The percolation probability is nondecreasing in the dimension:
if `d ≤ d'` then `θ_d(p) ≤ θ_{d'}(p)`. -/
theorem percolationProb_le_of_le (h : d ≤ d') (p : I) :
    percolationProb d p ≤ percolationProb d' p := by
  let f : (Fin d → ℤ) → Fin d' → ℤ := fun x => Function.extend (Fin.castLE h) x 0
  have hf : Function.Injective f := Function.extend_injective (Fin.castLE_injective h) 0
  have hf0 : f 0 = 0 := Function.extend_const (Fin.castLE h) (0 : ℤ)
  rw [percolationProb_def, ← bondPercolation_map_comap_extend (Fin.castLE_injective h),
    map_measureReal_apply (measurable_comap f) (measurableSet_setOf_supp_infinite 0),
    percolationProb_def]
  refine measureReal_mono fun G hG => ?_
  rw [Set.mem_preimage, Set.mem_ofPred_eq] at hG
  have := ConnectedComponent.infinite_supp_map (φ := Hom.comap f G) hf hG
  rwa [ConnectedComponent.map_mk, Hom.comap_apply, hf0] at this

/-- **Comparison of critical probabilities.** The critical probability is nonincreasing in the
dimension: if `d ≤ d'` then `p_c(d') ≤ p_c(d)`. -/
theorem criticalProb_antitone : Antitone criticalProb := fun _ _ h =>
  criticalProb_le fun p hp => le_criticalProb <|
    le_antisymm (hp ▸ percolationProb_le_of_le h p) (percolationProb_nonneg _ p)

end TauCeti
