/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import TauCeti.Data.Finset.PairwiseDisjoint

/-!
# The Vitali selection for finite families of balls

Every finite family of open balls `B(c i, r i)`, `i ∈ I`, has a pairwise disjoint subfamily indexed
by `J ⊆ I` such that every ball lies in the threefold enlargement `B(c j, 3 r j)` of a ball of the
subfamily (`TauCeti.exists_disjoint_subfamily_covering_enlargement_ball_finset`).

Mathlib's `Vitali.exists_disjoint_subfamily_covering_enlargement_ball` treats arbitrary families
of balls with bounded radii, where a largest radius need not exist; it only gives the
enlargement factor `τ` for every `τ > 3`. For a finite family the factor `3` itself is attained.
This exact constant gives the factor `3ⁿ` in the weak-type estimates for the uncentred maximal
function on an `n`-dimensional space.

## References

* E. Stein, *Harmonic Analysis*, Chapter I, §3.1.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Lemma 2.3.1.
-/

public section

namespace TauCeti

open Metric Set

variable {α ι : Type*} [PseudoMetricSpace α]

/-- **Vitali selection for a finite family of balls.** Every finite family of open balls
`B(c i, r i)`, `i ∈ I`, has a pairwise disjoint subfamily indexed by `J ⊆ I` such that every ball
of the family lies in the threefold enlargement `B(c j, 3 r j)` of a ball of the subfamily.
No hypothesis on the radii is needed: a ball of nonpositive radius is empty. -/
theorem exists_disjoint_subfamily_covering_enlargement_ball_finset (I : Finset ι) (c : ι → α)
    (r : ι → ℝ) :
    ∃ J ⊆ I, (J : Set ι).PairwiseDisjoint (fun i => ball (c i) (r i)) ∧
      ∀ i ∈ I, ∃ j ∈ J, ball (c i) (r i) ⊆ ball (c j) (3 * r j) := by
  obtain ⟨J, hJI, hJd, hJc⟩ :=
    I.exists_subset_pairwiseDisjoint (fun i => ball (c i) (r i)) r
  refine ⟨J, hJI, hJd, fun i hi => ?_⟩
  obtain ⟨j, hj, hr, hcase⟩ := hJc i hi
  refine ⟨j, hj, fun y hy => ?_⟩
  obtain ⟨z, hzi, hzj⟩ : (ball (c i) (r i) ∩ ball (c j) (r j)).Nonempty :=
    hcase.elim (fun h => h ▸ ⟨y, hy, hy⟩) id
  rw [mem_ball] at hy hzi hzj ⊢
  linarith [dist_triangle y (c i) (c j), dist_triangle (c i) z (c j), dist_comm (c i) z]

end TauCeti
