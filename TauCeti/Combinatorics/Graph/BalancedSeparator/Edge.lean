/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.BalancedSeparator.Basic
public import TauCeti.Combinatorics.Graph.ComponentWeight

/-!
# Balanced edge separators in multigraphs of bounded degree

Give the vertices of a finite multigraph `G` nonnegative weights with total `W`. A set `F` of edges
is a balanced edge separator when every component of `G - F` has weight at most `W / 2`. Such a set
exists only if no vertex has weight more than `W / 2`, since deleting edges keeps every vertex.

In a multigraph with an excluded minor, the theorem of Alon, Seymour and Thomas gives a small
balanced vertex separator. If every vertex has bounded degree, then the edges at its vertices form a
small balanced edge separator. Loops do not count towards the degree, and parallel edges are counted
separately. A bound on the degrees is needed: in a star with `n` vertices of equal weight, the
centre is a balanced vertex separator if `2 ≤ n`, but every balanced edge separator has at least
`n / 2` edges.

## Main results

* `Graph.exists_balanced_edge_separator_of_nonloopIncidenceCount_le`: a multigraph on `n` vertices
  with degrees at most `Δ` that does not have a given graph on `h` vertices as a minor has, if no
  vertex has more than half of the total weight, a balanced edge separator of at most
  `Δ * h ^ (3 / 2) * n ^ (1 / 2)` edges.

## References

* N. Alon, P. Seymour and R. Thomas, *A separator theorem for nonplanar graphs*,
  J. Amer. Math. Soc. 3 (1990), 801-808, <https://doi.org/10.1090/S0894-0347-1990-1065053-0>.
* G. Joret, W. Lochet and M. T. Seweryn, *Edge separators for graphs excluding a minor*,
  Electron. J. Combin. 30 (2023), no. 4, Paper 4.12, <https://doi.org/10.37236/11744>, Section 1.
-/

public section

open Set

namespace Graph

variable {V E U : Type*} [Finite U] {G : Graph V E} {H : SimpleGraph U} {w : V → ℝ}

/-- **Edge separators of multigraphs of bounded degree with an excluded minor.** Let `G` be a
multigraph on `n` vertices, each of which has at most `Δ` edges that are not loops, and suppose that
the simple graph underlying `G` does not have the graph `H` on `h` vertices, for instance the
complete graph, as a minor. For every nonnegative weight on the vertices under which no vertex has
more than half of the total weight, at most `Δ * h ^ (3 / 2) * n ^ (1 / 2)` edges can be deleted so
that every component of the remaining graph contains at most half of the total weight. Edges are
counted by `Set.ncard`, so the bound on their number is meaningful when `G` has finitely many
edges. -/
theorem exists_balanced_edge_separator_of_nonloopIncidenceCount_le (hV : V(G).Finite) {Δ : ℕ}
    (hΔ : ∀ v ∈ V(G), G.nonloopIncidenceCount v ≤ Δ) (hG : ¬G.toSimpleGraph.IsMinor H)
    (hw : ∀ v ∈ V(G), 0 ≤ w v) (hw' : ∀ v ∈ V(G), w v ≤ G.totalWeight w / 2) :
    ∃ F ⊆ E(G), (F.ncard : ℝ) ≤ Δ * (Nat.card U : ℝ) ^ (3 / 2 : ℝ) * √V(G).ncard ∧
      G.ComponentsWeighAtMost w F (G.totalWeight w / 2) := by
  obtain ⟨X, hXV, hcard, hX⟩ := exists_balanced_vertex_separator hG hw
  have hXfin := hV.subset hXV
  obtain ⟨F, hFE, hF, hFw⟩ := hX.exists_componentsWeighAtMost fun x hx ↦ hw' x hx.1
  have hsum : ∑ᶠ x ∈ X, G.nonloopIncidenceCount x ≤ X.ncard * Δ := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hXfin, ncard_eq_toFinset_card X hXfin, ← smul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun x hx ↦ hΔ x (hXV (hXfin.mem_toFinset.mp hx))
  refine ⟨F, hFE, ?_, hFw⟩
  calc (F.ncard : ℝ) ≤ Δ * X.ncard := by exact_mod_cast (hF.trans hsum).trans_eq (mul_comm _ _)
    _ ≤ Δ * ((Nat.card U : ℝ) ^ (3 / 2 : ℝ) * √V(G).ncard) := by gcongr
    _ = _ := (mul_assoc ..).symm

end Graph
