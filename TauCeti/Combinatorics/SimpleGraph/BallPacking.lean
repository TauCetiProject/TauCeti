/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Diam
public import TauCeti.Combinatorics.SimpleGraph.Metric

/-!
# Separated balls along a diameter path

A nonempty graph of diameter at least `2 * r * m` contains `m + 1` centres at mutual distances
`2 * r * Nat.dist i j`, spaced evenly along a diameter path
(`SimpleGraph.exists_dist_eq_mul_of_mul_le_diam`). The open graph balls of radius `r` around
these centres are pairwise disjoint, with no edges between distinct balls. For positive
integral `r`, these are the closed balls of radius `r - 1` used in spectral estimates from
separated induced subgraphs.

The quotient choice `r = G.diam / (2 * m)` gives the packing used to bound the adjacency
eigenvalue at index `m` by the largest eigenvalues of balls.

## References

* G. T. Quenell, *Eigenvalue comparisons in graph theory*, Pacific J. Math. 176 (1996),
  no. 2, 443–461, proof of Theorem 6.2, pp. 458–459.
-/

public section

namespace SimpleGraph

open Function

variable {V : Type*} (G : SimpleGraph V)

/-- A nonempty graph of diameter at least `2 * r * m` contains `m + 1` pairwise disjoint open balls
of radius `r`, with no edge between distinct balls. For `r > 0` every ball contains its centre;
for `r = 0` all balls are empty. No finiteness or connectedness assumption is needed. -/
theorem exists_separated_balls_of_mul_le_diam [Nonempty V] {r m : ℕ}
    (h : 2 * r * m ≤ G.diam) :
    ∃ c : Fin (m + 1) → V,
      Pairwise (Disjoint on fun i ↦ G.ball (c i) r) ∧
      ∀ i j, i ≠ j → ∀ x ∈ G.ball (c i) r, ∀ y ∈ G.ball (c j) r, ¬G.Adj x y := by
  obtain ⟨c, hc⟩ := exists_dist_eq_mul_of_mul_le_diam h
  have hdist (i j : Fin (m + 1)) (hij : i ≠ j) : (r + r : ℕ∞) ≤ G.edist (c i) (c j) := by
    have hle : r + r ≤ G.dist (c i) (c j) := by
      rw [hc, ← two_mul r]
      exact Nat.le_mul_of_pos_right _ (Nat.dist_pos_of_ne (Fin.val_ne_of_ne hij))
    exact le_trans (by exact_mod_cast hle) G.natCast_dist_le_edist
  exact ⟨c, fun _ _ hij ↦ disjoint_ball_of_add_le_edist_add_one (le_add_right (hdist _ _ hij)),
    fun _ _ hij _ hx _ hy ↦ not_adj_of_add_le_edist_of_mem_ball (hdist _ _ hij) hx hy⟩

end SimpleGraph
