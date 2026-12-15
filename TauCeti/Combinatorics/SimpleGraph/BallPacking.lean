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

A graph of diameter at least `2 * r * m` contains `m + 1` centres at mutual distances
`2 * r * Nat.dist i j`. The open graph balls of radius `r` around these centres are pairwise
disjoint, with no edges between distinct balls. For positive integral `r`, these are the
closed balls of radius `r - 1` used in spectral estimates from separated induced subgraphs.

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

/-- Balls whose natural radii sum to at most the distance between their centres are disjoint. -/
theorem disjoint_ball_of_add_le_dist {a b : V} {r s : ℕ}
    (h : r + s ≤ G.dist a b) : Disjoint (G.ball a r) (G.ball b s) := by
  refine Set.disjoint_left.mpr fun x hx hy ↦ ?_
  have hxa : G.dist x a < r := by
    exact_mod_cast G.natCast_dist_le_edist.trans_lt (mem_ball.mp hx)
  have hxb : G.dist x b < s := by
    exact_mod_cast G.natCast_dist_le_edist.trans_lt (mem_ball.mp hy)
  have hreach := reachable_of_edist_ne_top (ne_top_of_lt (mem_ball.mp hx))
  have htri := hreach.symm.dist_triangle_left b
  rw [dist_comm (u := a) (v := x)] at htri
  omega

/-- No edge joins balls whose natural radii sum to at most the distance between their centres.
The open-ball convention leaves a gap of at least two between vertices of the two balls. -/
theorem not_adj_of_mem_ball_of_add_le_dist {a b x y : V} {r s : ℕ}
    (h : r + s ≤ G.dist a b) (hx : x ∈ G.ball a r) (hy : y ∈ G.ball b s) :
    ¬G.Adj x y := by
  intro hxy
  have hxa : G.dist x a < r := by
    exact_mod_cast G.natCast_dist_le_edist.trans_lt (mem_ball.mp hx)
  have hyb : G.dist y b < s := by
    exact_mod_cast G.natCast_dist_le_edist.trans_lt (mem_ball.mp hy)
  have hreach := reachable_of_edist_ne_top (ne_top_of_lt (mem_ball.mp hx))
  have htri := hreach.symm.dist_triangle_left b
  have htri' := hxy.reachable.dist_triangle_left b
  rw [dist_comm (u := a) (v := x)] at htri
  rw [dist_eq_one_iff_adj.mpr hxy] at htri'
  omega

/-- A diameter path contains `m + 1` equally spaced vertices whenever `r * m ≤ G.diam`.
The formula records all pairwise distances, including when `r = 0` or `m = 0`. -/
theorem exists_dist_eq_mul_of_mul_le_diam [Nonempty V] {r m : ℕ}
    (h : r * m ≤ G.diam) :
    ∃ c : Fin (m + 1) → V, ∀ i j, G.dist (c i) (c j) = r * Nat.dist i.val j.val := by
  obtain ⟨a, b, p, hp, hshort⟩ : ∃ (a b : V) (p : G.Walk a b),
      p.length = G.diam ∧ p.length = G.dist a b := by
    obtain ⟨a, b, hab⟩ := G.exists_dist_eq_diam
    by_cases hd : G.diam = 0
    · exact ⟨a, a, .nil, by simp [hd], by simp⟩
    · obtain ⟨p, hp⟩ := (Reachable.of_dist_ne_zero (hab ▸ hd)).exists_walk_length_eq_dist
      exact ⟨a, b, p, hp.trans hab, hp⟩
  refine ⟨fun i ↦ p.getVert (r * i.val), fun i j ↦ ?_⟩
  rw [p.dist_getVert_eq hshort, Nat.dist_mul_left]
  · exact (Nat.mul_le_mul_left r (by omega : i.val ≤ m)).trans (h.trans_eq hp.symm)
  · exact (Nat.mul_le_mul_left r (by omega : j.val ≤ m)).trans (h.trans_eq hp.symm)

/-- A graph of diameter at least `2 * r * m` contains `m + 1` pairwise disjoint open balls
of radius `r`, with no edge between distinct balls. For `r > 0` every ball contains its centre;
for `r = 0` all balls are empty. No finiteness or connectedness assumption is needed. -/
theorem exists_separated_balls_of_mul_le_diam [Nonempty V] {r m : ℕ}
    (h : 2 * r * m ≤ G.diam) :
    ∃ c : Fin (m + 1) → V,
      Pairwise (Disjoint on fun i ↦ G.ball (c i) r) ∧
      ∀ i j, i ≠ j → ∀ x ∈ G.ball (c i) r, ∀ y ∈ G.ball (c j) r, ¬G.Adj x y := by
  obtain ⟨c, hc⟩ := G.exists_dist_eq_mul_of_mul_le_diam h
  have hdist (i j : Fin (m + 1)) (hij : i ≠ j) : r + r ≤ G.dist (c i) (c j) := by
    rw [hc, ← two_mul r]
    exact Nat.le_mul_of_pos_right _ (Nat.dist_pos_of_ne (Fin.val_ne_of_ne hij))
  exact ⟨c, fun _ _ hij ↦ G.disjoint_ball_of_add_le_dist (hdist _ _ hij),
    fun _ _ hij _ hx _ hy ↦ G.not_adj_of_mem_ball_of_add_le_dist (hdist _ _ hij) hx hy⟩

end SimpleGraph
