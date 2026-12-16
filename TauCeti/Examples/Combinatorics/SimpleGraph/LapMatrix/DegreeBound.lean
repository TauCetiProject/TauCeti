/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Hasse
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.DegreeBound
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.LargestEigenvalue

/-!
# Sharpness of Grone's bound on Laplacian eigenvalue sums

Two cases of equality in `SimpleGraph.card_add_sum_degree_le`.

* On the path `0 - 1 - 2`, with Laplacian eigenvalues `3, 1, 0`, the set `{1}` has degree sum `2`
  and one component with an edge leaving it, and `1 + 2 = 3` is the largest eigenvalue.
* On every graph, the whole vertex set has degree sum equal to the sum of all the eigenvalues, so
  a component without an edge leaving the set cannot be counted.
-/

open Finset SimpleGraph

-- Grone's bound is attained at the middle vertex of the path on three vertices.
example : 1 + ∑ z ∈ ({1} : Finset (Fin 3)), ((pathGraph 3).degree z : ℝ) =
    TauCeti.prefixSum #({1} : Finset (Fin 3)) (pathGraph 3).lapEigenvalues := by
  refine le_antisymm (one_add_sum_degree_le_of_adj (v := 1) (w := 0) (by simp) (by simp)
    (by decide)) ?_
  -- By the Anderson–Morley bound, the largest eigenvalue is at most `d(x) + d(y) = 3`.
  obtain ⟨x, y, hxy, h⟩ := (pathGraph 3).exists_adj_largestLapEigenvalue_le
    (ne_bot_iff_exists_adj.mpr ⟨0, 1, by decide⟩)
  have hdeg : ∀ x y, (pathGraph 3).Adj x y →
      (pathGraph 3).degree x + (pathGraph 3).degree y = 1 + (pathGraph 3).degree 1 := by decide
  rw [card_singleton, sum_singleton]
  refine (le_of_eq ?_).trans (h.trans (mod_cast (hdeg x y hxy).le))
  rw [largestLapEigenvalue_def]
  exact TauCeti.prefixSum_one (n := 2) (pathGraph 3).lapEigenvalues

-- On the whole vertex set, the degree sum is the sum of all the Laplacian eigenvalues.
example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ z, (G.degree z : ℝ) = TauCeti.prefixSum #(univ : Finset V) G.lapEigenvalues := by
  rw [card_univ, TauCeti.prefixSum_of_le le_rfl, G.sum_lapEigenvalues]
  exact mod_cast G.sum_degrees_eq_twice_card_edges
