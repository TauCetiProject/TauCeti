/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TauCeti.Combinatorics.SimpleGraph.EndpointWalk

/-!
# Walk endpoints on the path graph

On the path graph `A_N` with vertices `0, …, N - 1`, a walk with `k` steps from `x` can end at `u`
exactly when `|x - u| ≤ k` and `x + u + k` is even, provided the graph has an edge to bounce on
(`N ≥ 2`). Consequently, after `K ≥ N - 1` steps with `K` even, walks from any vertex reached in
`n` steps reach every vertex reached in `n + K` steps: the walk-endpoint tower of `A_N` mixes.
This is the hypothesis of `SimpleGraph.eq_div_mul_pow_of_harmonic` for the path graphs.

## Main results

* `SimpleGraph.mem_walkEndpoints_pathGraph_iff`: the endpoints of walks with `k` steps.
* `SimpleGraph.walkEndpoints_add_subset_walkEndpoints_pathGraph`: mixing after `K` steps.
-/

public section

open Finset

namespace SimpleGraph

variable {N : ℕ}

/-- **Walk endpoints on the path graph.** On `A_N` with `N ≥ 2`, a walk with `k` steps from `x`
can end at `u` exactly when `|x - u| ≤ k` and `x + u + k` is even. -/
theorem mem_walkEndpoints_pathGraph_iff (hN : 2 ≤ N) {x u : Fin N} {k : ℕ} :
    u ∈ (pathGraph N).walkEndpoints x k ↔
      (u : ℕ) ≤ x + k ∧ (x : ℕ) ≤ u + k ∧ Even ((x : ℕ) + u + k) := by
  simp_rw [Nat.even_iff]
  induction k generalizing u with
  | zero =>
    rw [walkEndpoints_zero, mem_singleton, Fin.ext_iff]
    omega
  | succ k ih =>
    rw [walkEndpoints_succ, mem_biUnion]
    simp_rw [ih, mem_neighborFinset, pathGraph_adj]
    constructor
    · rintro ⟨u', ⟨h1, h2, h3⟩, h⟩
      omega
    · rintro ⟨h1, h2, h3⟩
      have := u.isLt
      have := x.isLt
      -- Step back towards `x`, or bounce off a neighbour when `u = x`.
      by_cases hlt : (x : ℕ) < u ∨ ((x : ℕ) = u ∧ (u : ℕ) + 1 = N)
      · exact ⟨⟨u - 1, by omega⟩, by simp only; omega, Or.inl (by simp only; omega)⟩
      · exact ⟨⟨u + 1, by omega⟩, by simp only; omega, Or.inr (by simp only)⟩

/-- On a path graph with at most one vertex there are no edges, so no walk takes a step. -/
private theorem walkEndpoints_pathGraph_succ_eq_empty (hN : N ≤ 1) (x : Fin N) (k : ℕ) :
    (pathGraph N).walkEndpoints x (k + 1) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro v hv
  obtain ⟨u, -, hv⟩ := mem_biUnion.1 (walkEndpoints_succ (pathGraph N) x k ▸ hv)
  rw [mem_neighborFinset, pathGraph_adj] at hv
  have := u.isLt
  have := v.isLt
  omega

/-- **The walk-endpoint tower of a path graph mixes.** On `A_N`, if `K ≥ N - 1` is even, then
walks with `K` steps from any vertex reached from `v₀` in `n` steps reach every vertex reached
from `v₀` in `n + K` steps. -/
theorem walkEndpoints_add_subset_walkEndpoints_pathGraph {K : ℕ} (hK : N ≤ K + 1) (hKe : Even K)
    {v₀ x : Fin N} {n : ℕ} (hx : x ∈ (pathGraph N).walkEndpoints v₀ n) :
    (pathGraph N).walkEndpoints v₀ (n + K) ⊆ (pathGraph N).walkEndpoints x K := by
  intro u hu
  rcases lt_or_ge N 2 with hN | hN
  · -- Without edges, only the walks with no steps exist.
    rcases Nat.eq_zero_or_pos (n + K) with h0 | h0
    · obtain rfl : K = 0 := by omega
      obtain rfl : n = 0 := by omega
      rw [walkEndpoints_zero, mem_singleton] at hx hu ⊢
      exact hu.trans hx.symm
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt h0
      rw [zero_add] at hj
      rw [hj, walkEndpoints_pathGraph_succ_eq_empty (by omega)] at hu
      exact absurd hu (notMem_empty u)
  · rw [mem_walkEndpoints_pathGraph_iff hN] at hx hu ⊢
    obtain ⟨r, hr⟩ := hKe
    simp only [Nat.even_iff] at hx hu ⊢
    have := u.isLt
    have := x.isLt
    omega

end SimpleGraph
