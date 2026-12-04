/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.Basic

import TauCeti.Algebra.BigOperators.Finset.Filter

/-!
# Perfect codes in graphs

A set `C` of vertices of a graph is an `e`-perfect code (`SimpleGraph.IsPerfectCode`) when every
vertex is within extended distance `e` of exactly one element of `C`, so that the balls of radius
`e` about the elements of `C` partition the vertex set. In a distance-regular graph every ball of
radius `e` has `∑_(i ≤ e) k_i` vertices, which gives the sphere-packing identity.

## Main definitions

* `SimpleGraph.IsPerfectCode`: `C` is an `e`-perfect code of `G`.

## Main results

* `SimpleGraph.IsDistanceRegular.card_mul_sum_sphereCount`: an `e`-perfect code `C` of a
  distance-regular graph has `|C| ∑_(i ≤ e) k_i = |V|`.

## References

* A. E. Brouwer, A. M. Cohen, A. Neumaier, *Distance-Regular Graphs*, Ergebnisse der Mathematik
  und ihrer Grenzgebiete (3) 18, Springer, 1989, §2.5, p. 56.

The definition is adapted from `SimpleGraph.IsPerfectCode` in
`ASGT/AssociationSchemesAndDistanceRegularGraphs/PerfectCodes.lean` of lean-ASGT
(https://github.com/bjbraams/lean-ASGT).
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- A set `C` of vertices is an **`e`-perfect code** of `G` when every vertex is within extended
distance `e` of exactly one element of `C`. Vertices in different components are at extended
distance `⊤`, so on a disconnected graph every component meets `C`. -/
def IsPerfectCode (e : ℕ) (C : Finset V) : Prop :=
  ∀ x, ∃! c, c ∈ C ∧ G.edist c x ≤ e

variable {G}

/-- Unfolds `IsPerfectCode`: every vertex is within extended distance `e` of exactly one element
of `C`. -/
theorem isPerfectCode_iff {e : ℕ} {C : Finset V} :
    G.IsPerfectCode e C ↔ ∀ x, ∃! c, c ∈ C ∧ G.edist c x ≤ e :=
  Iff.rfl

/-- **Sphere packing in a distance-regular graph.** An `e`-perfect code `C` of a distance-regular
graph with sphere sizes `k_i` has `|C| ∑_(i ≤ e) k_i = |V|`. -/
theorem IsDistanceRegular.card_mul_sum_sphereCount [Fintype V] [DecidableRel G.Adj]
    (hG : G.IsDistanceRegular) {e : ℕ} {C : Finset V} (hC : G.IsPerfectCode e C) :
    #C * ∑ i ∈ range (e + 1), G.sphereCount i = Fintype.card V := by
  -- The ball of radius `e` about every vertex has `∑_(i ≤ e) k_i` vertices.
  have hball (c : V) : #{x | G.edist c x ≤ e} = ∑ i ∈ range (e + 1), G.sphereCount i := by
    have hdist (x : V) : G.edist c x ≤ e ↔ G.dist c x < e + 1 := by
      rw [← (hG.connected.preconnected c x).coe_dist_eq_edist, Nat.cast_le, Nat.lt_succ_iff]
    simp_rw [hdist]
    rw [card_eq_sum_card_fiberwise (s := {x | G.dist c x < e + 1}) (f := G.dist c)
      (t := range (e + 1))
      fun x hx ↦ mem_range.2 (mem_filter.1 hx).2]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [← hG.card_dist_eq_sphereCount c, filter_filter]
    exact congrArg card <| filter_congr fun x _ ↦ ⟨And.right, fun hx ↦ ⟨hx ▸ mem_range.1 hi, hx⟩⟩
  rw [← card_univ, ← sum_card_filter_eq_card_of_existsUnique (s := C) (t := univ)
      (r := fun c x ↦ G.edist c x ≤ e) fun x _ ↦ hC x,
    sum_congr rfl fun c _ ↦ hball c, sum_const, smul_eq_mul]

end SimpleGraph
