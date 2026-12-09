/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Digraph.DeBruijn.Arrows
public import TauCeti.Combinatorics.Network.Eulerian.BEST
import TauCeti.Combinatorics.WeightedDigraph.DeBruijn

/-!
# Counting Eulerian circuits in de Bruijn graphs

Over a nonempty alphabet of `k` letters, the de Bruijn graph on length-`n` words has
`(k!) ^ (k ^ n)` Eulerian circuits, with the starting vertex and first arrow distinguished.
We first count circuits with a specified first arrow, using the BEST theorem and the
arborescence count. Summing over starting vertices gives the total count. The case of
length-zero registers is included: the circuits are precisely the orders of the `k` loops.

These are the graph-side counts needed to enumerate cyclic words in which every length-`n + 1`
word occurs exactly once. No quotient by rotations is taken.

Reference: R. P. Stanley, *Topics in Algebraic Combinatorics*, draft of 1 February 2013,
Theorem 10.10 and Corollary 10.11, pp. 197–198.
-/

public section

open Finset

namespace TauCeti.DeBruijn

variable {α : Type*} [Fintype α] {n : ℕ}

/-- The BEST count of de Bruijn Eulerian circuits with a specified first arrow. -/
theorem card_isEulerianCircuit_head_eq {s t : Fin n → α} (e : Hom s t) :
    Nat.card {c : ArrowWalk Hom s s //
      c.IsEulerianCircuit ∧ c.arrows.head? = some ⟨s, t, e⟩} =
        Fintype.card α ^ (Fintype.card α ^ n - n - 1) *
          (Fintype.card α - 1).factorial ^ (Fintype.card α ^ n) := by
  classical
  have : Nonempty α := ⟨e.val⟩
  rw [ArrowWalk.card_isEulerianCircuit_head_eq
    (fun _ ↦ by simp) (fun _ ↦ by simpa using Fintype.card_pos (α := α)) e]
  simp [arborescenceSum_adjacency]

/-- The number of de Bruijn Eulerian circuits based at a specified vertex. -/
theorem card_isEulerianCircuit_eq [Nonempty α] (s : Fin n → α) :
    Nat.card {c : ArrowWalk Hom s s // c.IsEulerianCircuit} =
      Fintype.card α * (Fintype.card α ^ (Fintype.card α ^ n - n - 1) *
        (Fintype.card α - 1).factorial ^ (Fintype.card α ^ n)) := by
  classical
  rw [ArrowWalk.card_isEulerianCircuit_eq
    (fun _ ↦ by simp) (fun _ ↦ by simpa using Fintype.card_pos (α := α)) s]
  simp [arborescenceSum_adjacency]

/-- With the starting vertex and the first arrow distinguished, the number of Eulerian
circuits of the de Bruijn graph is `(k!) ^ (k ^ n)` on a nonempty `k`-letter alphabet. -/
theorem card_sigma_isEulerianCircuit [Nonempty α] :
    Nat.card (Σ s : Fin n → α, {c : ArrowWalk Hom s s // c.IsEulerianCircuit}) =
      (Fintype.card α).factorial ^ (Fintype.card α ^ n) := by
  classical
  rw [Nat.card_sigma]
  simp only [card_isEulerianCircuit_eq, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_fin, smul_eq_mul]
  have hk : 0 < Fintype.card α := Fintype.card_pos
  by_cases h1 : Fintype.card α = 1
  · simp [h1]
  · have hn : n < Fintype.card α ^ n := Nat.lt_pow_self (by omega)
    have hexp : n + 1 + (Fintype.card α ^ n - n - 1) = Fintype.card α ^ n := by omega
    calc
      _ = Fintype.card α ^ (n + 1 + (Fintype.card α ^ n - n - 1)) *
          (Fintype.card α - 1).factorial ^ (Fintype.card α ^ n) := by
        rw [pow_add, pow_succ]
        ring
      _ = _ := by rw [hexp, ← mul_pow, Nat.mul_factorial_pred (by omega)]

end TauCeti.DeBruijn
