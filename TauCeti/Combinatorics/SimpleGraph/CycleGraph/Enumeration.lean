/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Finite.Perm
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.CycleGraph.Automorphism
import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.Cycle

/-!
# Counting connected two-regular labelled graphs

On a vertex type with `m ≥ 3` elements there are `(m - 1)! / 2` connected graphs in which every
vertex has exactly two neighbours, and for `m ≤ 2` there are none. These graphs are the ones
isomorphic to the cycle graph `C_m`. The `m!` bijections from `Fin m` to the vertices give each of
them once for every automorphism of `C_m`, and `C_m` has `2 * m` automorphisms.

## Main results

* `SimpleGraph.nonempty_cycleGraph_iso_iff`: on `m ≥ 3` vertices, the graphs isomorphic to `C_m` are
  the connected graphs in which every vertex has exactly two neighbours.
* `SimpleGraph.natCard_connected_ncard_neighborSet_eq_two`: on `m` vertices there are
  `(m - 1)! / 2` connected graphs in which every vertex has exactly two neighbours if `m ≥ 3`, and
  none if `m ≤ 2`. `SimpleGraph.two_mul_natCard_connected_ncard_neighborSet_eq_two` is the form
  without division, for `m ≥ 3`.

## References

* H. S. Wilf, *generatingfunctionology*, second edition, Academic Press, 1994, §3.9, pp. 85–86.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Note II.22, p. 133.
-/

public section

open scoped Nat

namespace SimpleGraph

variable {V : Type*}

/-- On a vertex type with `m ≥ 3` elements, a graph is isomorphic to the cycle graph `C_m` exactly
when it is connected and every vertex has exactly two neighbours. -/
theorem nonempty_cycleGraph_iso_iff {G : SimpleGraph V} (hV : 3 ≤ Nat.card V) :
    Nonempty (cycleGraph (Nat.card V) ≃g G) ↔
      G.Connected ∧ ∀ v, (G.neighborSet v).ncard = 2 := by
  classical
  have := Nat.finite_of_card_ne_zero (α := V) (by omega)
  have := Fintype.ofFinite V
  constructor
  · rintro ⟨e⟩
    have : NeZero (Nat.card V) := ⟨by omega⟩
    refine ⟨e.connected_iff.1 connected_cycleGraph, fun v ↦ ?_⟩
    rw [← e.apply_symm_apply v, ← Set.ncard_congr' (e.mapNeighborSet _), ncard_neighborSet]
    exact isRegularOfDegree_cycleGraph hV _
  · rintro ⟨hG, h2⟩
    obtain ⟨n, ⟨e⟩⟩ := exists_iso_cycleGraph hG fun v ↦ by rw [← ncard_neighborSet, h2 v]
    obtain rfl : Nat.card V = n := by simpa using Nat.card_congr e.toEquiv
    exact ⟨e.symm⟩

/-- On a vertex type with `m ≥ 3` elements, twice the number of connected graphs in which every
vertex has exactly two neighbours is `(m - 1)!`. -/
theorem two_mul_natCard_connected_ncard_neighborSet_eq_two (hV : 3 ≤ Nat.card V) :
    2 * Nat.card {G : SimpleGraph V // G.Connected ∧ ∀ v, (G.neighborSet v).ncard = 2} =
      (Nat.card V - 1)! := by
  have := Nat.finite_of_card_ne_zero (α := V) (by omega)
  have h := natCard_nonempty_iso_mul_natCard_iso_self (W := V) (cycleGraph (Nat.card V))
  simp only [nonempty_cycleGraph_iso_iff hV] at h
  rw [natCard_cycleGraph_iso_self hV,
    Nat.card_congr ((Finite.equivFin V).symm.equivCongr (.refl V)),
    Nat.card_perm, ← Nat.mul_factorial_pred (by omega)] at h
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < Nat.card V) (by rw [← h]; ring)

/-- **Counting connected two-regular labelled graphs.** On a finite vertex type with `m` elements,
the number of connected graphs in which every vertex has exactly two neighbours is `(m - 1)! / 2` if
`m ≥ 3`, and `0` if `m ≤ 2`. The quotient is exact, by
`SimpleGraph.two_mul_natCard_connected_ncard_neighborSet_eq_two`. -/
theorem natCard_connected_ncard_neighborSet_eq_two [Finite V] :
    Nat.card {G : SimpleGraph V // G.Connected ∧ ∀ v, (G.neighborSet v).ncard = 2} =
      if 3 ≤ Nat.card V then (Nat.card V - 1)! / 2 else 0 := by
  split_ifs with hV
  · rw [← two_mul_natCard_connected_ncard_neighborSet_eq_two hV, Nat.mul_div_cancel_left _ two_pos]
  · refine Nat.card_eq_zero.2 <| Or.inl ⟨fun ⟨G, hG, h2⟩ ↦ hV ?_⟩
    classical
    have := Fintype.ofFinite V
    obtain ⟨v⟩ := hG.nonempty
    exact Nat.succ_le_of_lt <| by
      rw [← h2 v, ncard_neighborSet, Nat.card_eq_fintype_card]
      exact G.degree_lt_card_verts v

end SimpleGraph
