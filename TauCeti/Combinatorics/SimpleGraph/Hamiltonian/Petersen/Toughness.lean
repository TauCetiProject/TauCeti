/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Kneser.ErdosKoRado
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Clique.ConnectedComponent
import TauCeti.Combinatorics.SimpleGraph.Hamiltonian.Petersen.Connectivity
import TauCeti.Combinatorics.SimpleGraph.Kneser.Petersen
import TauCeti.Combinatorics.SimpleGraph.Spectrum.Petersen
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Tactic.NormNum

/-!
# The toughness of the Petersen graph

The toughness of a graph is the least value of `#S / c(G - S)` over the vertex sets `S` whose
deletion leaves at least two connected components, `c(G - S)` being their number.
The Petersen graph has toughness exactly `4/3`. If a vertex deletion leaves more than one
component, three times the number of deleted vertices is at least four times the number of
components. Deleting the four pairs that contain a fixed point leaves three disjoint edges,
so the bound is attained.

Representatives of the remaining components form an independent set. If there are four
components, `TauCeti.card_neighborFinset_inter_petersenGraph` forces every remaining vertex
to be a representative: any other vertex would be adjacent to representatives of two
different components. The bounds for fewer components follow from Hamiltonian vertex deletions.

## Main results

* `TauCeti.four_mul_card_connectedComponent_petersenGraph_induce_compl_le`: deleting a set `S`
  that leaves at least two components leaves at most `3/4 · #S` of them.
* `TauCeti.card_connectedComponent_petersenGraph_induce_compl_kneserStar`: deleting the star of a
  point leaves three components.
* `TauCeti.isLeast_card_div_natCard_connectedComponent_petersenGraph`: the toughness of the
  Petersen graph is `4/3`.

## References

* J. A. Bondy and U. S. R. Murty, *Graph Theory with Applications*, North-Holland, 1976,
  Theorem 4.2 and the remark following it on the Petersen graph.
-/

public section

namespace TauCeti

open Finset SimpleGraph

private abbrev PetersenVertex := {s : Finset (Fin 5) // s.card = 2}

private theorem six_le_card_of_petersenGraph_four_components (S : Finset PetersenVertex)
    (hc : Nat.card (petersenGraph.induce (↑S : Set PetersenVertex)ᶜ).ConnectedComponent = 4) :
    6 ≤ S.card := by
  classical
  obtain ⟨R, _, hindep, hcard, hneighbor⟩ :=
    petersenGraph.exists_isIndepSet_card_eq_card_connectedComponent_induce (↑S : Set _)ᶜ
  have hRcard := hcard.trans hc
  have hsub : Sᶜ ⊆ R := by
    intro v hv
    by_contra hvr
    have h := hneighbor v (mem_compl.mp hv)
    have hle : (petersenGraph.neighborFinset v ∩ R).card ≤ 1 := by
      rw [← Set.ncard_coe_finset, coe_inter, coe_neighborFinset]
      exact Set.ncard_le_one_iff_subsingleton.mpr h
    rw [card_neighborFinset_inter_petersenGraph hindep hRcard hvr] at hle
    omega
  have hle := card_le_card hsub
  have hsum := card_add_card_compl S
  rw [hRcard] at hle
  have hsize : Fintype.card PetersenVertex = 10 := petersenGraph_card.1
  omega

/-- Deleting a vertex set that leaves at least two components in the Petersen graph gives a
ratio of deleted vertices to remaining components of at least `4/3`. -/
theorem four_mul_card_connectedComponent_petersenGraph_induce_compl_le
    {S : Finset {s : Finset (Fin 5) // s.card = 2}}
    (hS : 1 < Nat.card (petersenGraph.induce ((S : Set _)ᶜ)).ConnectedComponent) :
    4 * Nat.card (petersenGraph.induce ((S : Set _)ᶜ)).ConnectedComponent ≤ 3 * S.card := by
  have hcard : 1 < S.card := by
    by_contra! h
    have hsmall : (↑S : Set PetersenVertex).encard < 3 := by
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast (show S.card < 3 by omega)
    have hpre := (isVertexConnected_iff.mp isVertexConnected_petersenGraph).2 hsmall
    exact hS.not_ge (Finite.card_le_one_iff_subsingleton.2
      hpre.subsingleton_connectedComponent)
  obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < S.card)
  have hlt := card_connectedComponent_induce_compl_lt_of_isHamiltonian_induce_ne
    (isHamiltonian_petersenGraph_induce_ne v) hv hcard
  have hle := petersenGraph.card_connectedComponent_induce_le_indepNum (↑S : Set _)ᶜ
  rw [indepNum_petersenGraph] at hle
  by_cases h : Nat.card (petersenGraph.induce ((S : Set _)ᶜ)).ConnectedComponent = 4
  · have := six_le_card_of_petersenGraph_four_components S h
    omega
  · omega

/-- Deleting the four vertices containing a fixed point leaves three components in the Petersen
graph. In particular this deletion attains the toughness bound. -/
theorem card_connectedComponent_petersenGraph_induce_compl_kneserStar (a : Fin 5) :
    Nat.card (petersenGraph.induce ((kneserStar 2 a : Set _)ᶜ)).ConnectedComponent = 3 := by
  have hset : ((kneserStar 2 a : Set PetersenVertex)ᶜ) =
      {v : PetersenVertex | a ∉ v.val} := by
    ext v
    exact not_congr (mem_kneserStar (k := 2) (a := a) (s := v))
  rw [hset, Nat.card_eq_fintype_card]
  clear hset
  -- The induced graph has six vertices. Compute its quotient by Mathlib's decidable reachability.
  revert a
  decide +kernel

/-- The toughness of the Petersen graph is `4/3`: over the vertex sets `S` whose deletion leaves
at least two components, the least value of `#S` divided by the number of components is `4/3`. -/
theorem isLeast_card_div_natCard_connectedComponent_petersenGraph :
    IsLeast {r : ℚ | ∃ S : Finset {s : Finset (Fin 5) | s.card = 2},
      2 ≤ Nat.card (petersenGraph.induce ((S : Set _)ᶜ)).ConnectedComponent ∧
        r = #S / Nat.card (petersenGraph.induce ((S : Set _)ᶜ)).ConnectedComponent} (4 / 3) := by
  refine ⟨⟨kneserStar 2 4, ?_, ?_⟩, ?_⟩
  · rw [card_connectedComponent_petersenGraph_induce_compl_kneserStar]
    decide
  · rw [card_connectedComponent_petersenGraph_induce_compl_kneserStar,
      card_kneserStar_two_fin_five]
    norm_num
  · rintro r ⟨S, hS, rfl⟩
    have h := four_mul_card_connectedComponent_petersenGraph_induce_compl_le hS
    rw [div_le_div_iff₀ (by norm_num) (by exact_mod_cast (by omega))]
    exact_mod_cast (by omega)

end TauCeti
