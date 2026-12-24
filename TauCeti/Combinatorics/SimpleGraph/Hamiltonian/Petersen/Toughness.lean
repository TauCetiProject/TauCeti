/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Kneser.ErdosKoRado
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Hamiltonian.Petersen.Connectivity
import TauCeti.Combinatorics.SimpleGraph.Spectrum.Petersen
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# The toughness of the Petersen graph

The Petersen graph has toughness exactly `4/3`. If a vertex deletion leaves more than one
component, three times the number of deleted vertices is at least four times the number of
components. Deleting the four pairs that contain a fixed point leaves three disjoint edges,
so the bound is attained.

Representatives of the remaining components form an independent set. If there are four
components, `TauCeti.card_neighborFinset_inter_petersenGraph` forces every remaining vertex
to be a representative: any other vertex would be adjacent to representatives of two
different components. The bounds for fewer components follow from Hamiltonian vertex deletions.
-/

public section

namespace TauCeti

open Finset SimpleGraph

private abbrev PetersenVertex := {s : Finset (Fin 5) // s.card = 2}

private theorem petersenGraph_component_bounds (S : Finset PetersenVertex) :
    Nat.card (petersenGraph.induce (↑S : Set PetersenVertex)ᶜ).ConnectedComponent ≤ 4 ∧
      (Nat.card (petersenGraph.induce (↑S : Set PetersenVertex)ᶜ).ConnectedComponent = 4 →
        6 ≤ S.card) := by
  classical
  let H := petersenGraph.induce (↑S : Set PetersenVertex)ᶜ
  let rep (c : H.ConnectedComponent) : ↥((↑S : Set PetersenVertex)ᶜ) := c.out
  have hrep (c : H.ConnectedComponent) : H.connectedComponentMk (rep c) = c := Quot.out_eq c
  have hcomponent (v : ↥((↑S : Set PetersenVertex)ᶜ)) (c : H.ConnectedComponent)
      (h : petersenGraph.Adj v.val (rep c).val) : H.connectedComponentMk v = c :=
    (ConnectedComponent.connectedComponentMk_eq_of_adj (induce_adj.mpr h : H.Adj v (rep c))).trans
      (hrep c)
  let R : Finset PetersenVertex := univ.image fun c ↦ (rep c).val
  have hcard : R.card = Nat.card H.ConnectedComponent := by
    rw [Nat.card_eq_fintype_card, ← card_univ]
    exact card_image_of_injective _ (fun c d h ↦
      (hrep c).symm.trans ((congrArg H.connectedComponentMk (Subtype.ext h)).trans (hrep d)))
  have hindep : petersenGraph.IsIndepSet (R : Set PetersenVertex) := by
    intro x hx y hy hxy hadj
    obtain ⟨c, -, rfl⟩ := mem_image.mp (mem_coe.mp hx)
    obtain ⟨d, -, rfl⟩ := mem_image.mp (mem_coe.mp hy)
    have hcd := (hrep c).symm.trans (hcomponent (rep c) d hadj)
    exact hxy (congrArg (fun c ↦ (rep c).val) hcd)
  refine ⟨by simpa only [hcard, indepNum_petersenGraph] using hindep.card_le_indepNum, ?_⟩
  intro hc
  have hsub : Sᶜ ⊆ R := by
    intro v hv
    by_contra hvr
    let w : ↥((↑S : Set PetersenVertex)ᶜ) := ⟨v, mem_compl.mp hv⟩
    have hneighbor : (petersenGraph.neighborFinset v ∩ R).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨hxv, hxR⟩ := mem_inter.mp hx
      obtain ⟨hyv, hyR⟩ := mem_inter.mp hy
      obtain ⟨c, -, rfl⟩ := mem_image.mp hxR
      obtain ⟨d, -, rfl⟩ := mem_image.mp hyR
      have hcv := hcomponent w c ((petersenGraph.mem_neighborFinset v _).mp hxv)
      have hdv := hcomponent w d ((petersenGraph.mem_neighborFinset v _).mp hyv)
      exact congrArg (fun e ↦ (rep e).val) (hcv.symm.trans hdv)
    rw [card_neighborFinset_inter_petersenGraph hindep (hcard.trans hc) hvr] at hneighbor
    omega
  have hle := card_le_card hsub
  have hsum := card_add_card_compl S
  rw [hcard, hc] at hle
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
  obtain ⟨hle, heq⟩ := petersenGraph_component_bounds S
  by_cases h : Nat.card (petersenGraph.induce ((S : Set _)ᶜ)).ConnectedComponent = 4
  · have := heq h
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

end TauCeti
