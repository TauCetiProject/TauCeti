/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Hamiltonian.Petersen.Connectivity
import TauCeti.Combinatorics.SimpleGraph.Kneser.Petersen
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.NormNum

/-!
# Exact toughness of the Petersen graph

The least ratio of deleted vertices to remaining components, over vertex sets whose deletion
leaves at least two components, is `4 / 3`. The Hamiltonian vertex deletions give a strict
component bound, and the description of four-vertex independent sets controls the only case
where that bound is insufficient. Deleting the four pairs containing one fixed point attains
the minimum.
-/

public section

namespace TauCeti

open Finset SimpleGraph

private abbrev PetersenVertex := {s : Finset (Fin 5) | s.card = 2}

private theorem petersen_components_le_four {S : Finset PetersenVertex} :
    Nat.card (petersenGraph.induce (S : Set PetersenVertex)ᶜ).ConnectedComponent ≤ 4 ∧
      (Nat.card (petersenGraph.induce (S : Set PetersenVertex)ᶜ).ConnectedComponent = 4 →
        6 ≤ S.card) := by
  have hstar (a : Fin 5) : kneserStar 2 a = Finset.univ.filter
      (fun v : PetersenVertex ↦ a ∈ v.val) := by
    ext v
    simp
  have hneighbors : ∀ (a : Fin 5) (v : PetersenVertex), v ∉ kneserStar 2 a →
      ((kneserStar 2 a).filter (petersenGraph.Adj v)).card = 2 := by
    simp only [hstar, mem_filter, mem_univ, true_and, filter_filter]
    decide
  classical
  let H := petersenGraph.induce (S : Set PetersenVertex)ᶜ
  let := Fintype.ofFinite H.ConnectedComponent
  have hmk : Function.Surjective H.connectedComponentMk := fun c ↦ c.exists_rep
  obtain ⟨rep, hrep⟩ := hmk.hasRightInverse
  let e : H.ConnectedComponent ↪ PetersenVertex :=
    ⟨fun c ↦ (rep c).val, fun _ _ h ↦ hrep.injective (Subtype.ext h)⟩
  let R := Finset.univ.map e
  have hRcard : R.card = Nat.card H.ConnectedComponent := by
    rw [card_map, card_univ, Nat.card_eq_fintype_card]
  have hR : petersenGraph.IsIndepSet (R : Set PetersenVertex) := by
    intro x hx y hy hne hadj
    obtain ⟨cx, _, rfl⟩ := mem_map.mp (mem_coe.mp hx)
    obtain ⟨cy, _, rfl⟩ := mem_map.mp (mem_coe.mp hy)
    have h := ConnectedComponent.connectedComponentMk_eq_of_adj
      (induce_adj.mpr hadj : H.Adj (rep cx) (rep cy))
    exact hne (congrArg e ((hrep cx).symm.trans (h.trans (hrep cy))))
  have hα : petersenGraph.indepNum = 4 :=
    (indepNum_kneserGraph (α := Fin 5) (k := 2) (by decide)).trans (by decide)
  have hle := hR.card_le_indepNum
  rw [hRcard, hα] at hle
  refine ⟨hle, fun hfour ↦ ?_⟩
  obtain ⟨a, ha⟩ := exists_eq_kneserStar_of_isIndepSet_petersenGraph hR (hRcard.trans hfour)
  -- A remaining vertex outside the star would join two distinct component representatives.
  have hsubset : Sᶜ ⊆ R := by
    intro v hv
    by_contra hvR
    have hn := hneighbors a v (ha ▸ hvR)
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega :
      1 < ((kneserStar 2 a).filter (petersenGraph.Adj v)).card)
    obtain ⟨cx, _, rfl⟩ := mem_map.mp (ha.symm ▸ (mem_filter.mp hx).1)
    obtain ⟨cy, _, rfl⟩ := mem_map.mp (ha.symm ▸ (mem_filter.mp hy).1)
    let w : ↥((S : Set PetersenVertex)ᶜ) := ⟨v, mem_compl.mp hv⟩
    have hx' := ConnectedComponent.connectedComponentMk_eq_of_adj
      (induce_adj.mpr (mem_filter.mp hx).2 : H.Adj w (rep cx))
    have hy' := ConnectedComponent.connectedComponentMk_eq_of_adj
      (induce_adj.mpr (mem_filter.mp hy).2 : H.Adj w (rep cy))
    exact hxy (congrArg e ((hrep cx).symm.trans (hx'.symm.trans (hy'.trans (hrep cy)))))
  have h := card_le_card hsubset
  rw [card_compl, petersenGraph_card.1, hRcard, hfour] at h
  omega

/-- A deletion leaving at least two components in the Petersen graph has a ratio of deleted
vertices to components of at least `4 / 3`. -/
theorem four_mul_card_connectedComponent_petersenGraph_induce_compl_le
    {S : Finset {s : Finset (Fin 5) | s.card = 2}}
    (hS : 1 < Nat.card (petersenGraph.induce (S : Set _)ᶜ).ConnectedComponent) :
    4 * Nat.card (petersenGraph.induce (S : Set _)ᶜ).ConnectedComponent ≤ 3 * S.card := by
  have hcard : 3 ≤ S.card := by
    by_contra! h
    have hpre := (isVertexConnected_iff.mp isVertexConnected_petersenGraph).2
      (s := (S : Set PetersenVertex)) (by exact_mod_cast h)
    have hsub := hpre.subsingleton_connectedComponent
    exact hS.not_ge (Finite.card_le_one_iff_subsingleton.mpr hsub)
  obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < S.card)
  have hstrict := card_connectedComponent_induce_compl_lt_of_isHamiltonian_induce_ne
    (isHamiltonian_petersenGraph_induce_ne v) hv (by omega)
  obtain ⟨hle, hfour⟩ := petersen_components_le_four (S := S)
  by_cases heq : Nat.card (petersenGraph.induce (S : Set _)ᶜ).ConnectedComponent = 4
  · have := hfour heq
    omega
  · omega

private theorem three_le_components_delete_star :
    3 ≤ Nat.card (petersenGraph.induce
      (kneserStar 2 (0 : Fin 5) : Set PetersenVertex)ᶜ).ConnectedComponent := by
  let S := kneserStar 2 (0 : Fin 5)
  let H := petersenGraph.induce (S : Set PetersenVertex)ᶜ
  -- Each complementary pair of vertices receives the same label.
  let label (v : PetersenVertex) : Fin 3 :=
    if 1 ∈ v.val ↔ 2 ∈ v.val then 0 else if 1 ∈ v.val ↔ 3 ∈ v.val then 1 else 2
  have hlabel : ∀ x y : PetersenVertex, x ∉ S → y ∉ S → petersenGraph.Adj x y →
      label x = label y := by
    simp only [S, mem_kneserStar]
    decide
  have hsurj : ∀ i : Fin 3, ∃ x : PetersenVertex, x ∉ S ∧ label x = i := by
    simp only [S, mem_kneserStar]
    decide
  have hwalk {x y : ↥((S : Set PetersenVertex)ᶜ)} (p : H.Walk x y) :
      label x.val = label y.val := by
    induction p with
    | nil => rfl
    | @cons u v _ ha _ ih => exact (hlabel u.val v.val u.prop v.prop (induce_adj.mp ha)).trans ih
  let f := ConnectedComponent.lift (G := H) (fun x ↦ label x.val) (fun _ _ p _ ↦ hwalk p)
  have hf : Function.Surjective f := by
    intro i
    obtain ⟨x, hx, hi⟩ := hsurj i
    refine ⟨H.connectedComponentMk ⟨x, hx⟩, ?_⟩
    simpa only [f, ConnectedComponent.lift_mk] using hi
  simpa only [Nat.card_fin] using Nat.card_le_card_of_surjective f hf

/-- The Petersen graph has toughness `4 / 3`. This is the least ratio of the number of deleted
vertices to the number of remaining components among deletions leaving at least two components. -/
theorem isLeast_petersenGraph_toughness :
    IsLeast {q : ℚ | ∃ S : Finset {s : Finset (Fin 5) | s.card = 2},
      let c := Nat.card (petersenGraph.induce (S : Set _)ᶜ).ConnectedComponent
      1 < c ∧ q = (S.card : ℚ) / c} (4 / 3) := by
  constructor
  · let S := kneserStar 2 (0 : Fin 5)
    have hcard : S.card = 4 := (card_kneserStar one_le_two _).trans (by decide)
    have hthree := three_le_components_delete_star
    have hcut : 1 < Nat.card (petersenGraph.induce (S : Set _)ᶜ).ConnectedComponent :=
      lt_of_lt_of_le (by decide : 1 < 3) hthree
    have hbound := four_mul_card_connectedComponent_petersenGraph_induce_compl_le hcut
    rw [hcard] at hbound
    have hc : Nat.card (petersenGraph.induce (S : Set _)ᶜ).ConnectedComponent = 3 :=
      le_antisymm (by omega) hthree
    exact ⟨S, hcut, by rw [hcard, hc]; norm_num⟩
  · rintro q ⟨S, hcut, rfl⟩
    have hc : (0 : ℚ) < Nat.card (petersenGraph.induce (S : Set _)ᶜ).ConnectedComponent :=
      Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one hcut)
    have hbound := four_mul_card_connectedComponent_petersenGraph_induce_compl_le hcut
    apply (div_le_div_iff₀ (by norm_num : (0 : ℚ) < 3) hc).mpr
    rw [mul_comm (S.card : ℚ) 3]
    exact_mod_cast hbound

end TauCeti
