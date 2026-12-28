/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Transitive.Connectivity
import TauCeti.Combinatorics.SimpleGraph.Connectivity.CommonCycle
import TauCeti.Combinatorics.SimpleGraph.Connectivity.LongestCycle
import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.Cycle
import TauCeti.Combinatorics.SimpleGraph.Paths
import TauCeti.GroupTheory.GroupAction.Transitive

/-!
# Long cycles in vertex-transitive graphs

This file proves Babai's theorem on the length of a longest cycle in a connected finite
vertex-transitive graph: on `n ≥ 3` vertices, there is a cycle of length `ℓ` with `3n ≤ ℓ²`.

## Main results

* `SimpleGraph.IsVertexTransitive.exists_isCycle_three_mul_card_le_length_sq`: Babai's theorem
  (Godsil–Royle,
  Theorem 3.6.3).

## References

* L. Babai, *Long cycles in vertex-transitive graphs*, J. Graph Theory 3 (1979), 301–304.
* C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, Section 3.6.
-/

public section

open Finset
open scoped Pointwise

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- **Babai's theorem (Godsil–Royle, Theorem 3.6.3).** A connected finite vertex-transitive graph
on `n ≥ 3` vertices has a cycle of length `ℓ` with `3n ≤ ℓ²`. -/
theorem IsVertexTransitive.exists_isCycle_three_mul_card_le_length_sq [Fintype V]
    (hvt : G.IsVertexTransitive) (hG : G.Connected) (hV : 3 ≤ Fintype.card V) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ 3 * Fintype.card V ≤ c.length ^ 2 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨d, hd⟩ := hvt.exists_isRegularOfDegree
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have h2d : 2 ≤ d := hd v₀ ▸ hvt.two_le_degree hG
    (by rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast hV) v₀
  by_cases hd2 : d = 2
  · subst hd2
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨c, hc⟩ := (hG.isHamiltonian_of_isRegularOfDegree_two hd).exists_isHamiltonianCycle v₀
    refine ⟨v₀, c, hc.isCycle, ?_⟩
    rw [hc.length_eq, sq]
    exact Nat.mul_le_mul_right _ hV
  have h3d : 3 ≤ d := by omega
  have h3conn : G.IsVertexConnected 3 := hvt.isVertexConnected_three hG (fun w ↦ hd w ▸ h3d)
  have hex : ∃ (u : V) (c : G.Walk u u), c.IsCycle := by
    obtain ⟨v₁, hv₁⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v₀
    have h2conn : G.IsVertexConnected 2 := h3conn.anti (by exact_mod_cast (by omega : 2 ≤ 3))
    obtain ⟨c, hc, -⟩ := h2conn.exists_isCycle_mem_support hv₁.symm
    exact ⟨v₀, c, hc⟩
  obtain ⟨u, c, hc, hmax⟩ := exists_isCycle_forall_isCycle_length_le_length hex
  refine ⟨u, c, hc, ?_⟩
  have hcard : #c.support.toFinset = c.length := hc.card_support_toFinset
  have : MulAction.IsPretransitive (G ≃g G) V := isVertexTransitive_iff_isPretransitive.1 hvt
  have hbound : 3 * Fintype.card V ≤ #c.support.toFinset * #c.support.toFinset := by
    refine Finset.mul_card_le_card_mul_card_of_forall_le_card_inter (G := G ≃g G)
      c.support.toFinset c.support.toFinset fun φ ↦ ?_
    let d : G.Walk (φ u) (φ u) := c.map φ.toHom
    have hd_cyc : d.IsCycle := Walk.IsCycle.map (f := φ.toHom) φ.injective hc
    have hd_len : d.length = c.length := Walk.length_map _ _
    have hd_max : ∀ (w : V) (e : G.Walk w w), e.IsCycle → e.length ≤ d.length :=
      fun w e he ↦ hd_len ▸ hmax w e he
    have hd_supp : d.support.toFinset = φ • c.support.toFinset := by
      ext x
      simp [d, Walk.support_map, Finset.mem_smul_finset, RelIso.smul_def]
    rw [← hd_supp]
    exact h3conn.three_le_card_inter_of_longest_cycles hc hd_cyc hmax hd_max
  rwa [hcard, ← sq] at hbound

end SimpleGraph
