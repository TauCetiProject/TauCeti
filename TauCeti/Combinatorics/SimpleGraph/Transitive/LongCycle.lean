/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Transitive.Connectivity
public import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.Cycle
import TauCeti.GroupTheory.GroupAction.Transitive

/-!
# Long cycles in vertex-transitive graphs

This file proves Babai's theorem on the length of a longest cycle in a connected finite
vertex-transitive graph: on `n ≥ 3` vertices, there is a cycle of length `ℓ` with `3n ≤ ℓ²`.

## Main results

* `SimpleGraph.exists_isCycle_three_mul_card_le_length_sq`: Babai's theorem (Godsil–Royle,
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
theorem exists_isCycle_three_mul_card_le_length_sq [Fintype V] (hG : G.Connected)
    (hvt : G.IsVertexTransitive) (hV : 3 ≤ Fintype.card V) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ 3 * Fintype.card V ≤ c.length ^ 2 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨d, hd⟩ := hvt.exists_isRegularOfDegree
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have h2d : 2 ≤ d := hd v₀ ▸ hvt.two_le_degree hG hV v₀
  by_cases hd2 : d = 2
  · subst hd2
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨c, hc⟩ := (isHamiltonian_of_isRegularOfDegree_two hG hd).exists_isHamiltonianCycle v₀
    refine ⟨v₀, c, hc.isCycle, ?_⟩
    rw [hc.length_eq, sq]
    exact Nat.mul_le_mul_right _ hV
  have h3d : 3 ≤ d := by omega
  have h2conn : G.IsVertexConnected 2 := hvt.isVertexConnected_two hG hV
  have hex : ∃ (u : V) (c : G.Walk u u), c.IsCycle := by
    obtain ⟨v₁, hv₁⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v₀
    obtain ⟨c, hc, -⟩ := h2conn.exists_isCycle_mem_support hv₁.symm
    exact ⟨v₀, c, hc⟩
  obtain ⟨u, c, hc, hmax⟩ := exists_isCycle_forall_length_le hex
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
    set I := c.support.toFinset ∩ d.support.toFinset
    by_contra hlt
    push Not at hlt
    rcases (by omega : #I = 0 ∨ #I = 1 ∨ #I = 2) with h0 | h1 | h2
    · exact not_disjoint_of_longest_cycles h2conn hc hd_cyc hmax hd_max
        (List.disjoint_left.2 fun z hzc hzd ↦ by
          have : z ∈ I := mem_inter.2 ⟨List.mem_toFinset.2 hzc, List.mem_toFinset.2 hzd⟩
          rw [Finset.card_eq_zero.1 h0] at this
          exact notMem_empty z this)
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h1
      have hxI : x ∈ I := by rw [hx]; exact mem_singleton_self x
      have hxc : x ∈ c.support := List.mem_toFinset.1 (mem_inter.1 hxI).1
      have hxd : x ∈ d.support := List.mem_toFinset.1 (mem_inter.1 hxI).2
      refine not_inter_eq_singleton_of_longest_cycles h2conn (hc.rotate hxc) (hd_cyc.rotate hxd)
        (fun w e he ↦ by simpa [Walk.length_rotate] using hmax w e he)
        (fun w e he ↦ by simpa [Walk.length_rotate] using hd_max w e he) fun z hzc hzd ↦ ?_
      have hzI : z ∈ I := mem_inter.2 ⟨List.mem_toFinset.2 (by simpa [Walk.mem_support_rotate_iff]
        using hzc), List.mem_toFinset.2 (by simpa [Walk.mem_support_rotate_iff] using hzd)⟩
      rw [hx, mem_singleton] at hzI
      exact hzI
    · obtain ⟨x, y, hxy, hI⟩ := Finset.card_eq_two.1 h2
      have hxI : x ∈ I := by rw [hI]; simp
      have hyI : y ∈ I := by rw [hI]; simp
      obtain ⟨a, b, ⟨hax, hay⟩, ⟨hbx, hby⟩, hsep⟩ :=
        exists_forall_walk_mem_of_longest_cycles_inter_two hc hd_cyc hmax hd_max
          ⟨List.mem_toFinset.1 (mem_inter.1 hxI).1, List.mem_toFinset.1 (mem_inter.1 hxI).2⟩
          ⟨List.mem_toFinset.1 (mem_inter.1 hyI).1, List.mem_toFinset.1 (mem_inter.1 hyI).2⟩
          hxy fun w hwc hwd ↦ by
            have hwI : w ∈ I := mem_inter.2 ⟨List.mem_toFinset.2 hwc, List.mem_toFinset.2 hwd⟩
            rw [hI] at hwI
            simpa using hwI
      obtain ⟨q, hq⟩ := hvt.exists_walk_avoiding_pair hG (fun w ↦ hd w ▸ h3d) hax hay hbx hby
      obtain ⟨w, hw, hwxy⟩ := hsep q
      exact hwxy.elim (hq w hw).1 (hq w hw).2
  rwa [hcard, ← sq] at hbound

end SimpleGraph
