/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Action.End
public import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# The clique–coclique bound

`SimpleGraph.IsVertexTransitive` expresses transitivity of the graph automorphisms on vertices.
Using `MulAction.orbitProdStabilizerEquivGroup` and
`TauCeti.Combinatorics.SimpleGraph.Clique.Basic`,
`SimpleGraph.IsVertexTransitive.card_mul_card_le` bounds the product of the sizes of a clique
and an independent set. Applying this to maximum sets gives
`SimpleGraph.IsVertexTransitive.indepNum_mul_cliqueNum_le`.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A graph `G` is vertex-transitive if its automorphism action on vertices is pretransitive. -/
abbrev IsVertexTransitive (G : SimpleGraph V) : Prop :=
  MulAction.IsPretransitive (G ≃g G) V

/-- A graph is vertex-transitive exactly when an automorphism sends any vertex to any other. -/
@[simp]
theorem isVertexTransitive_iff : G.IsVertexTransitive ↔ ∀ u v : V, ∃ f : G ≃g G, f u = v := by
  rw [IsVertexTransitive, MulAction.isPretransitive_iff]
  rfl

/-- In a finite vertex-transitive graph, the product of the sizes of an independent set `s`
and a clique `t` is at most the number of vertices. -/
theorem IsVertexTransitive.card_mul_card_le [Finite V] (hG : G.IsVertexTransitive)
    {s t : Finset V} (hs : G.IsIndepSet (s : Set V)) (ht : G.IsClique (t : Set V)) :
    s.card * t.card ≤ Nat.card V := by
  classical
  obtain h | ⟨⟨o⟩⟩ := isEmpty_or_nonempty V
  · simp only [Finset.eq_empty_of_isEmpty s, Finset.card_empty, Nat.zero_mul, Nat.zero_le]
  have htrans : ∀ x y : V, ∃ f : G ≃g G, f x = y := isVertexTransitive_iff.mp hG
  choose a ha using htrans o
  let Fix := MulAction.stabilizer (G ≃g G) o
  let : Finite (G ≃g G) := Finite.of_injective _ RelIso.toEquiv_injective
  let e : V ≃ MulAction.orbit (G ≃g G) o :=
    ((Set.equivOfEq (MulAction.orbit_eq_univ (G ≃g G) o)).trans (Equiv.Set.univ V)).symm
  -- Send the clique vertex into the independent set, with one choice per stabilizer element.
  let send (p : (s × t) × Fix) : G ≃g G := a p.1.1 * p.2.val * (a p.1.2)⁻¹
  have hsend (p : (s × t) × Fix) : send p p.1.2 = p.1.1 := by
    have hy : (a p.1.2)⁻¹ p.1.2 = o := (RelIso.symm_apply_eq _).2 (ha _).symm
    have hf : p.2.val o = o := MulAction.mem_stabilizer_iff.mp p.2.property
    have hx : a p.1.1.val o = p.1.1 := ha _
    simp only [send, RelIso.mul_apply, hy, hf, hx]
  have hinj : Function.Injective send := by
    rintro ⟨⟨x, y⟩, f⟩ ⟨⟨x', y'⟩, f'⟩ he
    have hxy : send ((x, y), f) y = x := hsend ((x, y), f)
    have hxy' : send ((x, y), f) y' = x' := he ▸ hsend ((x', y'), f')
    have hs' : G.IsIndepSet (send ((x, y), f) ⁻¹' (s : Set V)) :=
      (send ((x, y), f)).toHom.isIndepSet_preimage hs
    have hsub := ht.inter_isIndepSet_subsingleton hs'
    obtain rfl : y = y' := Subtype.ext
      (hsub ⟨y.property, by simpa only [Set.mem_preimage, hxy, Finset.mem_coe] using x.property⟩
        ⟨y'.property, by simpa only [Set.mem_preimage, hxy', Finset.mem_coe] using x'.property⟩)
    obtain rfl : x = x' := Subtype.ext (hxy.symm.trans hxy')
    have hf : f.val = f'.val := mul_left_cancel (mul_right_cancel he)
    rw [Subtype.ext hf]
  have hcard : Nat.card ((s × t) × Fix) ≤ Nat.card (G ≃g G) :=
    Nat.card_le_card_of_injective send hinj
  rw [← Nat.card_congr ((e.prodCongr (Equiv.refl Fix)).trans
    (MulAction.orbitProdStabilizerEquivGroup (G ≃g G) o))] at hcard
  simp only [Nat.card_prod, Nat.card_eq_finsetCard] at hcard
  exact Nat.le_of_mul_le_mul_right hcard Nat.card_pos

/-- In a finite vertex-transitive graph, the product of the independence number and clique
number is at most `Fintype.card V` (the clique–coclique bound; see Godsil–Royle, §7.2). -/
theorem IsVertexTransitive.indepNum_mul_cliqueNum_le [Fintype V] (hG : G.IsVertexTransitive) :
    G.indepNum * G.cliqueNum ≤ Fintype.card V := by
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨t, ht⟩ := G.exists_isNClique_cliqueNum
  rw [← hs.card_eq, ← ht.card_eq, ← Nat.card_eq_fintype_card]
  exact hG.card_mul_card_le hs.isIndepSet ht.isClique

end SimpleGraph
