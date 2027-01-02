/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Represents

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Component counts, graph isomorphisms and isolated vertices

Mathlib's `SimpleGraph.oddComponents` is the set of connected components of odd size. An
isomorphism of graphs matches up their connected components together with their supports, so it
preserves the number of odd components. This is how a count of odd components, such as the one in
Tutte's condition, is transported between a graph built by deleting vertices and an isomorphic
copy of it.

An isolated vertex is a component of its own, of size one. So when a graph is embedded into
another one whose only vertex outside the image is isolated, the larger graph has exactly one
more odd component. This compares the odd components left by deleting a set of vertices with
those left when one of the deleted vertices is put back without its edges.

The component of a vertex has at least two vertices exactly when the vertex is not isolated, so the
components of a finite graph are the nontrivial ones together with the isolated vertices.

Vertices in different components are not adjacent, so one vertex from each component, chosen
through any given vertex, forms an independent set. A bound on the size of independent sets, or a
description of the largest ones, therefore controls the number of components, for instance of the
graph left by deleting a set of vertices.

Each component is at least as large as the closed neighbourhood of any of its vertices, so large
degrees leave room for few components. This is stated for a family `u : ι → V` of vertices that may
repeat, such as a random sample, with each vertex counted as often as it occurs.

If deleting a finite set `S` of vertices disconnects a finite graph, then the smaller side of the
separation has at most half of the remaining vertices, and its neighbours lie in it or in `S`.

## Main results

* `SimpleGraph.ncard_oddComponents_bot`: an edgeless graph has as many odd components as vertices.
* `SimpleGraph.Iso.ncard_oddComponents_eq`: isomorphic graphs have the same number of odd
  components.
* `SimpleGraph.Embedding.encard_oddComponents_add_one_eq`: adding an isolated vertex adds one odd
  component.
* `SimpleGraph.natCard_connectedComponent_add_ncard_support`: the components number the nontrivial
  ones plus the vertices outside the support.
* `SimpleGraph.exists_isIndepSet_mem_represents`: every vertex lies in an independent set with
  exactly one vertex in each component.
* `SimpleGraph.natCard_connectedComponent_le_of_forall_card_lt`: if more than one in `m + 1` of the
  members of a family covering the vertices are equal or adjacent to any given member, then there
  are at most `m` components.
* `SimpleGraph.exists_two_mul_card_add_card_le_of_not_preconnected_induce_compl`: the smaller side
  of a separation by a finite set of vertices.
-/

public section

open Set

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}

/-- Every vertex of an edgeless graph is an odd component, so there are as many odd components as
vertices. -/
@[simp]
theorem ncard_oddComponents_bot : (⊥ : SimpleGraph V).oddComponents.ncard = Nat.card V := by
  have hsupp (v : V) : ((⊥ : SimpleGraph V).connectedComponentMk v).supp = {v} := by
    ext w
    simp [ConnectedComponent.eq]
  have huniv : (⊥ : SimpleGraph V).oddComponents = univ :=
    eq_univ_of_forall fun c ↦ c.ind fun v ↦ by simp [hsupp]
  rw [huniv, ncard_univ, natCard_connectedComponent_bot]

/-- Isomorphic graphs have the same number of odd components. -/
theorem Iso.ncard_oddComponents_eq (φ : G ≃g G') :
    G.oddComponents.ncard = G'.oddComponents.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine Nat.card_congr (φ.connectedComponentEquiv.subtypeEquiv fun C ↦ ?_)
  simp only [oddComponents, mem_ofPred_eq, ← Nat.card_coe_set_eq,
    Nat.card_congr (ConnectedComponent.isoEquivSupp φ C)]

/-- If a graph embedding `f : G ↪g G'` misses only the vertex `w`, and `w` is isolated in `G'`,
then every vertex of `G'` reachable from `f v` is the image of a vertex reachable from `v`. -/
private lemma Embedding.exists_reachable_of_reachable (f : G ↪g G') {w : W}
    (hw : ∀ x, ¬G'.Adj w x) (hf : ∀ x, x ∈ range f ↔ x ≠ w) {v : V} {x : W}
    (h : G'.Reachable (f v) x) : ∃ y, G.Reachable v y ∧ f y = x := by
  classical
  -- `g` remembers, for each vertex of `G'` other than `w`, the component of `G` it comes from.
  -- It is constant along the edges of `G'`, none of which meets `w`.
  let g : W → Option G.ConnectedComponent :=
    fun x ↦ (Function.partialInv f x).map G.connectedComponentMk
  have hg (v : V) : g (f v) = some (G.connectedComponentMk v) := by
    simp [g, Function.partialInv_left f.injective]
  have hgx := h.apply_eq_apply (f := g) fun x y hxy ↦ by
    obtain ⟨v, rfl⟩ := (hf x).2 fun h ↦ hw y (h ▸ hxy)
    obtain ⟨v', rfl⟩ := (hf y).2 fun h ↦ hw _ (h ▸ hxy.symm)
    rw [hg, hg, ConnectedComponent.connectedComponentMk_eq_of_adj (f.map_adj_iff.mp hxy)]
  obtain ⟨y, rfl⟩ := (hf x).2 fun hxw ↦ not_reachable_of_neighborSet_right_eq_empty
    ((hf _).1 ⟨v, rfl⟩) (eq_empty_of_forall_notMem hw) (hxw ▸ h)
  rw [hg, hg, Option.some_inj] at hgx
  exact ⟨y, ConnectedComponent.exact hgx, rfl⟩

/-- If a graph embedding `f : G ↪g G'` misses only the vertex `w`, and `w` is isolated in `G'`,
then `G'` has exactly one odd component more than `G`, namely the one with vertex set `{w}`. The
count is in `ℕ∞`, so no finiteness is needed. -/
theorem Embedding.encard_oddComponents_add_one_eq (f : G ↪g G') {w : W}
    (hw : ∀ x, ¬G'.Adj w x) (hf : ∀ x, x ∈ range f ↔ x ≠ w) :
    G.oddComponents.encard + 1 = G'.oddComponents.encard := by
  have hiso : G'.neighborSet w = ∅ := eq_empty_of_forall_notMem hw
  have hmk (v : V) : G'.connectedComponentMk (f v) = (G.connectedComponentMk v).map f.toHom :=
    (ConnectedComponent.map_mk f.toHom v).symm
  have hne (v : V) : (G.connectedComponentMk v).map f.toHom ≠ G'.connectedComponentMk w := by
    rw [← hmk]
    exact fun h ↦ not_reachable_of_neighborSet_right_eq_empty ((hf _).1 ⟨v, rfl⟩) hiso
      (ConnectedComponent.exact h)
  -- The component of `f v` is the image of the component of `v`, and that of `w` is `{w}`.
  have hsupp (c : G.ConnectedComponent) : (c.map f.toHom).supp = f '' c.supp := by
    induction c using ConnectedComponent.ind with | h v =>
    ext x
    simp only [ConnectedComponent.mem_supp_iff, mem_image, ← hmk]
    refine ⟨fun h ↦ ?_, fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ?_⟩
    · obtain ⟨y, hy, rfl⟩ := f.exists_reachable_of_reachable hw hf (ConnectedComponent.exact h).symm
      exact ⟨y, (ConnectedComponent.sound hy).symm, rfl⟩
    · rw [hmk, hy, ← hmk]
  have hsuppw : (G'.connectedComponentMk w).supp = {w} := by
    ext x
    refine ⟨fun h ↦ ?_, fun h ↦ (mem_singleton_iff.mp h) ▸ rfl⟩
    by_contra hxw
    exact not_reachable_of_neighborSet_left_eq_empty (Ne.symm hxw) hiso
      (ConnectedComponent.exact h).symm
  have hinj : Function.Injective (ConnectedComponent.map f.toHom) := by
    intro c d hcd
    induction c using ConnectedComponent.ind with | h v =>
    induction d using ConnectedComponent.ind with | h v' =>
    rw [← hmk, ← hmk] at hcd
    obtain ⟨y, hy, hyv⟩ := f.exists_reachable_of_reachable hw hf (ConnectedComponent.exact hcd)
    obtain rfl := f.injective hyv
    exact ConnectedComponent.sound hy
  have hodd : G'.oddComponents =
      insert (G'.connectedComponentMk w) (ConnectedComponent.map f.toHom '' G.oddComponents) := by
    ext c
    induction c using ConnectedComponent.ind with | h x =>
    by_cases hxw : x = w
    · subst hxw
      simp [hsuppw]
    · obtain ⟨v, rfl⟩ := (hf x).2 hxw
      simp only [mem_insert_iff, hmk, hne, false_or, mem_image, hinj.eq_iff, exists_eq_right,
        mem_ofPred_eq, hsupp, ncard_image_of_injective _ f.injective]
  rw [hodd, encard_insert_of_notMem, hinj.encard_image]
  rintro ⟨c, -, hc⟩
  induction c using ConnectedComponent.ind with | h v =>
  exact hne v hc

/-! ### Nontrivial components and isolated vertices -/

/-- In a finite graph the connected components are the nontrivial ones, with at least two
vertices, together with one for each vertex outside the support. -/
theorem natCard_connectedComponent_add_ncard_support [Finite V] (G : SimpleGraph V) :
    Nat.card G.ConnectedComponent + G.support.ncard =
      Nat.card {C : G.ConnectedComponent // C.supp.Nontrivial} + Nat.card V := by
  have hiso : Nat.card {C : G.ConnectedComponent // ¬ C.supp.Nontrivial} = G.supportᶜ.ncard := by
    rw [← Nat.card_coe_set_eq]
    refine (Nat.card_congr (Equiv.ofBijective
      (fun v : (G.supportᶜ : Set V) ↦ ⟨G.connectedComponentMk v,
        mt nontrivial_supp_connectedComponentMk_iff.mp v.property⟩) ⟨fun v w h ↦ ?_, ?_⟩)).symm
    · have hv := not_nontrivial_iff.mp (mt nontrivial_supp_connectedComponentMk_iff.mp w.property)
      exact Subtype.ext (hv (congrArg Subtype.val h) rfl)
    · rintro ⟨C, hC⟩
      induction C using ConnectedComponent.ind with | h v =>
      exact ⟨⟨v, mt nontrivial_supp_connectedComponentMk_iff.mpr hC⟩, rfl⟩
  classical
  rw [← Nat.card_congr (Equiv.sumCompl fun C : G.ConnectedComponent ↦ C.supp.Nontrivial),
    Nat.card_sum, hiso, add_assoc, add_comm G.supportᶜ.ncard, ncard_add_ncard_compl]

/-! ### Independent sets of component representatives -/

/-- Every vertex `v` lies in an independent set with exactly one vertex in each connected
component. -/
theorem exists_isIndepSet_mem_represents (v : V) : ∃ s : Set V, v ∈ s ∧ G.IsIndepSet s ∧
    ConnectedComponent.Represents s (Set.univ : Set G.ConnectedComponent) := by
  classical
  -- represent the component of `v` by `v` and every other component by a chosen vertex
  let f (C : G.ConnectedComponent) : V := if C = G.connectedComponentMk v then v else C.out
  have hf (C : G.ConnectedComponent) : G.connectedComponentMk (f C) = C := by
    simp only [f]
    split_ifs with h
    · exact h.symm
    · exact C.out_eq
  refine ⟨Set.range f, ⟨G.connectedComponentMk v, by simp [f]⟩, ?_,
    fun _ _ ↦ Set.mem_univ _, ?_, fun C _ ↦ ⟨f C, Set.mem_range_self C, hf C⟩⟩
  · rintro _ ⟨C, rfl⟩ _ ⟨D, rfl⟩ hne hadj
    exact hne (congrArg f ((hf C).symm.trans
      ((ConnectedComponent.connectedComponentMk_eq_of_adj hadj).trans (hf D))))
  · rintro _ ⟨C, rfl⟩ _ ⟨D, rfl⟩ h
    rw [hf, hf] at h
    rw [h]

/-! ### Few components from large degrees -/

open Finset in
/-- Let the family `u` cover the vertices of `G`, possibly with repetitions. If, for every index
`i`, the indices `j` for which `u j` is equal or adjacent to `u i` make up more than one part in
`m + 1` of all indices, then `G` has at most `m` connected components. -/
theorem natCard_connectedComponent_le_of_forall_card_lt {ι : Type*} [Fintype ι] [DecidableEq V]
    [DecidableRel G.Adj] {u : ι → V} (hu : Function.Surjective u) {m : ℕ}
    (h : ∀ i, Fintype.card ι < (m + 1) * #{j | u j = u i ∨ G.Adj (u i) (u j)}) :
    Nat.card G.ConnectedComponent ≤ m := by
  classical
  have := Finite.of_surjective u hu
  have := Fintype.ofFinite G.ConnectedComponent
  have hsum : ∑ C : G.ConnectedComponent, #{j | G.connectedComponentMk (u j) = C} =
      Fintype.card ι := (card_eq_sum_card_fiberwise (by simp)).symm
  have hC (C : G.ConnectedComponent) :
      Fintype.card ι + 1 ≤ (m + 1) * #{j | G.connectedComponentMk (u j) = C} := by
    induction C using ConnectedComponent.ind with | h v =>
    obtain ⟨i, rfl⟩ := hu v
    refine (h i).trans_le (Nat.mul_le_mul_left _ (card_le_card fun j hj ↦ ?_))
    rw [mem_filter_univ] at hj ⊢
    obtain hj | hj := hj
    · rw [hj]
    · exact (ConnectedComponent.connectedComponentMk_eq_of_adj hj).symm
  rw [Nat.card_eq_fintype_card]
  by_contra! hm
  have h1 := card_nsmul_le_sum univ _ _ fun C _ ↦ hC C
  rw [← mul_sum, hsum, smul_eq_mul, card_univ] at h1
  have h2 := Nat.mul_le_mul_right (Fintype.card ι + 1) hm
  lia

/-! ### The smaller side of a separation -/

open Finset in
/-- If deleting `S` disconnects a finite graph, then some nonempty set `A` of at most half of the
remaining vertices is disjoint from `S` and has no neighbours outside `A ∪ S`. -/
theorem exists_two_mul_card_add_card_le_of_not_preconnected_induce_compl [Fintype V] {S : Finset V}
    (hS : ¬(G.induce (S : Set V)ᶜ).Preconnected) :
    ∃ A : Finset V, A.Nonempty ∧ Disjoint A S ∧ 2 * #A + #S ≤ Fintype.card V ∧
      ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A ∨ y ∈ S := by
  classical
  obtain ⟨L, R, hL, hR, hLR, hc⟩ := not_preconnected_induce_iff_exists_split.mp hS
  lift L to Finset V using Set.toFinite L
  lift R to Finset V using Set.toFinite R
  rw [← coe_compl, ← coe_union, coe_inj] at hLR
  have hcard : #L + #R + #S = Fintype.card V := by
    rw [← card_union_of_disjoint (disjoint_coe.mp hc.disjoint), ← hLR, card_compl_add_card]
  have hmem (y : V) : y ∉ S ↔ y ∈ L ∨ y ∈ R := by rw [← Finset.mem_compl, hLR, Finset.mem_union]
  -- either side is separated from the rest, so the smaller one will do
  have key {A B : Finset V} (hA : (A : Set V).Nonempty) (hle : #A ≤ #B)
      (hcard : #A + #B + #S = Fintype.card V) (hmem : ∀ y, y ∉ S ↔ y ∈ A ∨ y ∈ B)
      (hc : Gᶜ.IsCompleteBetween (A : Set V) B) :
      ∃ A : Finset V, A.Nonempty ∧ Disjoint A S ∧ 2 * #A + #S ≤ Fintype.card V ∧
        ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A ∨ y ∈ S := by
    refine ⟨A, by simpa using hA, Finset.disjoint_left.mpr fun y hy ↦ (hmem y).mpr (.inl hy),
      by lia, fun x hx y hxy ↦ ?_⟩
    have hy : y ∉ B := fun hy ↦ ((compl_adj ..).mp (hc (mem_coe.mpr hx) (mem_coe.mpr hy))).2 hxy
    have := hmem y
    tauto
  obtain h | h := le_total #L #R
  · exact key hL h hcard hmem hc
  · exact key hR h (by lia) (fun y ↦ by rw [hmem, or_comm]) hc.symm

end SimpleGraph
