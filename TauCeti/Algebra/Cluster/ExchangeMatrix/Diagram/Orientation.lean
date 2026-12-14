/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.Bipartite
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Diagram.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import TauCeti.Algebra.Cluster.ExchangeMatrix.Diagram.Support
import TauCeti.Algebra.Cluster.ExchangeMatrix.RankTwo.Basic
import TauCeti.Data.Fin.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Chordless cycles and orientations of acyclic exchange diagrams

This module develops two structural results for weighted exchange diagrams and skew-symmetrizable
integer matrices from §§7 and 9 of Fomin–Zelevinsky II:

* **Proposition 9.7 (cyclic orientation)**
  (`TauCeti.ExchangeDiagram.IsTwoFinite.isChordlessCycle_oriented`): in a 2-finite exchange
  diagram, every chordless cycle whose edges have weight at least `1` is coherently oriented.
* **Forest corollary of Proposition 9.2**
  (`TauCeti.ExchangeDiagram.exists_isSourceOrSinkWord_mutationWord_eq_of_isAcyclic`): on a finite
  acyclic exchange diagram, any two orientations with the same edge weights are connected by a
  sequence of source/sink mutations.

As a consequence, on a finite index type, any two skew-symmetrizable integer matrices sharing an
acyclic (or finite-type) Cartan companion are connected by a source/sink mutation sequence, and
each is connected by a source/sink mutation sequence to a bipartite exchange matrix with the same
Cartan companion.

## Main definitions

* `TauCeti.ExchangeDiagram.IsChordlessCycle`: an embedded cycle without chords in `Γ.graph`.
* `TauCeti.ExchangeDiagram.AllChordlessCyclesOriented`:
  all chordless cycles are coherently oriented.
* `TauCeti.ExchangeDiagram.reorientEdge`: orient a single edge in a prescribed direction without
  changing any edge weight.

## Main results

* `TauCeti.ExchangeDiagram.isChordlessCycle_iff_exists_embedding_cycleGraph`: equivalence between
  `IsChordlessCycle` and induced graph embeddings of `SimpleGraph.cycleGraph m`.
* `TauCeti.ExchangeDiagram.IsTwoFinite.isChordlessCycle_oriented`: chordless cycles in 2-finite
  diagrams with cycle-edge weights at least `1` are coherently oriented.
* `Matrix.IsSkewSymmetrizer.isChordlessCycle_oriented_of_isTwoFinite`: integer-matrix version.
* `TauCeti.ExchangeDiagram.exists_isSourceOrSinkWord_mutationWord_eq_of_isAcyclic`: all
  orientations of a finite acyclic diagram are source/sink-mutation equivalent.
* `Matrix.IsSkewSymmetrizer.diagram_graph`: the underlying graph of `h.diagram` is
  `diagramGraph B.cartanCompanion`.
* `Matrix.IsSkewSymmetrizer.exists_matrixMutationWord_eq_of_isAcyclic` and
  `Matrix.IsSkewSymmetrizer.exists_matrixMutationWord_eq_of_isFiniteType`: source/sink matrix
  equivalence on a finite index type.
* `Matrix.IsSkewSymmetrizer.exists_matrixMutationWord_isBipartite_of_isAcyclic` and
  `Matrix.IsSkewSymmetrizer.exists_matrixMutationWord_isBipartite_of_isFiniteType`: on a finite
  index type, every matrix with an acyclic or finite-type Cartan companion is connected by a
  source/sink mutation sequence to a bipartite matrix.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Inventiones Mathematicae 154 (2003), §§7 and 9.
-/

public section

open Matrix

namespace TauCeti.ExchangeDiagram

/-! ### Chordless cycles in 2-finite diagrams (FZ II, Proposition 9.7) -/

section ChordlessCycles

variable {K L : Type*}

/-- An embedded cycle `v : Fin m → K` (`3 ≤ m`) without chords in `Γ.graph`. -/
structure IsChordlessCycle (Γ : ExchangeDiagram K) {m : ℕ} [NeZero m] (v : Fin m → K) : Prop where
  /-- The cycle has length at least `3`. -/
  three_le : 3 ≤ m
  /-- The vertices along the cycle are pairwise distinct. -/
  injective : Function.Injective v
  /-- Edges between cycle vertices connect precisely consecutive indices modulo `m`. -/
  adj_iff : ∀ a b : Fin m, Γ.graph.Adj (v a) (v b) ↔ b = a + 1 ∨ a = b + 1

/-- Characterization of `IsChordlessCycle` in terms of length, injectivity, and adjacency. -/
theorem isChordlessCycle_iff {Γ : ExchangeDiagram K} {m : ℕ} [NeZero m] {v : Fin m → K} :
    Γ.IsChordlessCycle v ↔
      3 ≤ m ∧ Function.Injective v ∧
        ∀ a b : Fin m, Γ.graph.Adj (v a) (v b) ↔ b = a + 1 ∨ a = b + 1 :=
  ⟨fun hv ↦ ⟨hv.three_le, hv.injective, hv.adj_iff⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Reversing all directed edges preserves chordless cycles. -/
@[simp]
theorem isChordlessCycle_neg_iff (Γ : ExchangeDiagram K) {m : ℕ} [NeZero m] (v : Fin m → K) :
    (-Γ).IsChordlessCycle v ↔ Γ.IsChordlessCycle v := by
  simp only [isChordlessCycle_iff, neg_graph]

/-- Every chordless cycle of `Γ` is coherently oriented. -/
def AllChordlessCyclesOriented {K : Type*} (Γ : ExchangeDiagram K) : Prop :=
  ∀ {m : ℕ} [NeZero m] {v : Fin m → K}, Γ.IsChordlessCycle v →
    (∀ a : Fin m, Γ.edge (v a) (v (a + 1))) ∨ (∀ a : Fin m, Γ.edge (v (a + 1)) (v a))

/-- A diagram is coherently oriented on each chordless cycle when all its edges follow one
of the two cyclic directions. -/
theorem allChordlessCyclesOriented_def {K : Type*} (Γ : ExchangeDiagram K) :
    Γ.AllChordlessCyclesOriented ↔
      ∀ {m : ℕ} [NeZero m] {v : Fin m → K}, Γ.IsChordlessCycle v →
        (∀ a : Fin m, Γ.edge (v a) (v (a + 1))) ∨ (∀ a : Fin m, Γ.edge (v (a + 1)) (v a)) :=
  Iff.rfl

/-- Reversing every edge preserves coherent orientation on all chordless cycles. -/
@[simp]
theorem allChordlessCyclesOriented_neg_iff {K : Type*} (Γ : ExchangeDiagram K) :
    (-Γ).AllChordlessCyclesOriented ↔ Γ.AllChordlessCyclesOriented := by
  constructor
  · intro h m _ v hv
    simpa [or_comm] using h ((isChordlessCycle_neg_iff Γ v).mpr hv)
  · intro h m _ v hv
    simpa [or_comm] using h ((isChordlessCycle_neg_iff Γ v).mp hv)

/-- Rotating the starting vertex preserves coherent orientation in either cyclic direction. -/
theorem oriented_rotate_iff (Γ : ExchangeDiagram K) {m : ℕ} [NeZero m]
    (v : Fin m → K) (r : Fin m) :
    ((∀ a : Fin m, Γ.edge ((v ∘ Equiv.addLeft r) a) ((v ∘ Equiv.addLeft r) (a + 1))) ∨
      (∀ a : Fin m, Γ.edge ((v ∘ Equiv.addLeft r) (a + 1)) ((v ∘ Equiv.addLeft r) a))) ↔
      (∀ a : Fin m, Γ.edge (v a) (v (a + 1))) ∨ (∀ a : Fin m, Γ.edge (v (a + 1)) (v a)) := by
  have rotate (R : K → K → Prop) :
      (∀ a : Fin m, R ((v ∘ Equiv.addLeft r) a) ((v ∘ Equiv.addLeft r) (a + 1))) ↔
        ∀ a : Fin m, R (v a) (v (a + 1)) := by
    simpa only [Function.comp_apply, Equiv.coe_addLeft, ← add_assoc] using
      ((Equiv.addLeft r).surjective.forall (p := fun a ↦ R (v a) (v (a + 1)))).symm
  exact (rotate Γ.edge).or (rotate (fun x y ↦ Γ.edge y x))

/-- A family `v : Fin m → K` is a chordless cycle in `Γ` if and only if `3 ≤ m` and `v` is the
underlying map of an induced graph embedding `SimpleGraph.cycleGraph m ↪g Γ.graph`. -/
theorem isChordlessCycle_iff_exists_embedding_cycleGraph {Γ : ExchangeDiagram K} {m : ℕ}
    [NeZero m] {v : Fin m → K} :
    Γ.IsChordlessCycle v ↔
      3 ≤ m ∧ ∃ e : SimpleGraph.cycleGraph m ↪g Γ.graph, ⇑e = v := by
  constructor
  · intro hv
    have hm := hv.three_le
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    refine ⟨hm, ⟨⟨v, hv.injective⟩, fun {a b} ↦ ?_⟩, rfl⟩
    simp only [Function.Embedding.coeFn_mk, hv.adj_iff, SimpleGraph.cycleGraph_adj,
      sub_eq_iff_eq_add, add_comm 1 b, add_comm 1 a, or_comm]
  · rintro ⟨hm, e, rfl⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    refine ⟨hm, e.injective, fun a b ↦ ?_⟩
    rw [e.map_rel_iff, SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add, sub_eq_iff_eq_add,
      add_comm 1 b, add_comm 1 a, or_comm]

/-- An acyclic exchange diagram vacuously has all chordless cycles oriented. -/
theorem AllChordlessCyclesOriented.of_isAcyclic {K : Type*} {Γ : ExchangeDiagram K}
    (hacyc : Γ.graph.IsAcyclic) : Γ.AllChordlessCyclesOriented := by
  intro m _ v hv
  obtain ⟨hm, e, -⟩ := (isChordlessCycle_iff_exists_embedding_cycleGraph).mp hv
  exact False.elim
    ((SimpleGraph.isAcyclic_iff_free_cycleGraph.mp hacyc) m hm ⟨⟨e.toHom, e.injective⟩⟩)

namespace IsChordlessCycle

theorem rotate {Γ : ExchangeDiagram K} {m : ℕ} [NeZero m] {v : Fin m → K}
    (hv : Γ.IsChordlessCycle v) (r : Fin m) :
    Γ.IsChordlessCycle (v ∘ Equiv.addLeft r) := by
  refine ⟨hv.three_le, hv.injective.comp (Equiv.addLeft r).injective, fun a b ↦ ?_⟩
  simp only [Function.comp_apply, Equiv.coe_addLeft, hv.adj_iff]
  constructor
  · rintro (h | h)
    · left; rw [add_assoc] at h; exact add_left_cancel h
    · right; rw [add_assoc] at h; exact add_left_cancel h
  · rintro (rfl | rfl)
    · left; exact (add_assoc _ _ _).symm
    · right; exact (add_assoc _ _ _).symm

/-- Consecutive vertices along a chordless cycle are adjacent in `Γ.graph`. -/
theorem adj_succ {Γ : ExchangeDiagram K} {m : ℕ} [NeZero m] {v : Fin m → K}
    (hv : Γ.IsChordlessCycle v) (a : Fin m) : Γ.graph.Adj (v a) (v (a + 1)) :=
  (hv.adj_iff a (a + 1)).mpr (Or.inl rfl)

/-- Every consecutive pair along a chordless cycle carries a directed edge in one direction. -/
theorem edge_or_edge_succ {Γ : ExchangeDiagram K} {m : ℕ} [NeZero m] {v : Fin m → K}
    (hv : Γ.IsChordlessCycle v) (a : Fin m) :
    Γ.edge (v a) (v (a + 1)) ∨ Γ.edge (v (a + 1)) (v a) :=
  (Γ.graph_adj_iff_edge_or_edge _ _).mp (hv.adj_succ a)

/-- Nonconsecutive vertices of a chordless cycle have zero entry between them. -/
theorem entry_eq_zero_of_not_consecutive {Γ : ExchangeDiagram K} {m : ℕ} [NeZero m]
    {v : Fin m → K} (hv : Γ.IsChordlessCycle v) {a b : Fin m} (h1 : b ≠ a + 1) (h2 : a ≠ b + 1) :
    Γ.entry (v a) (v b) = 0 := by
  have hnot : ¬Γ.graph.Adj (v a) (v b) := by
    rw [hv.adj_iff]
    rintro (h | h) <;> contradiction
  exact not_ne_iff.mp ((Γ.graph_adj _ _).not.mp hnot)

/-- The entry from a vertex off the two cyclic neighbors of the first vertex to the first
vertex is zero. -/
theorem entry_to_first_eq_zero_of_ne_one_of_ne_last {Γ : ExchangeDiagram K} {m : ℕ}
    {v : Fin (m + 1) → K} (hv : Γ.IsChordlessCycle v) {c : Fin (m + 1)}
    (hc1 : c ≠ 1) (hcl : c ≠ Fin.last m) : Γ.entry (v c) (v 0) = 0 :=
  hv.entry_eq_zero_of_not_consecutive
    (fun h ↦ hcl (add_right_cancel (by rw [Fin.last_add_one]; exact h.symm)))
    (fun h ↦ hc1 (by simpa using h))

variable [DecidableEq K]

/-- Mutating at the first vertex of a chordless cycle leaves the entries between surviving
vertices unchanged except for the pair of its two cyclic neighbors. -/
theorem mutation_entry_succ_eq_of_not_bridge {Γ : ExchangeDiagram K} {m : ℕ} [NeZero m]
    {v : Fin (m + 1) → K} (hv : Γ.IsChordlessCycle v) {a b : Fin m}
    (hbridge : ¬((a + 1 = 0 ∧ b = 0) ∨ (b + 1 = 0 ∧ a = 0))) :
    (Γ.mutation (v 0)).entry (v a.succ) (v b.succ) = Γ.entry (v a.succ) (v b.succ) := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  refine Γ.mutation_entry_of_eq_zero (hv.injective.ne (Fin.succ_ne_zero a))
    (hv.injective.ne (Fin.succ_ne_zero b)) ?_
  by_cases ha1 : a.succ = 1
  · have ha0 : a = 0 := Fin.succ_eq_one_iff.mp ha1
    have hb1 : b.succ ≠ 1 := fun h ↦ hab (Fin.succ_injective _ (ha1.trans h.symm))
    have hbl : b.succ ≠ Fin.last m := fun h ↦
      hbridge (Or.inr ⟨Fin.succ_eq_last_iff_add_one_eq_zero.mp h, ha0⟩)
    exact Or.inr
      ((Γ.entry_eq_zero_iff _ _).mp (hv.entry_to_first_eq_zero_of_ne_one_of_ne_last hb1 hbl))
  · by_cases hal : a.succ = Fin.last m
    · have ha0 : a + 1 = 0 := Fin.succ_eq_last_iff_add_one_eq_zero.mp hal
      have hb1 : b.succ ≠ 1 := fun h ↦ hbridge (Or.inl ⟨ha0, Fin.succ_eq_one_iff.mp h⟩)
      have hbl : b.succ ≠ Fin.last m := fun h ↦ hab (Fin.succ_injective _ (hal.trans h.symm))
      exact Or.inr
        ((Γ.entry_eq_zero_iff _ _).mp (hv.entry_to_first_eq_zero_of_ne_one_of_ne_last hb1 hbl))
    · exact Or.inl (hv.entry_to_first_eq_zero_of_ne_one_of_ne_last ha1 hal)

private theorem contract_cycle_entry_succ {Γ : ExchangeDiagram K} {m : ℕ} [NeZero m]
    {v : Fin (m + 1) → K} (hv : Γ.IsChordlessCycle v) (hm : 3 ≤ m) (h01 : Γ.edge (v 0) (v 1))
    (hl0 : Γ.edge (v (Fin.last m)) (v 0)) {a b : Fin m} (hb : b = a + 1) :
    (a + 1 ≠ 0 →
      (Γ.mutation (v 0)).entry (v a.succ) (v b.succ) = Γ.entry (v a.succ) (v b.succ)) ∧
    (a + 1 = 0 → (Γ.mutation (v 0)).entry (v a.succ) (v b.succ) =
      Γ.entry (v (Fin.last m)) (v 0) * Γ.entry (v 0) (v 1)) := by
  -- Split on whether the edge `(a.succ, b.succ)` bridges the contracted vertex `v 0`.
  refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
  · apply hv.mutation_entry_succ_eq_of_not_bridge
    rintro (⟨h, _⟩ | ⟨h, rfl⟩)
    · exact ha h
    · exact add_one_add_one_ne_self hm 0 (hb ▸ h)
  · have hal : (a.succ : Fin (m + 1)) = Fin.last m := Fin.succ_eq_last_iff_add_one_eq_zero.mpr ha
    have hb1 : (b.succ : Fin (m + 1)) = 1 := by rw [hb, ha, Fin.succ_zero_eq_one']
    rw [hal, hb1]
    have h0' := hv.entry_eq_zero_of_not_consecutive (a := Fin.last m) (b := 1)
      (by rw [Fin.last_add_one]; simp)
      (fun h ↦ by
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
        have hne1 : (1 : Fin (k + 3 + 1)) ≠ Fin.last (k + 3) := by
          simp [Fin.ext_iff]
        simp only [Fin.ext_iff, Fin.val_last, Fin.val_add_one, hne1, ite_false, Fin.val_one] at h
        omega)
    rw [Γ.mutation_entry_of_edge_edge hl0 h01, h0', zero_add]

private theorem contract_cycle_entry_eq_zero_of_not_consecutive {Γ : ExchangeDiagram K} {m : ℕ}
    [NeZero m] {v : Fin (m + 1) → K} (hv : Γ.IsChordlessCycle v) {a b : Fin m}
    (hb : b ≠ a + 1) (ha : a ≠ b + 1) :
    (Γ.mutation (v 0)).entry (v a.succ) (v b.succ) = 0 := by
  have not_succ_eq (x y : Fin m) (hxy : y ≠ x + 1) : (y.succ : Fin (m + 1)) ≠ x.succ + 1 := by
    intro h
    by_cases hx0 : x + 1 = 0
    · rw [Fin.succ_eq_last_iff_add_one_eq_zero.mpr hx0, Fin.last_add_one] at h
      exact Fin.succ_ne_zero y h
    · rw [← Fin.succ_add_one_of_add_one_ne_zero hx0] at h
      exact hxy (Fin.succ_injective _ h)
  have hzero : Γ.entry (v a.succ) (v b.succ) = 0 :=
    hv.entry_eq_zero_of_not_consecutive (not_succ_eq a b hb) (not_succ_eq b a ha)
  rw [hv.mutation_entry_succ_eq_of_not_bridge, hzero]
  rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
  · exact hb h.symm
  · exact ha h.symm

end IsChordlessCycle

variable [DecidableEq K]

private theorem isChordlessCycle_oriented_three {Γ : ExchangeDiagram K} (hΓ : Γ.IsTwoFinite)
    (h1 : ∀ i j, Γ.graph.Adj i j → 1 ≤ Γ.weight i j) {v : Fin 3 → K}
    (hv : Γ.IsChordlessCycle v) :
    (∀ a : Fin 3, Γ.edge (v a) (v (a + 1))) ∨ (∀ a : Fin 3, Γ.edge (v (a + 1)) (v a)) := by
  have adj_w (a : Fin 3) : 1 ≤ Γ.weight (v a) (v (a + 1)) := h1 _ _ (hv.adj_succ a)
  rcases hv.edge_or_edge_succ 0 with h01 | h10 <;>
    rcases hv.edge_or_edge_succ 1 with h12 | h21 <;>
    rcases hv.edge_or_edge_succ 2 with h20 | h02
  · left; intro a; fin_cases a <;> assumption
  · exact False.elim (hΓ.not_nonoriented_triangle h01 h12 h02 (adj_w 0) (adj_w 1)
      (by simpa [weight_symm] using adj_w 2))
  · exact False.elim (hΓ.not_nonoriented_triangle h20 h01 h21 (adj_w 2) (adj_w 0)
      (by simpa [weight_symm] using adj_w 1))
  · exact False.elim (hΓ.not_nonoriented_triangle h02 h21 h01
      (by simpa [weight_symm] using adj_w 2) (by simpa [weight_symm] using adj_w 1) (adj_w 0))
  · exact False.elim (hΓ.not_nonoriented_triangle h12 h20 h10 (adj_w 1) (adj_w 2)
      (by simpa [weight_symm] using adj_w 0))
  · exact False.elim (hΓ.not_nonoriented_triangle h10 h02 h12
      (by simpa [weight_symm] using adj_w 0) (by simpa [weight_symm] using adj_w 2) (adj_w 1))
  · exact False.elim (hΓ.not_nonoriented_triangle h21 h10 h20
      (by simpa [weight_symm] using adj_w 1) (by simpa [weight_symm] using adj_w 0) (adj_w 2))
  · right; intro a; fin_cases a <;> assumption

omit [DecidableEq K] in
private theorem one_le_entry_of_edge_of_weight {Γ : ExchangeDiagram K}
    (h1 : ∀ i j, Γ.graph.Adj i j → 1 ≤ Γ.weight i j) {i j : K} (h : Γ.edge i j) :
    1 ≤ Γ.entry i j :=
  Γ.one_le_entry_of_edge h (h1 _ _ ((Γ.graph_adj_iff_edge_or_edge _ _).mpr (Or.inl h)))

private theorem contract_cycle_entry_ge_one_of_add_one_eq_zero {Γ : ExchangeDiagram K}
    (h1 : ∀ i j, Γ.graph.Adj i j → 1 ≤ Γ.weight i j) {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {v : Fin (m + 1) → K} (hv : Γ.IsChordlessCycle v)
    (h01 : Γ.edge (v 0) (v 1)) (hl0 : Γ.edge (v (Fin.last m)) (v 0))
    {a : Fin m} (ha : a + 1 = 0) :
    1 ≤ ((Γ.mutation (v 0)).subdiagram (v ∘ Fin.succ)).entry a (a + 1) := by
  have hc := IsChordlessCycle.contract_cycle_entry_succ hv hm h01 hl0 (a := a) (b := a + 1) rfl
  have hw1 := one_le_entry_of_edge_of_weight h1 hl0
  have hw2 := one_le_entry_of_edge_of_weight h1 h01
  rw [subdiagram_entry, Function.comp_apply, Function.comp_apply, hc.2 ha]
  exact one_le_mul_of_one_le_of_one_le hw1 hw2

private theorem contract_cycle_succ_ge_one {Γ : ExchangeDiagram K}
    (h1 : ∀ i j, Γ.graph.Adj i j → 1 ≤ Γ.weight i j) {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {v : Fin (m + 1) → K} (hv : Γ.IsChordlessCycle v)
    (h01 : Γ.edge (v 0) (v 1)) (hl0 : Γ.edge (v (Fin.last m)) (v 0)) (a : Fin m) :
    1 ≤ ((Γ.mutation (v 0)).subdiagram (v ∘ Fin.succ)).weight a (a + 1) := by
  have hc := IsChordlessCycle.contract_cycle_entry_succ hv hm h01 hl0 (a := a) (b := a + 1) rfl
  by_cases ha : a + 1 = 0
  · rw [weight_def]
    exact one_le_pow₀ (contract_cycle_entry_ge_one_of_add_one_eq_zero h1 hm hv h01 hl0 ha)
  · rw [subdiagram_weight, weight_def, Function.comp_apply, Function.comp_apply, hc.1 ha,
      ← weight_def]
    have adj_orig : Γ.graph.Adj (v a.succ) (v (a + 1).succ) := by
      rw [Fin.succ_add_one_of_add_one_ne_zero ha]
      exact hv.adj_succ a.succ
    exact h1 _ _ adj_orig

private theorem contract_cycle_chordless {Γ : ExchangeDiagram K}
    (h1 : ∀ i j, Γ.graph.Adj i j → 1 ≤ Γ.weight i j) {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {v : Fin (m + 1) → K} (hv : Γ.IsChordlessCycle v)
    (h01 : Γ.edge (v 0) (v 1)) (hl0 : Γ.edge (v (Fin.last m)) (v 0)) :
    let Γ' := (Γ.mutation (v 0)).subdiagram (v ∘ Fin.succ)
    (∀ a b : Fin m, Γ'.graph.Adj a b → 1 ≤ Γ'.weight a b) ∧ Γ'.IsChordlessCycle id := by
  intro Γ'
  have hs : ∀ a : Fin m, 1 ≤ Γ'.weight a (a + 1) :=
    contract_cycle_succ_ge_one h1 hm hv h01 hl0
  have hzero_adj {a b : Fin m} (h1ab : b ≠ a + 1) (h2ab : a ≠ b + 1) : ¬Γ'.graph.Adj a b := by
    rw [graph_adj, subdiagram_entry, Function.comp_apply, Function.comp_apply,
      IsChordlessCycle.contract_cycle_entry_eq_zero_of_not_consecutive hv h1ab h2ab]
    exact not_ne_iff.mpr rfl
  refine ⟨fun a b hab ↦ ?_, hm, Function.injective_id, fun a b ↦ ⟨fun hab ↦ ?_, ?_⟩⟩
  · by_cases h1ab : b = a + 1
    · subst h1ab; exact hs a
    · by_cases h2ab : a = b + 1
      · subst h2ab; rw [weight_symm]; exact hs b
      · exact False.elim (hzero_adj h1ab h2ab hab)
  · by_contra! hne
    exact hzero_adj hne.1 hne.2 hab
  · rintro (rfl | rfl)
    · exact (Γ'.graph_adj_iff_weight_pos a (a + 1)).mpr (by linarith [hs a])
    · exact (Γ'.graph_adj_iff_weight_pos (b + 1) b).mpr (by rw [weight_symm]; linarith [hs b])

private theorem all_forward_edges_of_contracted_cycle_oriented {Γ : ExchangeDiagram K} {m : ℕ}
    [NeZero m] (hm : 3 ≤ m)
    (h1 : ∀ i j, Γ.graph.Adj i j → 1 ≤ Γ.weight i j) {u : Fin (m + 1) → K}
    (hu : Γ.IsChordlessCycle u) (h01 : Γ.edge (u 0) (u 1)) (hl0 : Γ.edge (u (Fin.last m)) (u 0))
    (ih : (∀ a : Fin m, ((Γ.mutation (u 0)).subdiagram (u ∘ Fin.succ)).edge a (a + 1)) ∨
      (∀ a : Fin m, ((Γ.mutation (u 0)).subdiagram (u ∘ Fin.succ)).edge (a + 1) a)) :
    ∀ c : Fin (m + 1), Γ.edge (u c) (u (c + 1)) := by
  let Γ' := (Γ.mutation (u 0)).subdiagram (u ∘ Fin.succ)
  have hforw : ∀ a : Fin m, Γ'.edge a (a + 1) := by
    let a0 : Fin m := -1
    have ha0 : a0 + 1 = 0 := by simp [a0]
    have he0 := contract_cycle_entry_ge_one_of_add_one_eq_zero h1 hm hu h01 hl0 ha0
    rcases ih with hfwd | hbwd
    · exact hfwd
    · exact False.elim (by linarith [(Γ'.edge_def _ _).mp (hbwd a0), Γ'.skew a0 (a0 + 1)])
  intro c
  rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨a, rfl⟩
  · simpa using h01
  · by_cases ha : a + 1 = 0
    · simpa [Fin.succ_eq_last_iff_add_one_eq_zero.mpr ha, Fin.last_add_one] using hl0
    · have hca := IsChordlessCycle.contract_cycle_entry_succ hu hm h01 hl0 (a := a) (b := a + 1) rfl
      have heq : Γ.entry (u a.succ) (u (a + 1).succ) = Γ'.entry a (a + 1) := by
        rw [subdiagram_entry]
        exact (hca.1 ha).symm
      rw [← Fin.succ_add_one_of_add_one_ne_zero ha, edge_def, heq]
      exact (Γ'.edge_def _ _).mp (hforw a)

omit [DecidableEq K] in
private theorem isSink_subdiagram_add_one {Γ : ExchangeDiagram K} {m : ℕ}
    {v : Fin (m + 4) → K} (hv : Γ.IsChordlessCycle v) {r : Fin (m + 4)}
    (hr1 : Γ.edge (v r) (v (r + 1))) (hr2 : Γ.edge (v (r + 2)) (v (r + 1))) :
    (Γ.subdiagram v).IsSink (r + 1) := by
  rw [isSink_iff_forall_not_edge]
  intro c hce
  rw [subdiagram_edge] at hce
  have hadj : Γ.graph.Adj (v (r + 1)) (v c) :=
    (Γ.graph_adj_iff_edge_or_edge _ _).mpr (Or.inl hce)
  rcases (hv.adj_iff (r + 1) c).mp hadj with rfl | hc
  · have hr12 : (r + 1) + 1 = r + 2 := by open Fin.CommRing in ring
    rw [hr12] at hce
    exact Γ.edge_asymm hr2 hce
  · have hcr : c = r := add_right_cancel hc.symm
    subst hcr; exact Γ.edge_asymm hr1 hce

private theorem not_forward_backward_forward_edges {K : Type} [DecidableEq K]
    {Γ : ExchangeDiagram K} {m : ℕ}
    (step : ∀ {D : ExchangeDiagram (Fin (m + 4))}, D.IsTwoFinite →
      (∀ i j, D.graph.Adj i j → 1 ≤ D.weight i j) → D.IsChordlessCycle id →
      (∃ r : Fin (m + 4), D.edge r (r + 1) ∧ D.edge (r + 1) (r + 2)) →
      ∀ a : Fin (m + 4), D.edge a (a + 1))
    (hΓ : Γ.IsTwoFinite) (h1 : ∀ i j, Γ.graph.Adj i j → 1 ≤ Γ.weight i j)
    {v : Fin (m + 4) → K} (hv : Γ.IsChordlessCycle v) {r : Fin (m + 4)}
    (hr1 : Γ.edge (v r) (v (r + 1))) (hr2 : Γ.edge (v (r + 2)) (v (r + 1)))
    (hr3 : Γ.edge (v (r + 2)) (v (r + 3))) : False := by
  have hr12 : (r + 1) + 1 = r + 2 := by open Fin.CommRing in ring
  have hr23 : (r + 1) + 2 = r + 3 := by open Fin.CommRing in ring
  have hsnk : (Γ.subdiagram v).IsSink (r + 1) := isSink_subdiagram_add_one hv hr1 hr2
  set D := (Γ.subdiagram v).mutation (r + 1) with hD
  have hD_graph : D.graph = (Γ.subdiagram v).graph :=
    (Γ.subdiagram v).mutation_graph_of_isSource_or_isSink (Or.inr hsnk)
  have hD1 : ∀ a b : Fin (m + 4), D.graph.Adj a b → 1 ≤ D.weight a b := fun a b hab ↦ by
    rw [hD, (Γ.subdiagram v).mutation_weight_of_isSource_or_isSink (Or.inr hsnk), subdiagram_weight]
    rw [hD_graph, subdiagram_graph] at hab
    exact h1 (v a) (v b) hab
  have hDc : D.IsChordlessCycle id :=
    ⟨hv.three_le, Function.injective_id, fun a b ↦ by
      rw [hD_graph, subdiagram_graph]; exact hv.adj_iff a b⟩
  have hD_entry (a b : Fin (m + 4)) : D.entry a b =
      if a = r + 1 ∨ b = r + 1 then -Γ.entry (v a) (v b) else Γ.entry (v a) (v b) := by
    rw [hD, (Γ.subdiagram v).mutation_entry_of_isSource_or_isSink (Or.inr hsnk), subdiagram_entry]
  have hD_thr : D.edge (r + 1) ((r + 1) + 1) ∧ D.edge ((r + 1) + 1) ((r + 1) + 2) := by
    refine ⟨?_, ?_⟩
    · rw [hr12, edge_def, hD_entry, ite_eq_left (Or.inl rfl), neg_pos]
      exact Γ.entry_neg_of_edge hr2
    · have hne : ¬((r + 1) + 1 = r + 1 ∨ (r + 1) + 2 = r + 1) := by
        rintro (h | h)
        · exact add_one_ne_self (by omega) (r + 1) h
        · exact add_one_add_one_ne_self (by omega) (r + 1)
            (calc (r + 1) + 1 + 1 = (r + 1) + 2 := by open Fin.CommRing in ring
              _ = r + 1 := h)
      rw [edge_def, hD_entry, ite_eq_right hne, hr12, hr23]
      exact (Γ.edge_def _ _).mp hr3
  have hD_fwd := step ((hΓ.subdiagram hv.injective).mutation (r + 1)) hD1 hDc ⟨r + 1, hD_thr⟩
  have hback : D.edge (r + 1) r := by
    rw [edge_def, hD_entry, ite_eq_left (Or.inl rfl), neg_pos]
    exact Γ.entry_neg_of_edge hr1
  exact D.edge_asymm (hD_fwd r) hback

private theorem all_forward_edges_of_two_consecutive_forward_edges {n : ℕ}
    (ih : ∀ {Γ : ExchangeDiagram (Fin (n + 3))}, Γ.IsTwoFinite →
      (∀ i j, Γ.graph.Adj i j → 1 ≤ Γ.weight i j) → Γ.IsChordlessCycle id →
      (∀ a : Fin (n + 3), Γ.edge a (a + 1)) ∨ (∀ a : Fin (n + 3), Γ.edge (a + 1) a))
    {L : Type} [DecidableEq L] {D : ExchangeDiagram L} (hD : D.IsTwoFinite)
    (hD1 : ∀ i j, D.graph.Adj i j → 1 ≤ D.weight i j) {u : Fin (n + 4) → L}
    (hu : D.IsChordlessCycle u) (hr : ∃ r : Fin (n + 4),
      D.edge (u r) (u (r + 1)) ∧ D.edge (u (r + 1)) (u (r + 2))) :
    ∀ a : Fin (n + 4), D.edge (u a) (u (a + 1)) := by
  have hm : 3 ≤ n + 3 := Nat.le_add_left 3 n
  obtain ⟨r, hru1, hru2⟩ := hr
  let u' := u ∘ Equiv.addLeft (r + 1)
  have hu' : D.IsChordlessCycle u' := hu.rotate (r + 1)
  have hl_idx : u' (Fin.last (n + 3)) = u r := congrArg u (by
    rw [Equiv.coe_addLeft]
    dsimp only
    rw [add_assoc, add_comm 1, Fin.last_add_one, add_zero])
  have h0_idx : u' 0 = u (r + 1) := congrArg u (by simp)
  have h1_idx : u' 1 = u (r + 2) := congrArg u (by
    rw [Equiv.coe_addLeft]
    open Fin.CommRing in ring)
  have hl0 : D.edge (u' (Fin.last (n + 3))) (u' 0) := by rw [hl_idx, h0_idx]; exact hru1
  have h01 : D.edge (u' 0) (u' 1) := by rw [h0_idx, h1_idx]; exact hru2
  have hsub := contract_cycle_chordless hD1 hm hu' h01 hl0
  have ih_res := ih
    ((hD.mutation (u' 0)).subdiagram (hu'.injective.comp (fun _ _ ↦ Fin.succ_inj.mp)))
    hsub.1 hsub.2
  intro a
  have ha0 : u' (a - (r + 1)) = u a := congrArg u (by simp [Equiv.addLeft])
  have ha1 : u' ((a - (r + 1)) + 1) = u (a + 1) := congrArg u (by
    simp only [Equiv.coe_addLeft, ← add_assoc, add_sub_cancel])
  rw [← ha0, ← ha1]
  exact all_forward_edges_of_contracted_cycle_oriented hm hD1 hu' h01 hl0 ih_res (a - (r + 1))

private theorem isChordlessCycle_oriented_fin :
    ∀ n {K : Type} [DecidableEq K] {Γ : ExchangeDiagram K},
      Γ.IsTwoFinite → (∀ i j, Γ.graph.Adj i j → 1 ≤ Γ.weight i j) →
      ∀ {v : Fin (n + 3) → K}, Γ.IsChordlessCycle v →
        (∀ a : Fin (n + 3), Γ.edge (v a) (v (a + 1))) ∨
          (∀ a : Fin (n + 3), Γ.edge (v (a + 1)) (v a))
  | 0, _, _, _, hΓ, h1, _, hv => isChordlessCycle_oriented_three hΓ h1 hv
  | n + 1, K, _, Γ, hΓ, h1, v, hv => by
    -- By induction: if two consecutive edges share a direction, contract their middle vertex;
    -- otherwise an alternating triple yields a contradiction by mutating the middle sink.
    have step := @all_forward_edges_of_two_consecutive_forward_edges n
      (fun {Γ'} hD' h1' hc' ↦ isChordlessCycle_oriented_fin (K := Fin (n + 3)) n hD' h1' hc')
    by_contra hnot
    rw [not_or] at hnot
    obtain ⟨hnfwd, hnbwd⟩ := hnot
    by_cases hthr : ∃ r : Fin (n + 4), Γ.edge (v r) (v (r + 1)) ∧ Γ.edge (v (r + 1)) (v (r + 2))
    · exact hnfwd (step hΓ h1 hv hthr)
    by_cases hthrb : ∃ r : Fin (n + 4), Γ.edge (v (r + 2)) (v (r + 1)) ∧ Γ.edge (v (r + 1)) (v r)
    · obtain ⟨r, h1r, h2r⟩ := hthrb
      have hres := step hΓ.neg (fun i j hij ↦ by simpa using h1 i j (by simpa using hij))
        ((isChordlessCycle_neg_iff Γ v).mpr hv) ⟨r, by simpa using h2r, by simpa using h1r⟩
      exact hnbwd (fun a ↦ by simpa using hres a)
    push Not at hthr hthrb
    obtain ⟨r, hr⟩ := not_forall.mp hnbwd
    have hr1 : Γ.edge (v r) (v (r + 1)) := (hv.edge_or_edge_succ r).resolve_right hr
    have hr12 : (r + 1) + 1 = r + 2 := by open Fin.CommRing in ring
    have hr23 : (r + 2) + 1 = r + 3 := by open Fin.CommRing in ring
    have hr12' : (r + 1) + 2 = r + 3 := by open Fin.CommRing in ring
    have hr2 : Γ.edge (v (r + 2)) (v (r + 1)) := by
      rcases hv.edge_or_edge_succ (r + 1) with h | h
      · rw [hr12] at h; exact False.elim (hthr r hr1 h)
      · rw [hr12] at h; exact h
    have hr3 : Γ.edge (v (r + 2)) (v (r + 3)) := by
      rcases hv.edge_or_edge_succ (r + 2) with h | h
      · rw [hr23] at h; exact h
      · rw [hr23, ← hr12', ← hr12] at h
        exact False.elim (hthrb (r + 1) h (by rw [hr12]; exact hr2))
    exact not_forward_backward_forward_edges
      (fun hD hD1 hc hr' ↦ step hD hD1 hc hr') hΓ h1 hv hr1 hr2 hr3

/-- **Cyclic-orientation part of Proposition 9.7 of Fomin–Zelevinsky II**: in a 2-finite exchange
diagram, every chordless cycle whose edges have weight at least `1` is coherently oriented. -/
theorem IsTwoFinite.isChordlessCycle_oriented {Γ : ExchangeDiagram K} (hΓ : Γ.IsTwoFinite)
    {m : ℕ} [NeZero m] {v : Fin m → K} (hv : Γ.IsChordlessCycle v)
    (h1 : ∀ a : Fin m, 1 ≤ Γ.weight (v a) (v (a + 1))) :
    (∀ a : Fin m, Γ.edge (v a) (v (a + 1))) ∨ (∀ a : Fin m, Γ.edge (v (a + 1)) (v a)) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, (Nat.sub_add_cancel hv.three_le).symm⟩
  let Γ₀ := Γ.subdiagram v
  have hΓ₀ : Γ₀.IsTwoFinite := hΓ.subdiagram hv.injective
  have h1₀ : ∀ a b, Γ₀.graph.Adj a b → 1 ≤ Γ₀.weight a b := fun a b hab ↦ by
    rw [subdiagram_weight]
    rw [subdiagram_graph] at hab
    rcases (hv.adj_iff a b).mp hab with rfl | rfl
    · exact h1 a
    · simpa only [weight_symm] using h1 b
  have hve₀ : Γ₀.IsChordlessCycle id :=
    ⟨hv.three_le, Function.injective_id, fun a b ↦ by
      simp only [id_eq, Γ₀, subdiagram_graph, SimpleGraph.comap_adj, hv.adj_iff]⟩
  simpa [Γ₀] using isChordlessCycle_oriented_fin n hΓ₀ h1₀ hve₀

end ChordlessCycles

end TauCeti.ExchangeDiagram

namespace Matrix.IsSkewSymmetrizer

open TauCeti

section ChordlessCycles

variable {K : Type*} [DecidableEq K] {B : Matrix K K ℤ} {s : K → ℤ}

/-- On any chordless cycle in the 2-finite diagram of a skew-symmetrizable integer matrix, the
positive entries follow one cyclic direction. -/
theorem isChordlessCycle_oriented_of_isTwoFinite (h : B.IsSkewSymmetrizer s)
    (h2 : h.diagram.IsTwoFinite) {m : ℕ} [NeZero m] {v : Fin m → K}
    (hv : h.diagram.IsChordlessCycle v) :
    (∀ a : Fin m, 0 < B (v a) (v (a + 1))) ∨ (∀ a : Fin m, 0 < B (v (a + 1)) (v a)) := by
  simpa only [h.diagram_edge_iff] using
    h2.isChordlessCycle_oriented hv (fun a ↦ h.one_le_diagram_weight_of_adj (hv.adj_succ a))

end ChordlessCycles

end Matrix.IsSkewSymmetrizer

namespace TauCeti.ExchangeDiagram

/-! ### Acyclic orientation equivalence (forest corollary of FZ II, Proposition 9.2) -/

section AcyclicOrientations

private theorem lift_sourceStep_of_subsingleton_neighborSet {K : Type*} [DecidableEq K]
    {Γ : ExchangeDiagram K} {v : K} (hv_sub : (Γ.graph.neighborSet v).Subsingleton)
    {u : {x : K // x ≠ v}} (hsrc : (Γ.subdiagram Subtype.val).IsSource u) :
    ∃ p : List K, Γ.IsSourceOrSinkWord p ∧
      ((Γ.mutationWord p).subdiagram Subtype.val = (Γ.subdiagram Subtype.val).mutation u) ∧
      ((Γ.mutationWord p).graph.neighborSet v).Subsingleton := by
  have hv : Γ.IsSource v ∨ Γ.IsSink v := isSource_or_isSink_of_subsingleton_neighborSet hv_sub
  have finish {D : ExchangeDiagram K} (hD_u : D.IsSource (u : K))
      (hpre : ∃ p₀ : List K, Γ.IsSourceOrSinkWord p₀ ∧ D = Γ.mutationWord p₀ ∧
        D.subdiagram (Subtype.val : {x : K // x ≠ v} → K) = Γ.subdiagram Subtype.val) :
      ∃ p : List K, Γ.IsSourceOrSinkWord p ∧
        ((Γ.mutationWord p).subdiagram Subtype.val = (Γ.subdiagram Subtype.val).mutation u) ∧
        ((Γ.mutationWord p).graph.neighborSet v).Subsingleton := by
    obtain ⟨p₀, hp₀, rfl, hsub₀⟩ := hpre
    have hp : Γ.IsSourceOrSinkWord (p₀ ++ [(u : K)]) :=
      (Γ.isSourceOrSinkWord_append p₀ [(u : K)]).mpr
        ⟨hp₀, ((Γ.mutationWord p₀).isSourceOrSinkWord_cons (u : K) []).mpr
          ⟨Or.inl hD_u, isSourceOrSinkWord_nil _⟩⟩
    refine ⟨p₀ ++ [(u : K)], hp, ?_, ?_⟩
    · rw [mutationWord_append, mutationWord_cons, mutationWord_nil,
        ← mutation_subdiagram _ Subtype.val_injective u, hsub₀]
    · rw [Γ.mutationWord_graph_of_isSourceOrSinkWord hp]
      exact hv_sub
  by_cases huv : 0 ≤ Γ.entry (u : K) v
  · refine finish ((isSource_def _ _).mpr fun j ↦ ?_)
      ⟨[], isSourceOrSinkWord_nil _, (mutationWord_nil Γ).symm, rfl⟩
    by_cases hj : j = v
    · subst hj; exact huv
    · have hs := (isSource_def _ _).mp hsrc ⟨j, hj⟩
      rw [subdiagram_entry] at hs
      exact hs
  · have hu_flip : (Γ.mutation v).IsSource (u : K) := (isSource_def _ _).mpr fun j ↦ by
      by_cases hj : j = v
      · subst hj; simp; linarith
      · rw [Γ.mutation_entry_of_isSource_or_isSink hv]
        split_ifs with h
        · rcases h with h | h <;> first | exact absurd h u.property | exact absurd h hj
        · have hs := (isSource_def _ _).mp hsrc ⟨j, hj⟩
          rw [subdiagram_entry] at hs
          exact hs
    exact finish hu_flip ⟨[v], (Γ.isSourceOrSinkWord_cons v []).mpr ⟨hv, isSourceOrSinkWord_nil _⟩,
      by rw [mutationWord_cons, mutationWord_nil],
      Γ.subdiagram_mutation_of_notMem_range hv (fun ⟨x, hx⟩ ↦ x.property hx)⟩

private theorem lift_sourceOrSinkStep_of_subsingleton_neighborSet {K : Type*} [DecidableEq K]
    {Γ : ExchangeDiagram K} {v : K} (hv_sub : (Γ.graph.neighborSet v).Subsingleton)
    {u : {x : K // x ≠ v}}
    (hu : (Γ.subdiagram Subtype.val).IsSource u ∨ (Γ.subdiagram Subtype.val).IsSink u) :
    ∃ p : List K, Γ.IsSourceOrSinkWord p ∧
      ((Γ.mutationWord p).subdiagram Subtype.val = (Γ.subdiagram Subtype.val).mutation u) ∧
      ((Γ.mutationWord p).graph.neighborSet v).Subsingleton := by
  rcases hu with hsrc | hsnk
  · exact lift_sourceStep_of_subsingleton_neighborSet hv_sub hsrc
  · have hv_neg : ((-Γ).graph.neighborSet v).Subsingleton := by
      rw [neg_graph]; exact hv_sub
    have hsrc_neg : ((-Γ).subdiagram Subtype.val).IsSource u := by
      rw [subdiagram_neg, isSource_neg_iff]; exact hsnk
    obtain ⟨p, hp, hsub, hv'⟩ := lift_sourceStep_of_subsingleton_neighborSet hv_neg hsrc_neg
    refine ⟨p, (isSourceOrSinkWord_neg Γ p).mp hp, ?_, ?_⟩
    · rw [mutationWord_neg, subdiagram_neg, subdiagram_neg, mutation_neg] at hsub
      simpa only [neg_neg] using congrArg Neg.neg hsub
    · simpa only [mutationWord_neg, neg_graph] using hv'

private theorem lift_sourceOrSinkWord_of_subsingleton_neighborSet {K : Type*} [DecidableEq K]
    {v : K} (w' : List {x : K // x ≠ v}) {Γ : ExchangeDiagram K}
    (hv_sub : (Γ.graph.neighborSet v).Subsingleton)
    (hw' : (Γ.subdiagram (Subtype.val : {x : K // x ≠ v} → K)).IsSourceOrSinkWord w') :
    ∃ w : List K, Γ.IsSourceOrSinkWord w ∧
      (Γ.mutationWord w).subdiagram Subtype.val =
        (Γ.subdiagram (Subtype.val : {x : K // x ≠ v} → K)).mutationWord w' := by
  induction w' generalizing Γ with
  | nil => exact ⟨[], isSourceOrSinkWord_nil _, by rw [mutationWord_nil, mutationWord_nil]⟩
  | cons u w' ih =>
    rw [isSourceOrSinkWord_cons] at hw'
    obtain ⟨hu, hw''⟩ := hw'
    obtain ⟨p, hp, hsub, hv'⟩ := lift_sourceOrSinkStep_of_subsingleton_neighborSet hv_sub hu
    let Γ₁ := Γ.mutationWord p
    have hw1 : (Γ₁.subdiagram (Subtype.val : {x : K // x ≠ v} → K)).IsSourceOrSinkWord w' := by
      rw [hsub]; exact hw''
    obtain ⟨q, hq, hsubq⟩ := ih hv' hw1
    exact ⟨p ++ q, (isSourceOrSinkWord_append Γ p q).mpr ⟨hp, hq⟩,
      by rw [mutationWord_append, hsubq, hsub, mutationWord_cons]⟩

private theorem mutation_eq_of_subdiagram_of_subsingleton_neighborSet {K : Type*} [DecidableEq K]
    {Γ₃ Γ₂ : ExchangeDiagram K} {v : K}
    (hv_sub : (Γ₃.graph.neighborSet v).Subsingleton) (hv3 : Γ₃.IsSource v ∨ Γ₃.IsSink v)
    (hw3 : ∀ i j, Γ₃.weight i j = Γ₂.weight i j)
    (hsub3 : Γ₃.subdiagram (Subtype.val : {x : K // x ≠ v} → K) = Γ₂.subdiagram Subtype.val)
    (hne : ¬∀ j : K, Γ₃.entry v j = Γ₂.entry v j) :
    Γ₃.mutation v = Γ₂ := by
  obtain ⟨x₀, hx₀⟩ := not_forall.mp hne
  have hne0 : Γ₃.entry v x₀ ≠ 0 := fun h0 ↦ by
    rcases Γ₃.entry_eq_or_neg_of_weight_eq (hw3 v x₀) with h | h
    · exact hx₀ h
    · rw [h0] at h
      exact hx₀ (by linarith)
  have hflip : Γ₃.entry v x₀ = -Γ₂.entry v x₀ :=
    (Γ₃.entry_eq_or_neg_of_weight_eq (hw3 v x₀)).resolve_left hx₀
  ext i j
  rcases eq_or_ne i v with rfl | hi
  · rcases eq_or_ne j x₀ with rfl | hj
    · rw [mutation_entry_self_left, hflip, neg_neg]
    · have hj0 := Γ₃.entry_eq_zero_of_subsingleton_neighborSet hv_sub hne0 hj
      have hj0' : Γ₂.entry i j = 0 :=
        (Γ₂.weight_eq_zero_iff i j).mp ((hw3 i j).symm.trans (by simp [hj0]))
      simp [hj0, hj0']
  · rcases eq_or_ne j v with rfl | hj
    · rw [mutation_entry_self_right]
      rcases eq_or_ne i x₀ with rfl | hix
      · rw [Γ₃.skew, Γ₂.skew, hflip]; ring
      · have hi0 := Γ₃.entry_eq_zero_of_subsingleton_neighborSet hv_sub hne0 hix
        have hi0' : Γ₂.entry j i = 0 :=
          (Γ₂.weight_eq_zero_iff j i).mp ((hw3 j i).symm.trans (by simp [hi0]))
        rw [Γ₃.skew, Γ₂.skew, hi0, hi0']; norm_num
    · rw [Γ₃.mutation_entry_of_isSource_or_isSink hv3 i j]
      split_ifs with h
      · rcases h with rfl | rfl <;> contradiction
      · rw [← subdiagram_entry Γ₃ (Subtype.val : {x : K // x ≠ v} → K) ⟨i, hi⟩ ⟨j, hj⟩,
          ← subdiagram_entry Γ₂ (Subtype.val : {x : K // x ≠ v} → K) ⟨i, hi⟩ ⟨j, hj⟩, hsub3]

private theorem exists_sourceOrSinkWord_of_card :
    ∀ n {K : Type*} [Fintype K] [DecidableEq K] {Γ₁ Γ₂ : ExchangeDiagram K},
      Fintype.card K = n → Γ₁.graph.IsAcyclic → (∀ i j, Γ₁.weight i j = Γ₂.weight i j) →
      ∃ w : List K, Γ₁.IsSourceOrSinkWord w ∧ Γ₁.mutationWord w = Γ₂
  | 0, K, _, _, Γ₁, Γ₂, hcard, _, _ => by
    have hempty : IsEmpty K := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨[], isSourceOrSinkWord_nil _, by ext i; exact False.elim (hempty.false i)⟩
  | n + 1, K, _, _, Γ₁, Γ₂, hcard, hacyc, hw => by
    classical
    have hne : Nonempty K := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v, hv⟩ := SimpleGraph.IsAcyclic.exists_degree_le_one hacyc
    have hv_sub : (Γ₁.graph.neighborSet v).Subsingleton := by
      rw [← SimpleGraph.coe_neighborFinset, ← Finset.card_le_one_iff_subsingleton,
        SimpleGraph.card_neighborFinset_eq_degree]
      exact hv
    let K' := {x : K // x ≠ v}
    have hcard' : Fintype.card K' = n := by simp [K', hcard]
    obtain ⟨w', hw', hmut'⟩ := exists_sourceOrSinkWord_of_card n
      (Γ₁ := Γ₁.subdiagram (Subtype.val : K' → K))
      (Γ₂ := Γ₂.subdiagram (Subtype.val : K' → K)) hcard'
      (by rw [subdiagram_graph]; exact hacyc.of_comap ⟨Subtype.val, Subtype.val_injective⟩)
      (fun i j ↦ by rw [subdiagram_weight, subdiagram_weight]; exact hw i.val j.val)
    obtain ⟨w₀, hw₀, hsub₀⟩ := lift_sourceOrSinkWord_of_subsingleton_neighborSet w' hv_sub hw'
    let Γ₃ := Γ₁.mutationWord w₀
    have hsub3 : Γ₃.subdiagram Subtype.val = Γ₂.subdiagram (Subtype.val : K' → K) :=
      hsub₀.trans hmut'
    have hv3_sub : (Γ₃.graph.neighborSet v).Subsingleton := by
      rw [Γ₁.mutationWord_graph_of_isSourceOrSinkWord hw₀]; exact hv_sub
    have hv3 : Γ₃.IsSource v ∨ Γ₃.IsSink v := isSource_or_isSink_of_subsingleton_neighborSet hv3_sub
    have hw3 : ∀ i j, Γ₃.weight i j = Γ₂.weight i j := fun i j ↦
      (Γ₁.mutationWord_weight_of_isSourceOrSinkWord hw₀ i j).trans (hw i j)
    by_cases heq : ∀ j : K, Γ₃.entry v j = Γ₂.entry v j
    · refine ⟨w₀, hw₀, ?_⟩
      ext i j
      rcases eq_or_ne i v with rfl | hi
      · exact heq j
      · rcases eq_or_ne j v with rfl | hj
        · rw [Γ₃.skew, Γ₂.skew, heq i]
        · rw [← subdiagram_entry Γ₃ (Subtype.val : K' → K) ⟨i, hi⟩ ⟨j, hj⟩,
            ← subdiagram_entry Γ₂ (Subtype.val : K' → K) ⟨i, hi⟩ ⟨j, hj⟩, hsub3]
    · refine ⟨w₀ ++ [v], (Γ₁.isSourceOrSinkWord_append w₀ [v]).mpr
        ⟨hw₀, (Γ₃.isSourceOrSinkWord_cons v []).mpr ⟨hv3, isSourceOrSinkWord_nil _⟩⟩, ?_⟩
      rw [mutationWord_append, mutationWord_cons, mutationWord_nil]
      exact mutation_eq_of_subdiagram_of_subsingleton_neighborSet hv3_sub hv3 hw3 hsub3 heq

/-- **Forest corollary of Proposition 9.2 of Fomin–Zelevinsky II**: on a finite acyclic exchange
diagram, any two orientations with the same edge weights are connected by source/sink mutations. -/
theorem exists_isSourceOrSinkWord_mutationWord_eq_of_isAcyclic {K : Type*} [Finite K]
    [DecidableEq K] {Γ₁ Γ₂ : ExchangeDiagram K} (hacyc : Γ₁.graph.IsAcyclic)
    (hw : ∀ i j, Γ₁.weight i j = Γ₂.weight i j) :
    ∃ w : List K, Γ₁.IsSourceOrSinkWord w ∧ Γ₁.mutationWord w = Γ₂ := by
  let _ := Fintype.ofFinite K
  exact exists_sourceOrSinkWord_of_card (Fintype.card K) rfl hacyc hw

end AcyclicOrientations

section ReorientEdge

variable {K : Type*} [DecidableEq K]

/-- The diagram obtained from `Γ` by orienting the edge between `u` and `v` as `u → v`, without
changing any edge weight; when `u` and `v` are not adjacent, nothing changes. -/
noncomputable def reorientEdge (Γ : ExchangeDiagram K) (u v : K) : ExchangeDiagram K where
  entry := Matrix.of fun i j ↦
    if i = u ∧ j = v then |Γ.entry i j|
    else if i = v ∧ j = u then -|Γ.entry i j|
    else Γ.entry i j
  skew i j := by
    dsimp only [Matrix.of_apply]
    by_cases h1 : j = u ∧ i = v
    · rcases h1 with ⟨rfl, rfl⟩
      by_cases huv : j = i
      · subst huv; simp
      · simp [huv, Ne.symm huv, Γ.skew i j]
    · by_cases h2 : j = v ∧ i = u
      · rcases h2 with ⟨rfl, rfl⟩
        simp [h1, Γ.skew i j]
      · have h3 : ¬(i = u ∧ j = v) := fun ⟨hi, hj⟩ ↦ h2 ⟨hj, hi⟩
        have h4 : ¬(i = v ∧ j = u) := fun ⟨hi, hj⟩ ↦ h1 ⟨hj, hi⟩
        simp [h1, h2, h3, h4, Γ.skew i j]

/-- Reorienting an edge does not change any edge weight. -/
@[simp]
theorem reorientEdge_weight (Γ : ExchangeDiagram K) (u v i j : K) :
    (Γ.reorientEdge u v).weight i j = Γ.weight i j := by
  rw [weight_def, weight_def]
  dsimp [reorientEdge]
  split_ifs <;> simp [sq_abs]

/-- Reorienting an edge does not change the underlying graph. -/
@[simp]
theorem reorientEdge_graph (Γ : ExchangeDiagram K) (u v : K) :
    (Γ.reorientEdge u v).graph = Γ.graph := by
  ext i j
  rw [graph_adj_iff_weight_pos, reorientEdge_weight, graph_adj_iff_weight_pos]

/-- Reorienting the edge between `u` and `v` changes no entry outside the positions `(u, v)` and
`(v, u)`. -/
theorem reorientEdge_entry_of_ne (Γ : ExchangeDiagram K) {u v i j : K}
    (h1 : ¬(i = u ∧ j = v)) (h2 : ¬(i = v ∧ j = u)) :
    (Γ.reorientEdge u v).entry i j = Γ.entry i j := by
  dsimp [reorientEdge]
  simp [h1, h2]

/-- After reorienting the edge between adjacent vertices `u` and `v`, it points `u → v`. -/
theorem reorientEdge_edge (Γ : ExchangeDiagram K) {u v : K} (h : Γ.graph.Adj u v) :
    (Γ.reorientEdge u v).edge u v := by
  rw [edge_def]
  dsimp [reorientEdge]
  simp only [true_and, ↓reduceIte]
  exact abs_pos.mpr ((Γ.graph_adj u v).mp h)

end ReorientEdge

end TauCeti.ExchangeDiagram

namespace Matrix.IsSkewSymmetrizer

open TauCeti

section AcyclicCartan

variable {K : Type*} [DecidableEq K]

/-- The underlying simple graph of `h.diagram` is the diagram graph of `B.cartanCompanion`. -/
@[simp]
theorem diagram_graph {B : Matrix K K ℤ} {s : K → ℤ} (h : B.IsSkewSymmetrizer s) :
    h.diagram.graph = diagramGraph B.cartanCompanion := by
  ext i j
  rw [ExchangeDiagram.graph_adj_iff_weight_pos, h.diagram_weight, diagramGraph_adj, abs_pos]
  by_cases hij : i = j
  · subst hij; simp [h.apply_self i]
  · simp [hij, Ne.symm hij, h.apply_eq_zero_iff]

omit [DecidableEq K] in
/-- Two distinct vertices of the underlying diagram graph are adjacent exactly when the
corresponding matrix entry is nonzero. -/
theorem diagram_graph_adj_iff {B : Matrix K K ℤ} {s : K → ℤ}
    (h : B.IsSkewSymmetrizer s) {x y : K} :
    h.diagram.graph.Adj x y ↔ x ≠ y ∧ B x y ≠ 0 := by
  classical
  rw [h.diagram_graph, h.diagramGraph_cartanCompanion_adj_iff]
  exact ⟨fun hB ↦ ⟨fun hxy ↦ hB (hxy ▸ h.apply_self x), hB⟩, And.right⟩

omit [DecidableEq K] in
/-- Three distinct vertices with nonzero cyclic matrix entries form a chordless triangle. -/
theorem isChordlessCycle_three_of_ne_zero {B : Matrix K K ℤ} {s : K → ℤ}
    (h : B.IsSkewSymmetrizer s)
    {i j k : K} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hBij : B i j ≠ 0) (hBjk : B j k ≠ 0) (hBki : B k i ≠ 0) :
    h.diagram.IsChordlessCycle ![i, j, k] := by
  classical
  let v : Fin 3 → K := ![i, j, k]
  have hv_inj : Function.Injective v := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [v]
  have hadj (a b : Fin 3) (hab : a ≠ b) : h.diagram.graph.Adj (v a) (v b) := by
    refine h.diagram_graph_adj_iff.mpr ⟨hv_inj.ne hab, ?_⟩
    fin_cases a <;> fin_cases b <;> simp_all [v, h.apply_eq_zero_iff]
  refine ⟨le_rfl, hv_inj, fun a b ↦ ⟨fun h' ↦ ?_, fun h' ↦ ?_⟩⟩
  · have hab : a ≠ b := fun he ↦ h.diagram.graph.ne_of_adj h' (congrArg v he)
    fin_cases a <;> fin_cases b <;> simp_all
  · rcases h' with rfl | rfl
    · exact hadj _ _ (by fin_cases a <;> decide)
    · exact hadj _ _ (by fin_cases b <;> decide)

private theorem eq_of_diagram_eq_of_cartanCompanion_eq {B₁ B₂ : Matrix K K ℤ}
    {s₁ s₂ : K → ℤ} (h₁ : B₁.IsSkewSymmetrizer s₁) (h₂ : B₂.IsSkewSymmetrizer s₂)
    (hdiag : h₁.diagram = h₂.diagram) (hcomp : B₁.cartanCompanion = B₂.cartanCompanion) :
    B₁ = B₂ := by
  ext i j
  by_cases hij : i = j
  · subst hij; rw [h₁.apply_self, h₂.apply_self]
  · have habs : |B₁ i j| = |B₂ i j| := by
      have hc := congrFun (congrFun hcomp i) j
      simp only [cartanCompanion_apply_of_ne _ hij, neg_inj] at hc
      exact hc
    rcases lt_trichotomy (B₁ i j) 0 with hneg | hzero | hpos
    · have h2neg : B₂ i j < 0 := by
        rw [← h₂.apply_pos_iff (i := j) (j := i), ← h₂.diagram_edge_iff, ← hdiag,
          h₁.diagram_edge_iff]
        exact (h₁.apply_pos_iff (i := j) (j := i)).mpr hneg
      rw [abs_of_neg hneg, abs_of_neg h2neg] at habs; linarith
    · rw [hzero]; symm
      simpa [cartanCompanion_apply_of_ne _ hij, hzero] using congrFun (congrFun hcomp i) j
    · have h2pos : 0 < B₂ i j := by
        rw [← h₂.diagram_edge_iff, ← hdiag, h₁.diagram_edge_iff]; exact hpos
      rw [abs_of_pos hpos, abs_of_pos h2pos] at habs; exact habs

/-- On a finite index type, two skew-symmetrizable matrices sharing an acyclic Cartan companion are
connected by a source/sink mutation sequence. -/
theorem exists_matrixMutationWord_eq_of_isAcyclic [Finite K] {B₁ B₂ : Matrix K K ℤ}
    {s₁ s₂ : K → ℤ} (h₁ : B₁.IsSkewSymmetrizer s₁) (h₂ : B₂.IsSkewSymmetrizer s₂)
    (hcomp : B₁.cartanCompanion = B₂.cartanCompanion)
    (hacyc : (diagramGraph B₁.cartanCompanion).IsAcyclic) :
    ∃ w : List K, h₁.diagram.IsSourceOrSinkWord w ∧
      matrixMutationWord (Function.Embedding.refl K) B₁ w = B₂ := by
  have hw : ∀ i j, h₁.diagram.weight i j = h₂.diagram.weight i j := by
    intro i j
    rw [h₁.diagram_weight, h₂.diagram_weight]
    by_cases hij : i = j
    · subst hij; simp [h₁.apply_self, h₂.apply_self]
    · exact_mod_cast (B₁.cartanCompanion_apply_mul_apply_of_ne hij).symm.trans
        ((congrArg (fun M : Matrix K K ℤ ↦ M i j * M j i) hcomp).trans
          (B₂.cartanCompanion_apply_mul_apply_of_ne hij))
  have hacyc' : h₁.diagram.graph.IsAcyclic := by simpa [h₁.diagram_graph] using hacyc
  obtain ⟨w, hsrc, hmut⟩ :=
    ExchangeDiagram.exists_isSourceOrSinkWord_mutationWord_eq_of_isAcyclic hacyc' hw
  refine ⟨w, hsrc, eq_of_diagram_eq_of_cartanCompanion_eq (h₁.matrixMutationWord w) h₂ ?_ ?_⟩
  · simpa only [h₁.diagram_matrixMutationWord] using hmut
  · rw [h₁.cartanCompanion_matrixMutationWord_of_isSourceOrSinkWord hsrc, hcomp]

/-- On a finite index type, two skew-symmetrizable matrices sharing a finite-type Cartan companion
are connected by a source/sink mutation sequence. -/
theorem exists_matrixMutationWord_eq_of_isFiniteType [Finite K] {B₁ B₂ : Matrix K K ℤ}
    {s₁ s₂ : K → ℤ} (h₁ : B₁.IsSkewSymmetrizer s₁) (h₂ : B₂.IsSkewSymmetrizer s₂)
    (hcomp : B₁.cartanCompanion = B₂.cartanCompanion)
    (hft : IsFiniteType B₁.cartanCompanion) :
    ∃ w : List K, h₁.diagram.IsSourceOrSinkWord w ∧
      matrixMutationWord (Function.Embedding.refl K) B₁ w = B₂ :=
  exists_matrixMutationWord_eq_of_isAcyclic h₁ h₂ hcomp hft.isAcyclic_diagramGraph

/-- On a finite index type, every skew-symmetrizable matrix whose Cartan companion has an acyclic
diagram is connected by a source/sink mutation sequence to a bipartite matrix with the same Cartan
companion. -/
theorem exists_matrixMutationWord_isBipartite_of_isAcyclic [Finite K] {B : Matrix K K ℤ}
    {s : K → ℤ} (h : B.IsSkewSymmetrizer s) (hacyc : (diagramGraph B.cartanCompanion).IsAcyclic) :
    ∃ w : List K, h.diagram.IsSourceOrSinkWord w ∧
      (matrixMutationWord (Function.Embedding.refl K) B w).IsBipartite ∧
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion = B.cartanCompanion := by
  let _ := Fintype.ofFinite K
  have hb : (diagramGraph B.cartanCompanion).IsBipartite := hacyc.isBipartite
  obtain ⟨c⟩ := Nonempty.map ((diagramGraph B.cartanCompanion).recolorOfEquiv finTwoEquiv) hb
  let A := h.toSymmetrizableDatum
  have hc' : (diagramGraph A.cartan).Coloring Bool := by
    rw [h.toSymmetrizableDatum_cartan]; exact c
  let B' := A.bipartiteMatrix hc'
  have hB' := A.isSkewSymmetrizer_bipartiteMatrix hc'
  have hcomp : B'.cartanCompanion = B.cartanCompanion := by
    rw [A.cartanCompanion_bipartiteMatrix hc', h.toSymmetrizableDatum_cartan]
  obtain ⟨w, hsrc, hw⟩ := exists_matrixMutationWord_eq_of_isAcyclic h hB' hcomp.symm hacyc
  refine ⟨w, hsrc, ?_, ?_⟩
  · rw [hw]; exact A.isBipartite_bipartiteMatrix hc'
  · rw [hw]; exact hcomp

/-- On a finite index type, every skew-symmetrizable matrix whose Cartan companion is of finite
type is connected by a source/sink mutation sequence to a bipartite matrix with the same Cartan
companion. -/
theorem exists_matrixMutationWord_isBipartite_of_isFiniteType [Finite K] {B : Matrix K K ℤ}
    {s : K → ℤ} (h : B.IsSkewSymmetrizer s) (hft : IsFiniteType B.cartanCompanion) :
    ∃ w : List K, h.diagram.IsSourceOrSinkWord w ∧
      (matrixMutationWord (Function.Embedding.refl K) B w).IsBipartite ∧
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion = B.cartanCompanion :=
  exists_matrixMutationWord_isBipartite_of_isAcyclic h hft.isAcyclic_diagramGraph

end AcyclicCartan

end Matrix.IsSkewSymmetrizer

/-! ### Checks -/

section Checks

open TauCeti

private def checkG2Matrix : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -3, 0]

private theorem checkG2Skew : checkG2Matrix.IsSkewSymmetrizer ![3, 1] :=
  ⟨by decide, by decide⟩

example : checkG2Skew.diagram.weight 0 1 = 3 ∧ checkG2Skew.diagram.IsTwoFinite := by
  have hmut (w : List (Fin 2)) (i j : Fin 2) :
      |matrixMutationWord (Function.Embedding.refl (Fin 2)) checkG2Matrix w i j *
        matrixMutationWord (Function.Embedding.refl (Fin 2)) checkG2Matrix w j i| ≤ 3 := by
    by_cases hij : i = j
    · subst hij; simp [checkG2Skew.matrixMutationWord w |>.apply_self]
    · have hle : ∀ i j : Fin 2, i ≠ j → |checkG2Matrix i j * checkG2Matrix j i| ≤ 3 := by
        intro a b _
        fin_cases a <;> fin_cases b <;> norm_num [checkG2Matrix]
      exact (forall_abs_matrixMutationWord_mul_le_iff_of_card_le_two (by simp) checkG2Matrix 3).mpr
        hle w i j hij
  refine ⟨by norm_num [checkG2Skew.diagram_weight, checkG2Matrix], ?_⟩
  exact checkG2Skew.isTwoFinite_diagram_iff.mpr fun w i j _ ↦ hmut w i j

private def checkAffineA11Matrix : Matrix (Fin 2) (Fin 2) ℤ := !![0, 2; -2, 0]

private theorem checkAffineA11Skew : checkAffineA11Matrix.IsSkewSymmetrizer ![1, 1] :=
  ⟨by decide, by decide⟩

example : ¬checkAffineA11Skew.diagram.IsTwoFinite := by
  intro h2
  have hw := h2.weight_le_three 0 1
  norm_num [checkAffineA11Skew.diagram_weight, checkAffineA11Matrix] at hw

private def checkNonorientedTriangleMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, 1, 1; -1, 0, 1; -1, -1, 0]

private theorem checkNonorientedTriangleSkew :
    checkNonorientedTriangleMatrix.IsSkewSymmetrizer ![1, 1, 1] :=
  ⟨by decide, by decide⟩

example : ¬checkNonorientedTriangleSkew.diagram.IsTwoFinite := by
  intro h2
  have hw := (h2.mutation 1).weight_le_three 0 2
  rw [← checkNonorientedTriangleSkew.diagram_matrixMutation 1,
    (checkNonorientedTriangleSkew.matrixMutation 1).diagram_weight] at hw
  have hm :
      matrixMutation (Function.Embedding.refl (Fin 3))
        checkNonorientedTriangleMatrix 1 0 2 = 2 := by
    norm_num [matrixMutation_apply, checkNonorientedTriangleMatrix, posPart_def, negPart_def]
  have hm' :
      matrixMutation (Function.Embedding.refl (Fin 3))
        checkNonorientedTriangleMatrix 1 2 0 = -2 := by
    norm_num [matrixMutation_apply, checkNonorientedTriangleMatrix, posPart_def, negPart_def]
  rw [hm, hm'] at hw
  norm_num at hw

private def checkLinearA3 : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; -1, 0, 1; 0, -1, 0]
private def checkBipartiteA3 : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; -1, 0, -1; 0, 1, 0]

example : matrixMutation (Function.Embedding.refl (Fin 3)) checkLinearA3 2 = checkBipartiteA3 ∧
    checkLinearA3.cartanCompanion = checkBipartiteA3.cartanCompanion := by
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [matrixMutation_apply, cartanCompanion_apply, checkLinearA3, checkBipartiteA3,
        posPart_def, negPart_def]

end Checks
