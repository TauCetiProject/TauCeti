/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.FiniteType.Basic
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Graph

/-!
# Graphs of the finite Coxeter types

The isomorphism `TauCeti.DynkinType.graphIsoToFiniteCoxeterType` identifies the
Coxeter graphs before and after forgetting edge orientations.
Every valid finite Coxeter type has a tree as its graph. All edges in A, D and E
have label three, and the valid D and E graphs have a unique branch point
(Davis, *The Geometry and Topology of Coxeter Groups*, Table 6.1).

The labelled diagram determines the valid type up to relabelling of the vertices
(`TauCeti.FiniteCoxeterType.eq_of_valid_of_coxeterMatrix_eq`). For simply laced
diagrams this follows from uniqueness of the Dynkin type. Otherwise the rank
and a label at least four suffice, except that B₄ and F₄ differ in whether
every vertex is incident with an edge labelled three.
-/

public section

open SimpleGraph

namespace TauCeti.DynkinType

/-- Forgetting the orientation of a Dynkin diagram preserves its Coxeter graph. -/
def graphIsoToFiniteCoxeterType (t : DynkinType) :
    t.coxeterMatrix.graph ≃g t.toFiniteCoxeterType.coxeterMatrix.graph :=
  t.coxeterMatrix.graphIso (finCongr t.rank_toFiniteCoxeterType.symm)
    t.coxeterMatrix_toFiniteCoxeterType_apply

-- Match the graph isomorphism before simp reduces its source and target matrices.
@[simp↓] theorem graphIsoToFiniteCoxeterType_apply (t : DynkinType) (i : Fin t.rank) :
    t.graphIsoToFiniteCoxeterType i = finCongr t.rank_toFiniteCoxeterType.symm i :=
  t.coxeterMatrix.graphIso_apply _ t.coxeterMatrix_toFiniteCoxeterType_apply i

end TauCeti.DynkinType

namespace TauCeti.FiniteCoxeterType

/-- Every edge of an A, D or E diagram has label three, even in low ranks. -/
theorem coxeterMatrix_apply_eq_three_of_adj {t : FiniteCoxeterType}
    (h : (∃ n, t = A n) ∨ (∃ n, t = D n) ∨ t = E6 ∨ t = E7 ∨ t = E8)
    {i j : Fin t.rank} (hij : t.coxeterMatrix.graph.Adj i j) : t.coxeterMatrix i j = 3 := by
  obtain ⟨d, hs, rfl⟩ : ∃ d : DynkinType, d.IsSimplyLaced ∧ d.toFiniteCoxeterType = t := by
    rcases h with ⟨n, rfl⟩ | ⟨n, rfl⟩ | rfl | rfl | rfl
    · exact ⟨.A n, by simp⟩
    · exact ⟨.D n, by simp⟩
    · exact ⟨.E6, by simp⟩
    · exact ⟨.E7, by simp⟩
    · exact ⟨.E8, by simp⟩
  obtain ⟨i, rfl⟩ := d.graphIsoToFiniteCoxeterType.surjective i
  obtain ⟨j, rfl⟩ := d.graphIsoToFiniteCoxeterType.surjective j
  simp only [DynkinType.graphIsoToFiniteCoxeterType_apply, finCongr_apply,
    d.coxeterMatrix_toFiniteCoxeterType_apply]
  exact DynkinType.coxeterMatrix_apply_eq_three_of_adj hs
    (d.graphIsoToFiniteCoxeterType.map_adj_iff.mp hij)

/-- The Coxeter graph of every valid finite Coxeter type is a tree. -/
theorem isTree_graph {t : FiniteCoxeterType} (ht : t.Valid) :
    t.coxeterMatrix.graph.IsTree := by
  cases t with
  | H3 | H4 => simp
  | I m =>
    have hm := valid_I.mp ht
    simp [CoxeterMatrix.graph_I (m := m - 2) (by omega)]
  | _ =>
    obtain ⟨d, hd, he⟩ := (exists_valid_toFiniteCoxeterType_eq_iff ht).mpr (by simp)
    rw [← he]
    exact d.graphIsoToFiniteCoxeterType.isTree_iff.mp (DynkinType.isTree_graph_coxeterMatrix hd)

/-- The valid D and E graphs are trees with one trivalent vertex. -/
theorem isTree_and_existsUnique_degree_eq_three {t : FiniteCoxeterType} (ht : t.Valid)
    (h : (∃ n, t = D n) ∨ t = E6 ∨ t = E7 ∨ t = E8) :
    t.coxeterMatrix.graph.IsTree ∧ ∃! i, t.coxeterMatrix.graph.degree i = 3 := by
  refine ⟨isTree_graph ht, ?_⟩
  obtain ⟨d, hd, rfl⟩ := (exists_valid_toFiniteCoxeterType_eq_iff ht).mpr (by
    rcases h with ⟨n, rfl⟩ | rfl | rfl | rfl <;> simp)
  have hs : d.IsSimplyLaced ∧ d ≠ .A d.rank := by cases d <;> simp_all
  rw [d.graphIsoToFiniteCoxeterType.bijective.existsUnique_iff]
  simpa only [d.graphIsoToFiniteCoxeterType.degree_eq] using
    (DynkinType.isTree_and_existsUnique_degree_eq_three hd hs.1 hs.2).2

/-- Every valid finite type has a connected Coxeter graph. -/
theorem connected_graph {t : FiniteCoxeterType} (ht : t.Valid) :
    t.coxeterMatrix.graph.Connected :=
  (isTree_graph ht).connected

variable {t u : FiniteCoxeterType}

/-- A label of at least four and the rank determine a valid type, with incidence
with edges labelled three distinguishing F₄ from B₄. The parameter `p` allows
the same decidable incidence test for both relabelled matrices. -/
private theorem eq_of_four_le {p : Prop} [Decidable p]
    (hp : p ↔ ∀ a, ∃ b, t.coxeterMatrix a b = 3) (ht : t.Valid) {i j : Fin t.rank} {m : ℕ}
    (he : t.coxeterMatrix i j = m) (hm : 4 ≤ m) :
    t = if m = 4 then (if p then F4 else B t.rank)
      else if t.rank = 2 then I m else if t.rank = 3 then H3 else H4 := by
  have hij : i ≠ j := by rintro rfl; rw [CoxeterMatrix.diagonal] at he; omega
  have hadj := t.coxeterMatrix.graph_adj.mpr ⟨hij, by omega⟩
  cases t with
  | A n | D n | E6 | E7 | E8 =>
    have h := coxeterMatrix_apply_eq_three_of_adj (by simp) hadj
    omega
  | B n =>
    simp only [rank_B, coxeterMatrix_B, CoxeterMatrix.graph_B] at he hadj hp
    rw [CoxeterMatrix.B_apply_of_adj hadj] at he
    have h4 : m = 4 := by split at he <;> omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (valid_B.mp ht)
    have h : ¬p := by
      intro h
      obtain ⟨b, hb⟩ := hp.mp h (Fin.last (k + 1))
      exact CoxeterMatrix.B_last_ne_three b hb
    simp [h4, h]
  | F4 =>
    simp only [rank_F4, coxeterMatrix_F4, CoxeterMatrix.graph_F₄] at he hadj hp
    rw [CoxeterMatrix.F₄_apply_of_adj hadj] at he
    have hm4 : m = 4 := by split at he <;> omega
    simp [hm4, hp.mpr CoxeterMatrix.exists_F₄_eq_three]
  | H3 =>
    simp only [rank_H3, coxeterMatrix_H3, CoxeterMatrix.graph_H₃] at he hadj
    rw [CoxeterMatrix.H₃_apply_of_adj hadj] at he
    have h5 : m = 5 := by split at he <;> omega
    simp [h5]
  | H4 =>
    simp only [rank_H4, coxeterMatrix_H4, CoxeterMatrix.graph_H₄] at he hadj
    rw [CoxeterMatrix.H₄_apply_of_adj hadj] at he
    have h5 : m = 5 := by split at he <;> omega
    simp [h5]
  | I n =>
    have hn := valid_I.mp ht
    rw [coxeterMatrix_I_apply_of_ne (by omega) hij] at he
    have hne : n ≠ 4 := by omega
    simp [← he, hne]

/-- Valid finite types with the same Coxeter matrix up to relabelling coincide. -/
theorem eq_of_valid_of_coxeterMatrix_eq (ht : t.Valid) (hu : u.Valid)
    (e : Fin t.rank ≃ Fin u.rank)
    (he : ∀ i j, t.coxeterMatrix i j = u.coxeterMatrix (e i) (e j)) : t = u := by
  by_cases h : ∀ i j, t.coxeterMatrix i j ≤ 3
  · obtain ⟨a, ha, sa, rfl⟩ := exists_valid_isSimplyLaced_toFiniteCoxeterType_eq_of_le_three ht h
    obtain ⟨b, hb, sb, rfl⟩ := exists_valid_isSimplyLaced_toFiniteCoxeterType_eq_of_le_three hu
      fun i j ↦ by simpa only [he, Equiv.apply_symm_apply] using h (e.symm i) (e.symm j)
    let f := (finCongr a.rank_toFiniteCoxeterType.symm).trans
      (e.trans (finCongr b.rank_toFiniteCoxeterType))
    have hf (i j) : a.coxeterMatrix i j = b.coxeterMatrix (f i) (f j) := by
      rw [← a.coxeterMatrix_toFiniteCoxeterType_apply, he,
        ← b.coxeterMatrix_toFiniteCoxeterType_apply]
      simp only [f, Equiv.trans_apply, finCongr_apply, Fin.cast_cast, Fin.cast_refl, id_eq]
    apply congrArg DynkinType.toFiniteCoxeterType
    refine DynkinType.eq_of_valid_of_cartanMatrix_eq ha hb f fun i j ↦ ?_
    obtain rfl | hij := eq_or_ne i j
    · simp
    have hzero : a.cartanMatrix i j = 0 ↔ b.cartanMatrix (f i) (f j) = 0 := by
      rw [← a.coxeterMatrix_apply_eq_two_iff, ← b.coxeterMatrix_apply_eq_two_iff, hf]
    have h₁ := (DynkinType.isSimplyLaced_cartanMatrix_iff_of_valid ha).mpr sa hij
    have h₂ := (DynkinType.isSimplyLaced_cartanMatrix_iff_of_valid hb).mpr sb (f.injective.ne hij)
    grind
  push Not at h
  obtain ⟨i, j, hij⟩ := h
  have hr : t.rank = u.rank := by simpa using Fintype.card_congr e
  have h3 : (∀ a, ∃ b, t.coxeterMatrix a b = 3) ↔ ∀ a, ∃ b, u.coxeterMatrix a b = 3 := by
    simp only [he, e.surjective.exists, e.surjective.forall]
  -- Use the incidence test for `t` and its decision procedure in both normal forms.
  classical
  exact (eq_of_four_le Iff.rfl ht (i := i) (j := j) rfl (Nat.succ_le_of_lt hij)).trans (by
    simpa only [hr] using (eq_of_four_le h3 hu (he i j).symm (Nat.succ_le_of_lt hij)).symm)

end TauCeti.FiniteCoxeterType
