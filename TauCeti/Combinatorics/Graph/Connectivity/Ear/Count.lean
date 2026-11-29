/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Ear.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Counting ears by kind

An ear decomposition records at every step whether the added ear is open or closed. This file
counts the steps of either kind and relates those counts to the total length of the decomposition.
The two counts partition the steps, and adjoining an ear increments exactly the count matching its
kind. In particular, an open ear decomposition has no closed ears.
-/

public section

open scoped BigOperators

universe u v

namespace Graph.EarDecomposition

variable {α : Type u} {β : Type v} {G H : Graph α β}

/-- The number of ears of kind `k` in an ear decomposition. -/
def kindCount (d : G.EarDecomposition H) (k : Graph.EarKind) : ℕ :=
  ∑ i, if d.kindAt i = k then 1 else 0

/-- The number of open ears in an ear decomposition. -/
abbrev openEarCount (d : G.EarDecomposition H) : ℕ :=
  d.kindCount .open

/-- The number of closed ears in an ear decomposition. -/
abbrev closedEarCount (d : G.EarDecomposition H) : ℕ :=
  d.kindCount .closed

/-- Counting ears of a fixed kind is the cardinality of the corresponding set of step indices. -/
theorem kindCount_eq_card_filter (d : G.EarDecomposition H) (k : Graph.EarKind) :
    d.kindCount k = (Finset.univ.filter fun i : Fin d.length ↦ d.kindAt i = k).card := by
  simp [kindCount]

/-- The open and closed ear counts partition all steps of a decomposition. -/
theorem openEarCount_add_closedEarCount (d : G.EarDecomposition H) :
    d.openEarCount + d.closedEarCount = d.length := by
  simp only [kindCount, ← Finset.sum_add_distrib]
  calc
    ∑ i : Fin d.length,
        ((if d.kindAt i = .open then 1 else 0) + if d.kindAt i = .closed then 1 else 0) =
        ∑ _i : Fin d.length, 1 := by
          apply Finset.sum_congr rfl
          intro i _
          cases d.kindAt i <;> simp
    _ = d.length := by simp

/-- The number of ears of either kind is at most the total number of ears. -/
theorem kindCount_le_length (d : G.EarDecomposition H) (k : Graph.EarKind) :
    d.kindCount k ≤ d.length := by
  cases k
  · exact (Nat.le_add_right _ _).trans_eq d.openEarCount_add_closedEarCount
  · exact (Nat.le_add_left _ _).trans_eq d.openEarCount_add_closedEarCount

/-- No ear has kind `k` exactly when every step has a different kind. -/
theorem kindCount_eq_zero_iff (d : G.EarDecomposition H) (k : Graph.EarKind) :
    d.kindCount k = 0 ↔ ∀ i, d.kindAt i ≠ k := by
  simp [kindCount]

/-- There is an ear of kind `k` exactly when its count is positive. -/
theorem kindCount_pos_iff (d : G.EarDecomposition H) (k : Graph.EarKind) :
    0 < d.kindCount k ↔ ∃ i, d.kindAt i = k := by
  rw [Nat.pos_iff_ne_zero, ne_eq, kindCount_eq_zero_iff]
  simp

/-- The count of `k` is the total length exactly when every added ear has kind `k`. -/
theorem kindCount_eq_length_iff (d : G.EarDecomposition H) (k : Graph.EarKind) :
    d.kindCount k = d.length ↔ ∀ i, d.kindAt i = k := by
  constructor
  · intro hcount i
    cases k
    · have hopen : d.openEarCount = d.length := hcount
      have hsum := d.openEarCount_add_closedEarCount
      have hclosed : d.closedEarCount = 0 := by
        omega
      have hi := (d.kindCount_eq_zero_iff .closed).mp hclosed i
      cases h : d.kindAt i
      · rfl
      · exact (hi h).elim
    · have hclosed : d.closedEarCount = d.length := hcount
      have hsum := d.openEarCount_add_closedEarCount
      have hopen : d.openEarCount = 0 := by
        omega
      have hi := (d.kindCount_eq_zero_iff .open).mp hopen i
      cases h : d.kindAt i
      · exact (hi h).elim
      · rfl
  · intro h
    simp only [kindCount]
    simp_rw [h]
    simp

/-- An open ear decomposition has as many open ears as steps. -/
@[simp]
theorem IsOpen.openEarCount_eq_length {d : G.EarDecomposition H} (hd : d.IsOpen) :
    d.openEarCount = d.length :=
  (d.kindCount_eq_length_iff .open).mpr hd.kindAt_eq_open

/-- An open ear decomposition has no closed ears. -/
@[simp]
theorem IsOpen.closedEarCount_eq_zero {d : G.EarDecomposition H} (hd : d.IsOpen) :
    d.closedEarCount = 0 :=
  (d.kindCount_eq_zero_iff .closed).mpr fun i hclosed ↦ by
    rw [hd.kindAt_eq_open i] at hclosed
    exact Graph.EarKind.noConfusion hclosed

/-- A decomposition consisting only of its initial vertex has no ears of either kind. -/
@[simp]
theorem kindCount_vertex (v : V(G)) (k : Graph.EarKind) :
    (vertex v).kindCount k = 0 := by
  simp [kindCount]

/-- A decomposition consisting only of its initial cycle has no ears of either kind. -/
@[simp]
theorem kindCount_cycle {s : α} (walk : G.Walk s s) (hwalk : walk.IsCycle)
    (k : Graph.EarKind) : (cycle walk hwalk).kindCount k = 0 := by
  simp [kindCount]

/-- A one-ear decomposition contributes one exactly to the count of that ear's kind. -/
@[simp]
theorem kindCount_ofEar {s : α} (ear : G.Ear (Graph.noEdge {s} β)) (k : Graph.EarKind) :
    (ofEar ear).kindCount k = if ear.kind = k then 1 else 0 := by
  rw [kindCount]
  simp_rw [kindAt_ofEar]
  simp

/-- Reindexing the final graph does not change the number of ears of either kind. -/
@[simp]
theorem kindCount_copy {H' : Graph α β} (d : G.EarDecomposition H) (h : H = H')
    (k : Graph.EarKind) : (d.copy h).kindCount k = d.kindCount k := by
  subst h
  rw [copy_rfl]

/-- Adjoining an ear increments exactly the count matching the new ear's kind. -/
@[simp]
theorem kindCount_snoc (d : G.EarDecomposition H) (ear : G.Ear H) (k : Graph.EarKind) :
    (d.snoc ear).kindCount k = d.kindCount k + if ear.kind = k then 1 else 0 := by
  unfold kindCount
  let e : Fin (d.snoc ear).length ≃ Fin (d.length + 1) :=
    finCongr (length_snoc d ear)
  calc
    (∑ i : Fin (d.snoc ear).length, if (d.snoc ear).kindAt i = k then 1 else 0) =
        ∑ i : Fin (d.length + 1),
          if (d.snoc ear).kindAt (e.symm i) = k then 1 else 0 := by
      exact Fintype.sum_equiv e _ _ fun i ↦ by simp
    _ = (∑ i : Fin d.length, if d.kindAt i = k then 1 else 0) +
        if ear.kind = k then 1 else 0 := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        have he : e.symm i.castSucc =
            Fin.cast (length_snoc d ear).symm i.castSucc := rfl
        rw [he, kindAt_snoc_castSucc]
      · have he : e.symm (Fin.last d.length) =
            Fin.cast (length_snoc d ear).symm (Fin.last d.length) := rfl
        rw [he, kindAt_snoc_last]

end Graph.EarDecomposition
