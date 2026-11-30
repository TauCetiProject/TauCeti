/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Ear.Isomorphism

import Mathlib.Algebra.BigOperators.Fin

/-!
# Counting ears by kind

This file counts the open and closed ears in the finite sequence underlying a multigraph ear
decomposition.  The two counts partition the displayed ears, update by one indicator when an ear
is adjoined, and are invariant under graph isomorphisms.  These counts let arguments distinguish
the two operations in an ear construction without choosing an alternative representation of the
decomposition; the ambient multigraph itself need not be finite.
-/

public section

open scoped BigOperators

universe u v u' v'

namespace Graph

namespace EarDecomposition

variable {α : Type u} {β : Type v} {G H : Graph α β}

/-- The number of displayed ears of kind `k` in an ear decomposition. -/
def kindCount (d : G.EarDecomposition H) (k : EarKind) : ℕ :=
  ∑ i : Fin d.length, if d.kindAt i = k then 1 else 0

/-- The count of a kind is the cardinality of the set of indices carrying that kind. -/
theorem kindCount_eq_card_filter (d : G.EarDecomposition H) (k : EarKind) :
    d.kindCount k = (Finset.univ.filter fun i : Fin d.length ↦ d.kindAt i = k).card := by
  simp only [kindCount, Finset.sum_boole, Nat.cast_id]

/-- A kind has positive count exactly when some displayed ear has that kind. -/
theorem kindCount_pos_iff (d : G.EarDecomposition H) (k : EarKind) :
    0 < d.kindCount k ↔ ∃ i, d.kindAt i = k := by
  rw [kindCount_eq_card_filter, Finset.card_pos]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- A kind has count zero exactly when no displayed ear has that kind. -/
@[simp]
theorem kindCount_eq_zero_iff (d : G.EarDecomposition H) (k : EarKind) :
    d.kindCount k = 0 ↔ ∀ i, d.kindAt i ≠ k := by
  rw [kindCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

/-- The number of open ears in an ear decomposition. -/
abbrev openEarCount (d : G.EarDecomposition H) : ℕ :=
  d.kindCount .open

/-- The number of closed ears in an ear decomposition. -/
abbrev closedEarCount (d : G.EarDecomposition H) : ℕ :=
  d.kindCount .closed

/-- The open and closed ears partition all displayed ears of a decomposition. -/
theorem openEarCount_add_closedEarCount (d : G.EarDecomposition H) :
    d.openEarCount + d.closedEarCount = d.length := by
  simp only [openEarCount, closedEarCount]
  rw [kindCount_eq_card_filter, kindCount_eq_card_filter]
  have hfilter :
      (Finset.univ.filter fun i : Fin d.length ↦ d.kindAt i = .closed) =
        Finset.univ.filter fun i ↦ ¬d.kindAt i = .open := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases h : d.kindAt i <;> decide
  rw [hfilter, Finset.card_filter_add_card_filter_not]
  simp

/-- A decomposition with no displayed ears has no ears of either kind. -/
theorem kindCount_eq_zero_of_length_eq_zero (d : G.EarDecomposition H) (h : d.length = 0)
    (k : EarKind) : d.kindCount k = 0 := by
  simp [kindCount, h]

@[simp]
theorem kindCount_vertex (v : V(G)) (k : EarKind) :
    (vertex v).kindCount k = 0 := by
  simp [kindCount]

@[simp]
theorem kindCount_cycle {s : α} (walk : G.Walk s s) (isCycle : walk.IsCycle) (k : EarKind) :
    (cycle walk isCycle).kindCount k = 0 := by
  simp [kindCount]

/-- Adjoining an ear increments precisely the count of its kind. -/
@[simp]
theorem kindCount_snoc (d : G.EarDecomposition H) (ear : G.Ear H) (k : EarKind) :
    (d.snoc ear).kindCount k = d.kindCount k + if ear.kind = k then 1 else 0 := by
  unfold kindCount
  calc
    _ = ∑ i : Fin (d.length + 1),
        if (d.snoc ear).kindAt (Fin.cast (length_snoc d ear).symm i) = k then 1 else 0 := by
      apply Fintype.sum_equiv (finCongr (length_snoc d ear))
      intro i
      simp [finCongr_apply]
    _ = _ := by
      rw [Fin.sum_univ_castSucc]
      simp only [kindAt_snoc_castSucc, kindAt_snoc_last]

/-- A one-ear decomposition contains one ear exactly at the kind of its displayed ear. -/
@[simp]
theorem kindCount_ofEar {s : α} (ear : G.Ear (Graph.noEdge {s} β)) (k : EarKind) :
    (ofEar ear).kindCount k = if ear.kind = k then 1 else 0 := by
  rw [kindCount]
  simp_rw [kindAt_ofEar]
  simp

/-- Every displayed ear of an open decomposition contributes to the open-ear count. -/
theorem IsOpen.openEarCount_eq_length {d : G.EarDecomposition H} (hd : d.IsOpen) :
    d.openEarCount = d.length := by
  simp only [openEarCount]
  have hfilter : (Finset.univ.filter fun i : Fin d.length ↦ d.kindAt i = .open) =
      Finset.univ := Finset.filter_eq_self.2 fun i _ ↦ hd.kindAt_eq_open i
  rw [kindCount_eq_card_filter, hfilter]
  simp

/-- An open ear decomposition has no closed ears. -/
theorem IsOpen.closedEarCount_eq_zero {d : G.EarDecomposition H} (hd : d.IsOpen) :
    d.closedEarCount = 0 := by
  have hcounts := d.openEarCount_add_closedEarCount
  rw [hd.openEarCount_eq_length] at hcounts
  exact Nat.add_left_cancel (n := d.length) (m := d.closedEarCount) (k := 0)
    (by simpa using hcounts)

/-- Reindexing the final graph of a decomposition preserves every kind count. -/
@[simp]
theorem kindCount_copy {H' : Graph α β} (d : G.EarDecomposition H) (h : H = H')
    (k : EarKind) : (d.copy h).kindCount k = d.kindCount k := by
  subst h
  rw [copy_rfl]

variable {α' : Type u'} {β' : Type v'} {G' : Graph α' β'}

/-- Transporting an ear decomposition through a graph isomorphism preserves every kind count. -/
@[simp]
theorem kindCount_mapEarDecomposition (f : Iso G G') (d : G.EarDecomposition H)
    (k : EarKind) : (f.mapEarDecomposition d).kindCount k = d.kindCount k := by
  unfold kindCount
  apply Fintype.sum_equiv (finCongr (f.length_mapEarDecomposition d))
  intro i
  rw [f.kindAt_mapEarDecomposition d]
  simp [finCongr_apply]

end EarDecomposition

end Graph
