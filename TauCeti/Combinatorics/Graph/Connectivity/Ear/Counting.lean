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

/-- The number of open ears in an ear decomposition. -/
abbrev openEarCount (d : G.EarDecomposition H) : ℕ :=
  d.kindCount .open

/-- The number of closed ears in an ear decomposition. -/
abbrev closedEarCount (d : G.EarDecomposition H) : ℕ :=
  d.kindCount .closed

/-- The open and closed ears partition all displayed ears of a decomposition. -/
theorem openEarCount_add_closedEarCount (d : G.EarDecomposition H) :
    d.openEarCount + d.closedEarCount = d.length := by
  change d.kindCount .open + d.kindCount .closed = d.length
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
      congr 3
    _ = _ := by
      rw [Fin.sum_univ_castSucc]
      simp only [kindAt_snoc_castSucc, kindAt_snoc_last]

/-- A one-ear decomposition contains one ear exactly at the kind of its displayed ear. -/
@[simp]
theorem kindCount_ofEar {s : α} (ear : G.Ear (Graph.noEdge {s} β)) (k : EarKind) :
    (ofEar ear).kindCount k = if ear.kind = k then 1 else 0 := by
  rw [kindCount_eq_card_filter]
  by_cases h : ear.kind = k
  · have hfilter :
        (Finset.univ.filter fun i : Fin (ofEar ear).length ↦ (ofEar ear).kindAt i = k) =
          Finset.univ := Finset.filter_eq_self.2 fun i _ ↦ (kindAt_ofEar ear i).trans h
    rw [hfilter]
    simp [h]
  · have hfilter :
        (Finset.univ.filter fun i : Fin (ofEar ear).length ↦ (ofEar ear).kindAt i = k) =
          ∅ := Finset.filter_eq_empty_iff.2 fun i _ hi ↦
            h ((kindAt_ofEar ear i).symm.trans hi)
    rw [hfilter]
    simp [h]

/-- Every displayed ear of an open decomposition contributes to the open-ear count. -/
theorem IsOpen.openEarCount {d : G.EarDecomposition H} (hd : d.IsOpen) :
    d.openEarCount = d.length := by
  change d.kindCount .open = d.length
  have hfilter : (Finset.univ.filter fun i : Fin d.length ↦ d.kindAt i = .open) =
      Finset.univ := Finset.filter_eq_self.2 fun i _ ↦ hd.kindAt_eq_open i
  rw [kindCount_eq_card_filter, hfilter]
  simp

/-- An open ear decomposition has no closed ears. -/
theorem IsOpen.closedEarCount {d : G.EarDecomposition H} (hd : d.IsOpen) :
    d.closedEarCount = 0 := by
  change d.kindCount .closed = 0
  have hfilter : (Finset.univ.filter fun i : Fin d.length ↦ d.kindAt i = .closed) =
      ∅ := Finset.filter_eq_empty_iff.2 fun i _ h ↦
        EarKind.noConfusion ((hd.kindAt_eq_open i).symm.trans h)
  rw [kindCount_eq_card_filter, hfilter]
  simp

variable {α' : Type u'} {β' : Type v'} {G' : Graph α' β'}

/-- Transporting an ear decomposition through a graph isomorphism preserves every kind count. -/
@[simp]
theorem kindCount_mapEarDecomposition (f : Iso G G') (d : G.EarDecomposition H)
    (k : EarKind) : (f.mapEarDecomposition d).kindCount k = d.kindCount k := by
  unfold kindCount
  apply Fintype.sum_equiv (finCongr (f.length_mapEarDecomposition d))
  intro i
  rw [f.kindAt_mapEarDecomposition d]
  congr 3

end EarDecomposition

end Graph
