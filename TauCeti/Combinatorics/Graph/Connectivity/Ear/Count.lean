/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Ear.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Counting ears in a multigraph ear decomposition

This file counts the open and closed ears displayed by a multigraph ear decomposition. The two
counts partition the length of the decomposition and behave predictably under copying and adjoining
an ear. In particular, an open ear decomposition has no displayed closed ears.

The definitions follow the ear-decomposition conventions of R. Diestel, *Graph Theory*,
Chapter 3, adapted to multigraphs by retaining edge identities.
-/

public section

universe u v

namespace Graph.EarDecomposition

variable {α : Type u} {β : Type v} {G H : Graph α β}

/-- The number of displayed ears of a given kind in an ear decomposition. -/
def kindCount (d : G.EarDecomposition H) (kind : Graph.EarKind) : ℕ :=
  (Finset.univ.filter fun i => d.kindAt i = kind).card

/-- The number of displayed ears of a given kind is the cardinality of the corresponding filter. -/
theorem kindCount_def (d : G.EarDecomposition H) (kind : Graph.EarKind) :
    d.kindCount kind = (Finset.univ.filter fun i => d.kindAt i = kind).card :=
  (rfl)

/-- The number of displayed ears of one kind is at most the length of the decomposition. -/
theorem kindCount_le_length (d : G.EarDecomposition H) (kind : Graph.EarKind) :
    d.kindCount kind ≤ d.length := by
  simpa [kindCount] using Finset.card_filter_le (Finset.univ : Finset (Fin d.length))
    (fun i ↦ d.kindAt i = kind)

/-- A kind occurs as many times as the length of the decomposition exactly when every displayed
ear has that kind. -/
@[simp]
theorem kindCount_eq_length_iff (d : G.EarDecomposition H) (kind : Graph.EarKind) :
    d.kindCount kind = d.length ↔ ∀ i, d.kindAt i = kind := by
  unfold kindCount
  constructor
  · intro h
    have h' := (Finset.card_filter_eq_iff
      (s := (Finset.univ : Finset (Fin d.length)))).mp (by simpa using h)
    exact fun i ↦ by simpa only [kindAt_eq] using h' i (Finset.mem_univ i)
  · intro h
    have h' := (Finset.card_filter_eq_iff
      (s := (Finset.univ : Finset (Fin d.length)))).mpr (fun i _ ↦ h i)
    simpa using h'

/-- A kind occurs zero times exactly when no displayed ear has that kind. -/
@[simp]
theorem kindCount_eq_zero_iff (d : G.EarDecomposition H) (kind : Graph.EarKind) :
    d.kindCount kind = 0 ↔ ∀ i, d.kindAt i ≠ kind := by
  simp [kindCount]

/-- A kind occurs in the decomposition exactly when its count is positive. -/
@[simp]
theorem kindCount_pos_iff (d : G.EarDecomposition H) (kind : Graph.EarKind) :
    0 < d.kindCount kind ↔ ∃ i, d.kindAt i = kind := by
  rw [Nat.pos_iff_ne_zero, ne_eq, kindCount_eq_zero_iff]
  simp

/-- A decomposition consisting only of one vertex has no displayed ears. -/
@[simp]
theorem kindCount_vertex (v : V(G)) (kind : Graph.EarKind) :
    (vertex v).kindCount kind = 0 := by
  simp [kindCount]

/-- A decomposition consisting only of one cycle has no displayed ears. -/
@[simp]
theorem kindCount_cycle {s : α} (walk : G.Walk s s) (isCycle : walk.IsCycle)
    (kind : Graph.EarKind) : (cycle walk isCycle).kindCount kind = 0 := by
  simp [kindCount]

/-- A single-ear decomposition contains one ear exactly when its kind is the specified kind. -/
@[simp]
theorem kindCount_ofEar {s : α} (ear : G.Ear (Graph.noEdge {s} β))
    (kind : Graph.EarKind) :
    (ofEar ear).kindCount kind = if ear.kind = kind then 1 else 0 := by
  rw [kindCount_def]
  simp_rw [kindAt_ofEar]
  by_cases h : ear.kind = kind <;> simp [h]

/-- Copying an ear decomposition does not change the number of ears of either kind. -/
@[simp]
theorem kindCount_copy {H' : Graph α β} (d : G.EarDecomposition H) (h : H = H')
    (kind : Graph.EarKind) : (d.copy h).kindCount kind = d.kindCount kind := by
  subst H'
  simp

/-- Adjoining an ear increases the count of its kind by one and leaves the other count fixed. -/
@[simp]
theorem kindCount_snoc (d : G.EarDecomposition H) (ear : G.Ear H)
    (kind : Graph.EarKind) :
    (d.snoc ear).kindCount kind =
      d.kindCount kind + if ear.kind = kind then 1 else 0 := by
  rw [kindCount, kindCount]
  calc
    _ = ∑ i, if (d.snoc ear).kindAt i = kind then 1 else 0 := by simp
    _ = ∑ i : Fin (d.length + 1),
        if (d.snoc ear).kindAt (Fin.cast (length_snoc d ear).symm i) = kind then 1 else 0 := by
      simpa only [finCongr_apply, Fin.cast_cast, Fin.cast_eq_self] using
        (finCongr (length_snoc d ear)).sum_comp
        (fun i : Fin (d.length + 1) ↦
          if (d.snoc ear).kindAt (Fin.cast (length_snoc d ear).symm i) = kind then 1 else 0)
    _ = (∑ i, if d.kindAt i = kind then 1 else 0) +
        if ear.kind = kind then 1 else 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [kindAt_snoc_castSucc, kindAt_snoc_last]
    _ = _ := by simp

/-- The open-ear and closed-ear counts add to the total number of displayed ears. -/
theorem kindCount_open_add_kindCount_closed (d : G.EarDecomposition H) :
    d.kindCount .open + d.kindCount .closed = d.length := by
  rw [kindCount, kindCount]
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin d.length ↦ d.kindAt i = .open)
  have hkind : ∀ i : Fin d.length, (¬d.kindAt i = .open) ↔ d.kindAt i = .closed := by
    intro i
    cases d.kindAt i <;> simp
  simpa only [hkind, Finset.card_univ, Fintype.card_fin] using h

/-- Every displayed ear in an open ear decomposition is counted as open. -/
@[simp]
theorem IsOpen.kindCount_open {d : G.EarDecomposition H} (hd : d.IsOpen) :
    d.kindCount .open = d.length := by
  rw [kindCount_eq_length_iff]
  exact hd.kindAt_eq_open

/-- An open ear decomposition has no closed displayed ears. -/
@[simp]
theorem IsOpen.kindCount_closed {d : G.EarDecomposition H} (hd : d.IsOpen) :
    d.kindCount .closed = 0 := by
  rw [kindCount_eq_zero_iff]
  intro i
  rw [hd.kindAt_eq_open]
  exact Graph.EarKind.noConfusion

end Graph.EarDecomposition
