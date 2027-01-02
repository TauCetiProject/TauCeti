/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Digraph.Acyclic

/-!
# Examples: parents, ancestors and descendants in small digraphs

Worked values of `Digraph.IsAcyclic`, `Digraph.parents`, `Digraph.descendants`,
`Digraph.ancestors` and `Digraph.IsAncestral`.

* The chain `0 → 1 → 2` (`chain`) is acyclic; `descendants chain 0` and `ancestors chain {2}` are
  all three vertices, and `parents chain 2 = {1}`.
* A loop is a cycle: the digraph with one vertex and a loop at it (`loop`) is not acyclic.
* The two-cycle `0 → 1 → 0` (`twoCycle`) is not acyclic. Every vertex is a descendant of `0`, so
  `0` has no non-descendants, while `1` is an ancestor of `0`. So the set consisting of `0` and its
  non-descendants is not ancestral: the acyclicity hypothesis of
  `Digraph.IsAcyclic.isAncestral_insert_sdiff_descendants` cannot be dropped.
-/

public section

open Finset Relation

namespace TauCeti.Examples.Digraph

/-- The chain `0 → 1 → 2`: an arrow from `i` to `i + 1`. -/
def chain : Digraph (Fin 3) where
  Adj i j := j.val = i.val + 1

instance : DecidableRel chain.Adj := fun i j ↦ inferInstanceAs (Decidable (j.val = i.val + 1))

/-- The digraph with one vertex and a loop at it. -/
def loop : Digraph (Fin 1) where
  Adj _ _ := True

/-- The two-cycle `0 → 1 → 0`: an arrow between any two distinct vertices of `Fin 2`. -/
def twoCycle : Digraph (Fin 2) where
  Adj i j := i ≠ j

/-- Every vertex of the chain `0 → 1 → 2` is reachable from `0`. -/
theorem reflTransGen_chain_zero (j : Fin 3) : ReflTransGen chain.Adj 0 j := by
  have h01 : chain.Adj 0 1 := rfl
  have h12 : chain.Adj 1 2 := rfl
  fin_cases j
  · exact .refl
  · exact .single h01
  · exact .tail (.single h01) h12

/-- The chain `0 → 1 → 2` is acyclic: its arrows increase the vertex. -/
theorem isAcyclic_chain : chain.IsAcyclic :=
  Digraph.isAcyclic_iff_exists_isStrictTotalOrder.2
    ⟨(· < ·), inferInstance, fun i j h ↦ by simp only [chain] at h; omega⟩

theorem descendants_chain_zero : chain.descendants 0 = univ := by
  ext j
  simpa using reflTransGen_chain_zero j

theorem ancestors_chain_two : chain.ancestors {2} = univ := by
  ext i
  simp only [Digraph.mem_ancestors_singleton, mem_univ, iff_true]
  have h01 : chain.Adj 0 1 := rfl
  have h12 : chain.Adj 1 2 := rfl
  fin_cases i
  · exact .tail (.single h01) h12
  · exact .single h12
  · exact .refl

theorem parents_chain_two : chain.parents 2 = {1} := by
  ext i
  rw [Digraph.mem_parents, mem_singleton]
  fin_cases i <;> simp [chain]

/-- A loop is a cycle of length one. -/
theorem not_isAcyclic_loop : ¬loop.IsAcyclic :=
  fun h ↦ h.not_adj_self 0 trivial

/-- The two-cycle `0 → 1 → 0` is not acyclic. -/
theorem not_isAcyclic_twoCycle : ¬twoCycle.IsAcyclic :=
  fun h ↦ h.not_adj_of_adj (u := 0) (v := 1) (by simp [twoCycle]) (by simp [twoCycle])

/-- In the two-cycle, `0` has no non-descendants. -/
theorem descendants_twoCycle_zero : twoCycle.descendants 0 = univ := by
  ext j
  simp only [Digraph.mem_descendants, mem_univ, iff_true]
  fin_cases j
  · exact .refl
  · exact .single (by simp [twoCycle])

/-- In the two-cycle, both vertices are ancestors of `0`. -/
theorem ancestors_twoCycle_zero : twoCycle.ancestors {0} = univ := by
  ext i
  simp only [Digraph.mem_ancestors_singleton, mem_univ, iff_true]
  fin_cases i
  · exact .refl
  · exact .single (by simp [twoCycle])

/-- In the two-cycle, the set consisting of `0` and its non-descendants is not ancestral, so the
acyclicity hypothesis of `Digraph.IsAcyclic.isAncestral_insert_sdiff_descendants` is needed. -/
theorem not_isAncestral_twoCycle :
    ¬twoCycle.IsAncestral (insert 0 (univ \ twoCycle.descendants 0)) := by
  rw [descendants_twoCycle_zero, Finset.sdiff_self, insert_empty, Digraph.isAncestral_def,
    ancestors_twoCycle_zero]
  intro h
  simpa using congrArg (1 ∈ ·) h

end TauCeti.Examples.Digraph
