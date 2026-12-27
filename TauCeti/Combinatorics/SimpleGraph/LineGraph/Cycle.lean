/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# The line graph of a cycle

For `n ≥ 3` the line graph of the cycle graph `C_n` is again `C_n`. The vertex `i` of `C_n`
corresponds to the edge from `i` to the next vertex `finRotate n i` around the cycle; two such
edges meet exactly when they come from consecutive vertices.

The hypothesis `3 ≤ n` cannot be dropped: `C_2` has two vertices and one edge, and `C_1` has one
vertex and no edge.

## Main definitions

* `TauCeti.cycleGraphIsoLineGraph`: for `n ≥ 3`, `C_n` is isomorphic to its line graph, the
  vertex `i` going to the edge `s(i, finRotate n i)`.

## Main results

* `TauCeti.coe_cycleGraphIsoLineGraph_apply`, `TauCeti.cycleGraphIsoLineGraph_symm_apply_mk`: the
  isomorphism sends `i` to the edge `s(i, i + 1)`.
-/

public section

open SimpleGraph

namespace TauCeti

variable {n : ℕ}

/-- The edges of the cycle leaving consecutive vertices: the vertex `i` gives the edge from `i`
to `finRotate n i`. -/
private def cycleGraphSuccEdge (hn : 3 ≤ n) (i : Fin n) : (cycleGraph n).edgeSet :=
  ⟨s(i, finRotate n i), cycleGraph_adj_finRotate (by omega) i⟩

/-- For `n ≥ 3`, distinct vertices leave along distinct edges. -/
private theorem injective_cycleGraphSuccEdge (hn : 3 ≤ n) :
    Function.Injective (cycleGraphSuccEdge hn) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  intro i j h
  replace h := congrArg Subtype.val h
  simp only [cycleGraphSuccEdge, Sym2.eq_iff, Fin.ext_iff, coe_finRotate, Fin.val_last] at h ⊢
  grind

/-- For `n ≥ 3`, the edges `s(i, finRotate n i)` and `s(j, finRotate n j)` meet exactly when `i`
and `j` are equal or adjacent in the cycle. -/
private theorem exists_mem_cycleGraphSuccEdge_iff (hn : 3 ≤ n) (i j : Fin n) :
    (∃ v, v ∈ (cycleGraphSuccEdge hn i : Sym2 (Fin n)) ∧
      v ∈ (cycleGraphSuccEdge hn j : Sym2 (Fin n))) ↔ i = j ∨ (cycleGraph n).Adj i j := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [cycleGraphSuccEdge, Sym2.mem_iff, or_and_right, exists_or, exists_eq_left]
  simp only [cycleGraph_adj_iff_val (by omega : k + 1 ≠ 1), Fin.ext_iff, coe_finRotate,
    Fin.val_last]
  grind

/-- For `n ≥ 3`, every edge of the cycle leaves one of its endpoints towards the next vertex. -/
private theorem surjective_cycleGraphSuccEdge (hn : 3 ≤ n) :
    Function.Surjective (cycleGraphSuccEdge hn) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rintro ⟨e, he⟩
  induction e using Sym2.ind with | _ u v
  have hu := u.isLt
  have hv := v.isLt
  rw [mem_edgeSet, cycleGraph_adj_iff_val (by omega)] at he
  have key (a b : Fin (k + 1)) (h : (b : ℕ) = if (a : ℕ) = k then 0 else (a : ℕ) + 1) :
      ∃ i, (cycleGraphSuccEdge hn i : Sym2 (Fin (k + 1))) = s(a, b) := by
    refine ⟨a, congrArg (s(a, ·)) (Fin.ext ?_)⟩
    simpa only [coe_finRotate, Fin.ext_iff, Fin.val_last] using h.symm
  obtain ⟨i, hi⟩ : ∃ i, (cycleGraphSuccEdge hn i : Sym2 (Fin (k + 1))) = s(u, v) := by
    rcases he with he | he | he | he
    · exact key u v (by split_ifs <;> omega)
    · exact (key v u (by split_ifs <;> omega)).imp fun _ h ↦ h.trans Sym2.eq_swap
    · exact (key v u (by split_ifs <;> omega)).imp fun _ h ↦ h.trans Sym2.eq_swap
    · exact key u v (by split_ifs <;> omega)
  exact ⟨i, Subtype.ext hi⟩

/-- **The line graph of a cycle is a cycle.** For `n ≥ 3`, the cycle graph `C_n` is isomorphic to
its line graph: the vertex `i` corresponds to the edge from `i` to the next vertex
`finRotate n i`. -/
noncomputable def cycleGraphIsoLineGraph (hn : 3 ≤ n) :
    cycleGraph n ≃g (cycleGraph n).lineGraph :=
  RelIso.ofBijective (cycleGraphSuccEdge hn)
    ⟨injective_cycleGraphSuccEdge hn, surjective_cycleGraphSuccEdge hn⟩
    fun {i j} ↦ by
      rw [lineGraph_adj_iff_exists, Ne, (injective_cycleGraphSuccEdge hn).eq_iff,
        exists_mem_cycleGraphSuccEdge_iff]
      have := (cycleGraph n).ne_of_adj (a := i) (b := j)
      tauto

@[simp]
theorem coe_cycleGraphIsoLineGraph_apply [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (cycleGraphIsoLineGraph hn i : Sym2 (Fin n)) = s(i, i + 1) :=
  congrArg (s(i, ·)) (finRotate_apply i)

@[simp]
theorem cycleGraphIsoLineGraph_symm_apply_mk [NeZero n] (hn : 3 ≤ n) (i : Fin n)
    (h : s(i, i + 1) ∈ (cycleGraph n).edgeSet) :
    (cycleGraphIsoLineGraph hn).symm ⟨s(i, i + 1), h⟩ = i := by
  rw [RelIso.symm_apply_eq]
  exact Subtype.ext (coe_cycleGraphIsoLineGraph_apply hn i).symm

end TauCeti
