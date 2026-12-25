/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# The line graph of a cycle

The edges of a cycle of order at least three form a cycle in the same cyclic order.
The isomorphism sends a vertex to the edge joining it to its successor, so vertex
colourings of the cycle can be transported to edge colourings.
-/

public section

namespace SimpleGraph

open TauCeti

/-- Identify a cycle with its line graph by sending each vertex to the edge from it to its
cyclic successor. -/
noncomputable def cycleGraphIsoLineGraph (n : ℕ) :
    cycleGraph (n + 3) ≃g (cycleGraph (n + 3)).lineGraph := by
  let edge (i : Fin (n + 3)) : (cycleGraph (n + 3)).edgeSet :=
    ⟨s(i, i + 1), cycleGraph_adj_add_one (by omega) i⟩
  have hinj : Function.Injective edge := by
    intro i j h
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨hij, _⟩ | ⟨hij, hji⟩
    · exact hij
    · -- Reversing the endpoints would make two successor steps return to the start.
      have htwo : i + (1 + 1) = i := by rw [← add_assoc, hji, ← hij]
      have hzero : (1 + 1 : Fin (n + 3)) = 0 := add_left_cancel (htwo.trans (add_zero i).symm)
      have hval := congrArg Fin.val hzero
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < n + 3)] at hval
  have hsurj : Function.Surjective edge := by
    rintro ⟨⟨i, j⟩, hij⟩
    have hadj : (cycleGraph (n + 3)).Adj i j := hij
    rcases eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · exact ⟨i, rfl⟩
    · exact ⟨j, Subtype.ext Sym2.eq_swap⟩
  refine { Equiv.ofBijective edge ⟨hinj, hsurj⟩ with map_rel_iff' := ?_ }
  intro i j
  rw [lineGraph_adj_iff_exists]
  constructor
  · rintro ⟨hne, x, hx, hy⟩
    have hij : i ≠ j := fun h ↦ hne (congrArg edge h)
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with h | h
    · exact (hij h).elim
    · rw [h]
      exact (cycleGraph_adj_add_one (by omega) j).symm
    · rw [← h]
      exact cycleGraph_adj_add_one (by omega) i
    · exact (hij (add_right_cancel h)).elim
  · intro h
    refine ⟨hinj.ne h.ne, ?_⟩
    rcases eq_add_one_or_eq_add_one_of_cycleGraph_adj h with rfl | rfl
    · exact ⟨i + 1, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
    · exact ⟨j + 1, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩

/-- The edge associated to a vertex by the isomorphism has that vertex and its cyclic successor
as endpoints. -/
@[simp]
theorem coe_cycleGraphIsoLineGraph_apply (n : ℕ) (i : Fin (n + 3)) :
    (cycleGraphIsoLineGraph n i : Sym2 (Fin (n + 3))) = s(i, i + 1) :=
  (rfl)

end SimpleGraph
