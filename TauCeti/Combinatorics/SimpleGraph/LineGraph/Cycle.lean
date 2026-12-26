/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.CycleGraph.Orientation

/-!
# The line graph of a cycle

The edges of a cycle of order at least three form a cycle in the same cyclic order.
The isomorphism sends a vertex to the edge joining it to its successor, so vertex
colourings of the cycle can be transported to edge colourings.
-/

public section

namespace SimpleGraph

open TauCeti TauCeti.DoubledQuiver.Orientation

/-- Identify a cycle with its line graph by sending each vertex to the edge from it to its
cyclic successor. -/
noncomputable def cycleGraphIsoLineGraph (n : ℕ) :
    cycleGraph (n + 3) ≃g (cycleGraph (n + 3)).lineGraph := by
  -- Each vertex is the tail of exactly one dart of the cyclic orientation.
  let toDart : Fin (n + 3) ≃ (cyclicOrientation n).carrier :=
    { toFun i := ⟨⟨(i, i + 1), cycleGraph_adj_add_one (by omega) i⟩,
        mem_cyclicOrientation_iff.mpr rfl⟩
      invFun d := d.val.fst
      left_inv _ := rfl
      right_inv d := Subtype.ext <| Dart.ext _ _ <|
        Prod.ext rfl (mem_cyclicOrientation_iff.mp d.property).symm }
  let edge := toDart.trans (cyclicOrientation n).edgeEquiv
  have hedge (i : Fin (n + 3)) : (edge i : Sym2 (Fin (n + 3))) = s(i, i + 1) :=
    (cyclicOrientation n).coe_edgeEquiv_apply (toDart i)
  refine { edge with map_rel_iff' := ?_ }
  intro i j
  rw [lineGraph_adj_iff_exists, hedge, hedge]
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
    refine ⟨edge.injective.ne h.ne, ?_⟩
    rcases eq_add_one_or_eq_add_one_of_cycleGraph_adj h with rfl | rfl
    · exact ⟨i + 1, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
    · exact ⟨j + 1, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩

/-- The edge associated to a vertex by the isomorphism has that vertex and its cyclic successor
as endpoints. -/
@[simp]
theorem coe_cycleGraphIsoLineGraph_apply (n : ℕ) (i : Fin (n + 3)) :
    (cycleGraphIsoLineGraph n i : Sym2 (Fin (n + 3))) = s(i, i + 1) :=
  (cyclicOrientation n).coe_edgeEquiv_apply _

end SimpleGraph
