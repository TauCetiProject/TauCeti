/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.GraverBasis.TwoWayTable
import Mathlib.Data.Set.Card
import TauCeti.Combinatorics.GraverBasis.Unimodular

/-!
# The circuits of small two-way tables

* The margin matrix of `2 × 3` tables has six circuits, the moves `±(1, -1, 0; -1, 1, 0)`,
  `±(1, 0, -1; -1, 0, 1)` and `±(0, 1, -1; 0, -1, 1)`, and these form its Graver basis.
* For `3 × 3` tables, the move `(1, 0, -1; -1, 1, 0; 0, -1, 1)` along a cycle of length six is a
  circuit, so moves that change four cells in two rows and two columns are not enough.
-/

public section

open Function Matrix

namespace TauCeti.Examples.TwoWayTable

/-- The margin matrix of `2 × 3` tables has exactly six circuits. -/
theorem ncard_circuits_two_by_three : (tableMarginMatrix (Fin 2) (Fin 3) ℤ).circuits.ncard = 6 := by
  have h : (tableMarginMatrix (Fin 2) (Fin 3) ℤ).circuits =
      ((Finset.univ.offDiag : Finset (Fin 3 × Fin 3)).image fun b =>
        tableCycle ![(0 : Fin 2), 1] ![b.1, b.2] : Finset (Fin 2 × Fin 3 → ℤ)) := by
    ext c
    rw [← isTotallyUnimodular_tableMarginMatrix.graverBasis_eq_circuits,
      mem_graverBasis_tableMarginMatrix_fin_two_iff]
    simp [eq_comm]
  rw [h, Set.ncard_coe_finset]
  simp only [tableCycle_cons_cons]
  decide

-- The six circuits are also the Graver elements.
example : (tableMarginMatrix (Fin 2) (Fin 3) ℤ).graverBasis =
    (tableMarginMatrix (Fin 2) (Fin 3) ℤ).circuits :=
  isTotallyUnimodular_tableMarginMatrix.graverBasis_eq_circuits

-- The cycle of length six through the rows `0, 1, 2` and the columns `0, 1, 2`.
example : uncurry !![1, 0, -1; -1, 1, 0; 0, -1, 1] ∈
    (tableMarginMatrix (Fin 3) (Fin 3) ℤ).circuits := by
  convert tableCycle_mem_circuits (i := (id : Fin 3 → Fin 3)) (j := (id : Fin 3 → Fin 3))
    (by decide) injective_id injective_id
  ext p
  rw [tableCycle_apply]
  revert p
  decide

end TauCeti.Examples.TwoWayTable
