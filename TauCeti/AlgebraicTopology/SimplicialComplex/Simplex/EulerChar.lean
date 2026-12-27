/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.EulerPoincare
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Euler characteristics of a simplex and its boundary

The simplex on a nonempty vertex set has Euler characteristic `1`. Its boundary has Euler
characteristic `1 + (-1) ^ #V`.
-/

public section

namespace PreAbstractSimplicialComplex

variable {ι : Type*}

/-- The simplex on a nonempty vertex set has Euler characteristic `1`. -/
@[simp]
theorem eulerChar_simplex {V : Finset ι} (hV : V.Nonempty) : (simplex V).eulerChar = 1 := by
  classical
  have hfaces : (simplex V).faces = ↑(V.powerset.erase ∅) := by
    ext τ
    rw [mem_faces, mem_simplex, Finset.mem_coe, Finset.mem_erase, Finset.mem_powerset,
      ← Finset.ne_empty_iff_nonempty]
  rw [eulerChar_def, hfaces, finsum_mem_coe_finset,
    Finset.sum_erase_eq_sub (Finset.empty_mem_powerset V)]
  simp_rw [pow_succ]
  rw [← Finset.sum_mul, Finset.sum_powerset_neg_one_pow_card_of_nonempty hV]
  simp

/-- The boundary of the simplex on a nonempty vertex set `V` has Euler characteristic
`1 + (-1) ^ #V`: `2` for an even-dimensional sphere `∂Δ^(2k+1)`, `0` for an odd-dimensional one. -/
@[simp]
theorem eulerChar_simplexBoundary {V : Finset ι} (hV : V.Nonempty) :
    (simplexBoundary V).eulerChar = 1 + (-1) ^ V.card := by
  classical
  have hfaces : (simplexBoundary V).faces = ↑((V.powerset.erase ∅).erase V) := by
    ext τ
    rw [mem_faces, mem_simplexBoundary, Finset.mem_coe, Finset.mem_erase, Finset.mem_erase,
      Finset.mem_powerset, ← Finset.ne_empty_iff_nonempty, Finset.ssubset_iff_subset_ne]
    tauto
  have hVmem : V ∈ V.powerset.erase ∅ :=
    Finset.mem_erase.mpr ⟨hV.ne_empty, Finset.mem_powerset_self V⟩
  rw [eulerChar_def, hfaces, finsum_mem_coe_finset, Finset.sum_erase_eq_sub hVmem,
    Finset.sum_erase_eq_sub (Finset.empty_mem_powerset V)]
  simp_rw [pow_succ]
  rw [← Finset.sum_mul, Finset.sum_powerset_neg_one_pow_card_of_nonempty hV]
  simp

end PreAbstractSimplicialComplex
