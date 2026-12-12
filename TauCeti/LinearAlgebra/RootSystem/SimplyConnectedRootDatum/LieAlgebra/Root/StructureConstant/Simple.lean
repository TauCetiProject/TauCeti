/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.StructureConstant

/-!
# Structure constants at simple roots

For two distinct nodes `i` and `j` of a Dynkin type joined in the Dynkin diagram, the sum
`α_i + α_j` of the two simple roots of the pinned simply connected root datum is a root, and the
root string of `α_i` through `α_j` starts at `α_j`, because `α_j - α_i` is not a root
(`TauCeti.DynkinType.chainBotCoeff_simpleIndex`). This file records the resulting value
`N_{α_i,α_j} = ±1` of the structure constant of the pinned Chevalley system at the two simple
roots.

## Main results

* `TauCeti.DynkinType.structureConstant_simpleIndex_eq_one_or_eq_neg_one`: `N_{α_i,α_j} = ±1`
  for nodes joined in the Dynkin diagram.

## References

* R. W. Carter, *Simple Groups of Lie Type*, Theorem 4.2.1 for the structure constants.
-/

public section

namespace TauCeti.DynkinType

variable {t : DynkinType} {ht : t.Valid} {i j : Fin t.rank}

/-- **Structure constants at simple roots.** If two distinct nodes `i` and `j` are joined in the
Dynkin diagram, then `α_i + α_j` is a root and `N_{α_i,α_j} = ±1`. -/
theorem structureConstant_simpleIndex_eq_one_or_eq_neg_one (hij : i ≠ j)
    (h : t.cartanMatrix j i ≠ 0) :
    t.structureConstant ht (t.simpleIndex ht i) (t.simpleIndex ht j) = 1 ∨
      t.structureConstant ht (t.simpleIndex ht i) (t.simpleIndex ht j) = -1 := by
  have hle := t.cartanMatrix_apply_le_zero_of_ne hij.symm
  have hmem : (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i) +
      (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht j) ∈
        Set.range (t.simplyConnectedRootDatum ht).root := by
    have h1 := (root_simpleIndex_add_nsmul_mem_range_iff (ht := ht) hij 1).2 (by omega)
    rwa [one_smul, add_comm] at h1
  simpa using structureConstant_eq_natCast_or_eq_neg_natCast hmem

end TauCeti.DynkinType
