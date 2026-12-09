/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.StructureConstant

/-!
# Root strings and structure constants at simple roots

For two distinct nodes `i` and `j` of a Dynkin type, the root string of the simple root `α_i`
through the simple root `α_j` of the pinned simply connected root datum starts at `α_j`, because
`α_j - α_i` is not a root, and it has length `-⟨α_j, α_i^∨⟩`, an entry of the Cartan matrix. This
file records the string, the reflection of one simple root in another, and the resulting value
`N_{α_i,α_j} = ±1` of the structure constant of the pinned Chevalley system at two simple roots
joined in the Dynkin diagram.

## Main results

* `TauCeti.DynkinType.chainBotCoeff_simpleIndex`: the `α_i`-string through `α_j` starts at `α_j`.
* `TauCeti.DynkinType.root_simpleIndex_add_nsmul_mem_range_iff`: `α_j + n α_i` is a root exactly
  when `n ≤ -⟨α_j, α_i^∨⟩`.
* `TauCeti.DynkinType.root_reflectionPerm_simpleIndex_simpleIndex`:
  `s_i α_j = α_j - ⟨α_j, α_i^∨⟩ α_i`.
* `TauCeti.DynkinType.structureConstant_simpleIndex_eq_one_or_eq_neg_one`: `N_{α_i,α_j} = ±1`
  for nodes joined in the Dynkin diagram.

## References

* N. Bourbaki, *Groupes et algèbres de Lie*, Chapitre VI, §1, no. 1.3 for root strings and no. 1.5
  for bases.
* R. W. Carter, *Simple Groups of Lie Type*, Theorem 4.2.1 for the structure constants.
-/

public section

namespace TauCeti.DynkinType

variable {t : DynkinType} {ht : t.Valid} {i j : Fin t.rank}

/-- The root string of one simple root through another starts at the latter: `α_j - α_i` is not
a root. -/
@[simp]
theorem chainBotCoeff_simpleIndex (i j : Fin t.rank) :
    (t.simplyConnectedRootDatum ht).chainBotCoeff (t.simpleIndex ht i) (t.simpleIndex ht j) =
      0 := by
  have h := RootPairing.Base.chainBotCoeff_eq_zero
    (i := t.simpleSupportEquivSimplyConnectedBase ht i)
    (j := t.simpleSupportEquivSimplyConnectedBase ht j)
  rwa [coe_simpleSupportEquivSimplyConnectedBase_apply,
    coe_simpleSupportEquivSimplyConnectedBase_apply] at h

/-- **Root strings through simple roots.** For distinct nodes `i` and `j`, the vector
`α_j + n α_i` is a root exactly when `n ≤ -⟨α_j, α_i^∨⟩`. -/
theorem root_simpleIndex_add_nsmul_mem_range_iff (hij : i ≠ j) (n : ℕ) :
    (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht j) +
          n • (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i) ∈
        Set.range (t.simplyConnectedRootDatum ht).root ↔
      (n : ℤ) ≤ -t.cartanMatrix j i := by
  have hne : t.simpleSupportEquivSimplyConnectedBase ht i ≠
      t.simpleSupportEquivSimplyConnectedBase ht j :=
    (t.simpleSupportEquivSimplyConnectedBase ht).injective.ne hij
  have hli := (t.simplyConnectedBase ht).linearIndependent_pair_of_ne hne
  have htop := RootPairing.Base.chainTopCoeff_eq_of_ne hne
  simp only [coe_simpleSupportEquivSimplyConnectedBase_apply, pairingIn_simpleIndex] at hli htop
  rw [RootPairing.root_add_nsmul_mem_range_iff_le_chainTopCoeff hli, ← htop, Nat.cast_le]

/-- The reflection of the simple root `α_j` in the simple root `α_i` is
`α_j - ⟨α_j, α_i^∨⟩ α_i`. -/
theorem root_reflectionPerm_simpleIndex_simpleIndex (i j : Fin t.rank) :
    (t.simplyConnectedRootDatum ht).root
        ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i)
          (t.simpleIndex ht j)) =
      (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht j) -
        t.cartanMatrix j i • (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i) := by
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root, pairing_simpleIndex]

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
