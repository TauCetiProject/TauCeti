/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.TypeA.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.SplitTitsSystem

/-!
# The split Tits system on the Steinberg fixed points of `A_r(q)`

The fixed points `H` of the Steinberg map of the untwisted family `A_r(q)` are the finite special
linear group `SL_{r+1}(𝔽_q)`, by `TauCeti.TypeALieIndex.specialLinearEquivFixedPoints`. For `q > 2`
the standard split Tits system `TauCeti.slSplitTitsSystem` of that matrix group pulls back along
this identification to a split Tits system on `H`. Its subgroups `B_H`, `N_H` and `U_H` are the
fixed points whose matrices are upper triangular, monomial and upper unitriangular, and
`B_H ∩ N_H` corresponds to the diagonal torus.

The properties of the standard split Tits system that Tits's simplicity criterion
`TauCeti.SplitTitsSystem.isSimpleGroup_derivedCentralQuotient` asks of the Tits system transport
with it: the Weyl group is irreducible, the normal core `Z_H = ⋂ h B_H h⁻¹` meets `U_H`
trivially, and `U_H ≠ 1`.

The hypothesis `q > 2` makes the unit group of `𝔽_q` nontrivial, which the standard Tits system
of `SL_{r+1}` uses to identify the monomial matrices with the normalizer of the diagonal torus.
It excludes exactly the groups `A_r(2)` with `r ≥ 2`, whose diagonal torus is trivial.

## Main declarations

* `TauCeti.TypeALieIndex.splitTitsSystemOfA`: the split Tits system on the Steinberg fixed points
  of `A_r(q)`, for `q > 2`.
* `TauCeti.TypeALieIndex.mem_splitTitsSystemOfA_subgroupB_iff`,
  `TauCeti.TypeALieIndex.mem_splitTitsSystemOfA_subgroupN_iff` and
  `TauCeti.TypeALieIndex.mem_splitTitsSystemOfA_subgroupU_iff`: its `B`, `N` and `U` are the
  fixed points with upper-triangular, monomial and upper-unitriangular matrices.
* `TauCeti.TypeALieIndex.isIrreducible_splitTitsSystemOfA`: its Weyl group is irreducible.
* `TauCeti.TypeALieIndex.normalCore_inf_splitTitsSystemOfA_subgroupU`: the normal core of `B`
  meets `U` trivially.
* `TauCeti.TypeALieIndex.splitTitsSystemOfA_subgroupU_ne_bot`: `U` is nontrivial.

## References

* R. W. Carter, *Simple Groups of Lie Type* (1972), Chapters 8 and 11.
* R. Steinberg, *Lectures on Chevalley Groups*, Sections 3 and 4.
-/

public section

noncomputable section

open Matrix

namespace TauCeti.TypeALieIndex

/-- The coefficient field `𝔽_q` of `A_r(q)` has a nontrivial unit group when `q > 2`. -/
theorem nontrivial_units_galoisField (r : ℕ) (q : PrimePower)
    (hv : (LieTypeIndex.A r q).Valid) (hq : 2 < q.card) :
    Nontrivial
      (GaloisField (ofA r q hv).val.characteristic (ofA r q hv).val.fieldExponent)ˣ := by
  have hcard : Nat.card
      (GaloisField (ofA r q hv).val.characteristic (ofA r q hv).val.fieldExponent) = q.card := by
    simp [ValidLieTypeIndex.characteristic, ValidLieTypeIndex.fieldExponent,
      GaloisField.card _ _ q.exponent_pos.ne']
  apply Finite.one_lt_card_iff_nontrivial.mp
  rw [Nat.card_units, hcard]
  omega

/-- **The split Tits system on the Steinberg fixed points of `A_r(q)`**, for `q > 2`: the
pullback of the standard split Tits system of `SL_{r+1}(𝔽_q)` along the identification
`TauCeti.TypeALieIndex.specialLinearEquivFixedPoints` of the fixed points with that matrix
group. -/
def splitTitsSystemOfA (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.A r q).Valid)
    (hq : 2 < q.card) : SplitTitsSystem (ofA r q hv).FixedPoints :=
  (@slSplitTitsSystem
    (GaloisField (ofA r q hv).val.characteristic (ofA r q hv).val.fieldExponent) _
    (nontrivial_units_galoisField r q hv hq) (ofA r q hv).val.rank).comap
      (specialLinearEquivFixedPoints r q hv).symm

variable (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.A r q).Valid) (hq : 2 < q.card)

/-- The split Tits system on the Steinberg fixed points of `A_r(q)` is the pullback of the
standard split Tits system of `SL_{r+1}(𝔽_q)`. -/
theorem splitTitsSystemOfA_def :
    splitTitsSystemOfA r q hv hq =
      (@slSplitTitsSystem
        (GaloisField (ofA r q hv).val.characteristic (ofA r q hv).val.fieldExponent) _
        (nontrivial_units_galoisField r q hv hq) (ofA r q hv).val.rank).comap
          (specialLinearEquivFixedPoints r q hv).symm :=
  (rfl)

/-- A Steinberg fixed point of `A_r(q)` lies in the `B` subgroup of the split Tits system exactly
when its matrix in `SL_{r+1}(𝔽_q)` is upper triangular. -/
@[simp]
theorem mem_splitTitsSystemOfA_subgroupB_iff {x : (ofA r q hv).FixedPoints} :
    x ∈ (splitTitsSystemOfA r q hv hq).subgroupB ↔
      Matrix.IsUpperTriangular ((specialLinearEquivFixedPoints r q hv).symm x :
        Matrix (Fin ((ofA r q hv).val.rank + 1)) (Fin ((ofA r q hv).val.rank + 1))
          (GaloisField (ofA r q hv).val.characteristic (ofA r q hv).val.fieldExponent)) := by
  have := nontrivial_units_galoisField r q hv hq
  rw [splitTitsSystemOfA_def, SplitTitsSystem.comap_subgroupB, Subgroup.mem_comap,
    slSplitTitsSystem_toTitsSystem]
  exact mem_slTitsSystem_subgroupB_iff _ _

/-- A Steinberg fixed point of `A_r(q)` lies in the `N` subgroup of the split Tits system exactly
when its matrix in `SL_{r+1}(𝔽_q)` normalizes the diagonal torus of `GL_{r+1}(𝔽_q)`, that is,
when it is a monomial matrix. -/
@[simp]
theorem mem_splitTitsSystemOfA_subgroupN_iff {x : (ofA r q hv).FixedPoints} :
    x ∈ (splitTitsSystemOfA r q hv hq).subgroupN ↔
      SpecialLinearGroup.toGL ((specialLinearEquivFixedPoints r q hv).symm x) ∈
        Subgroup.normalizer (diagonalTorus
          (GaloisField (ofA r q hv).val.characteristic (ofA r q hv).val.fieldExponent)
          ((ofA r q hv).val.rank + 1) : Set (GL (Fin ((ofA r q hv).val.rank + 1))
            (GaloisField (ofA r q hv).val.characteristic (ofA r q hv).val.fieldExponent))) := by
  have := nontrivial_units_galoisField r q hv hq
  rw [splitTitsSystemOfA_def, SplitTitsSystem.comap_subgroupN, Subgroup.mem_comap,
    slSplitTitsSystem_toTitsSystem, slTitsSystem_subgroupN, Subgroup.mem_comap]
  rfl

/-- A Steinberg fixed point of `A_r(q)` lies in the `U` subgroup of the split Tits system exactly
when its matrix in `SL_{r+1}(𝔽_q)` is upper unitriangular. -/
@[simp]
theorem mem_splitTitsSystemOfA_subgroupU_iff {x : (ofA r q hv).FixedPoints} :
    x ∈ (splitTitsSystemOfA r q hv hq).subgroupU ↔
      Matrix.IsUpperUnitriangular ((specialLinearEquivFixedPoints r q hv).symm x :
        Matrix (Fin ((ofA r q hv).val.rank + 1)) (Fin ((ofA r q hv).val.rank + 1))
          (GaloisField (ofA r q hv).val.characteristic (ofA r q hv).val.fieldExponent)) := by
  have := nontrivial_units_galoisField r q hv hq
  rw [splitTitsSystemOfA_def, SplitTitsSystem.comap_subgroupU, Subgroup.mem_comap]
  exact mem_slSplitTitsSystem_subgroupU_iff _ _

/-- **The Weyl group of the split Tits system on the Steinberg fixed points of `A_r(q)` is
irreducible**: it is the symmetric group on `r + 1` letters. -/
theorem isIrreducible_splitTitsSystemOfA : (splitTitsSystemOfA r q hv hq).IsIrreducible := by
  have := nontrivial_units_galoisField r q hv hq
  rw [splitTitsSystemOfA_def, SplitTitsSystem.isIrreducible_comap_iff,
    slSplitTitsSystem_toTitsSystem]
  exact isIrreducible_slTitsSystem _ _

/-- **On the Steinberg fixed points of `A_r(q)`, the normal core `Z = ⋂ h B h⁻¹` of `B` meets `U`
trivially.** -/
theorem normalCore_inf_splitTitsSystemOfA_subgroupU :
    (splitTitsSystemOfA r q hv hq).subgroupB.normalCore ⊓
      (splitTitsSystemOfA r q hv hq).subgroupU = ⊥ :=
  have := nontrivial_units_galoisField r q hv hq
  (SplitTitsSystem.normalCore_comap_subgroupB_inf_comap_subgroupU_eq_bot_iff _ _).mpr
    (normalCore_inf_slSplitTitsSystem_subgroupU _ _)

/-- The `U` subgroup of the split Tits system on the Steinberg fixed points of `A_r(q)` is
nontrivial: a valid `A_r(q)` has rank at least one. -/
theorem splitTitsSystemOfA_subgroupU_ne_bot : (splitTitsSystemOfA r q hv hq).subgroupU ≠ ⊥ := by
  have := nontrivial_units_galoisField r q hv hq
  have hr : 1 ≤ r :=
    ((LieTypeIndex.inStandardRange_iff _).mp ((LieTypeIndex.valid_iff _).mp hv).1).1
  have hrank : (ofA r q hv).val.rank ≠ 0 := by
    have hrank' : (ofA r q hv).val.rank = r := by
      simp [ValidLieTypeIndex.rank, ValidLieTypeIndex.dynkinType]
    omega
  exact (SplitTitsSystem.comap_subgroupU_eq_bot_iff _ _).not.mpr
    (slSplitTitsSystem_subgroupU_ne_bot _ _ hrank)

end TauCeti.TypeALieIndex

end
