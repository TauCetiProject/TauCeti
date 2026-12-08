/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TitsSystem.Split
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.NormalCore
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Nilpotent
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Transvection
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.TitsSystem
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.UpperTriangular

/-!
# The standard split Tits systems of the special linear groups

Over a field `k` whose unit group is nontrivial, the standard Tits system of `SLₙ₊₁(k)` is
*split*: the subgroup `U` of upper-unitriangular matrices is a nilpotent, hence solvable, normal
subgroup of the upper-triangular subgroup `B`, and the diagonal torus `B ∩ N` is a complement of
`U` in `B`. Every upper-triangular matrix of determinant one is the product of an
upper-unitriangular matrix and its diagonal part, and a diagonal upper-unitriangular matrix is the
identity: both facts are read off the diagonal projection
`TauCeti.SpecialLinear.UpperTriangular.diagonalProjection` of `B`, whose kernel is `U`.

The Weyl group of this split Tits system is the symmetric group on the coordinates, which is
irreducible. The normal core `Z = ⋂ g B g⁻¹` of `B` consists of diagonal matrices, so
`Z ∩ U = 1`, and `U ≠ 1` as soon as there are at least two coordinates. These are the hypotheses
on the Tits system in Tits's simplicity criterion
`TauCeti.SplitTitsSystem.isSimpleGroup_derivedCentralQuotient`.

## Main declarations

* `TauCeti.slSplitTitsSystem`: the standard split Tits system of `SLₙ₊₁(k)`.
* `TauCeti.mem_slSplitTitsSystem_subgroupU_iff`: its `U` consists of the upper-unitriangular
  matrices.
* `TauCeti.isIrreducible_slSplitTitsSystem`: its Weyl group is irreducible.
* `TauCeti.normalCore_inf_slSplitTitsSystem_subgroupU`: the normal core of `B` meets `U`
  trivially.
* `TauCeti.slSplitTitsSystem_subgroupU_ne_bot`: `U` is nontrivial when there are at least two
  coordinates.

## References

* J. E. Humphreys, *Linear Algebraic Groups* (1975), Section 29.
* R. W. Carter, *Simple Groups of Lie Type* (1972), Chapters 8 and 11.
* B. Conrad, handout on Tits systems for Math 249B (Stanford, Winter 2016), the definition of a
  split BN-pair.
-/

public section

open Matrix

namespace TauCeti

universe u

noncomputable section

variable (k : Type u) [Field k] [Nontrivial kˣ] (n : ℕ)

/-- The **standard split Tits system** of `SLₙ₊₁(k)`: the standard Tits system
`TauCeti.slTitsSystem`, whose `B` is the upper-triangular subgroup and whose `N` is the subgroup
of monomial matrices, together with the subgroup `U` of upper-unitriangular matrices. The
complement `B ∩ N` of `U` in `B` is the diagonal torus. -/
def slSplitTitsSystem : SplitTitsSystem (SpecialLinearGroup (Fin (n + 1)) k) where
  toTitsSystem := slTitsSystem k n
  subgroupU := (upperUnitriangularGroup (Fin (n + 1)) k).comap SpecialLinearGroup.toGL
  subgroupU_le_subgroupB := by
    rw [slTitsSystem_subgroupB]
    exact Subgroup.comap_mono UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup
  normal_subgroupU_subgroupOf := by
    -- The subgroup `U` is the kernel of the diagonal projection of `B`.
    rw [slTitsSystem_subgroupB]
    exact SpecialLinear.UpperTriangular.ker_diagonalProjection (m := Fin (n + 1)) (A := k) ▸
      MonoidHom.normal_ker _
  isSolvable_subgroupU :=
    Group.isSolvable_of_isSolvable_injective
      (SpecialLinearGroup.toGL.subgroupComap_injective _ SpecialLinearGroup.toGL_injective)
  subgroupU_sup_eq := by
    rw [slTitsSystem_subgroupB_inf_subgroupN, slTitsSystem_subgroupB]
    exact SpecialLinear.UpperTriangular.comap_upperUnitriangularGroup_sup_diagonalTorus
  subgroupU_inf_eq_bot := by
    rw [slTitsSystem_subgroupB_inf_subgroupN]
    exact SpecialLinear.UpperTriangular.comap_upperUnitriangularGroup_inf_diagonalTorus

/-- The Tits system underlying the standard split Tits system of `SLₙ₊₁(k)` is the standard Tits
system. -/
@[simp]
theorem slSplitTitsSystem_toTitsSystem :
    (slSplitTitsSystem k n).toTitsSystem = slTitsSystem k n :=
  (rfl)

/-- The `U` subgroup of the standard split Tits system of `SLₙ₊₁(k)` is the preimage of the
upper-unitriangular subgroup of `GLₙ₊₁(k)`. -/
theorem slSplitTitsSystem_subgroupU :
    (slSplitTitsSystem k n).subgroupU =
      (upperUnitriangularGroup (Fin (n + 1)) k).comap SpecialLinearGroup.toGL :=
  (rfl)

/-- An element of `SLₙ₊₁(k)` lies in the `U` subgroup of the standard split Tits system exactly
when it is upper unitriangular. -/
@[simp]
theorem mem_slSplitTitsSystem_subgroupU_iff {g : SpecialLinearGroup (Fin (n + 1)) k} :
    g ∈ (slSplitTitsSystem k n).subgroupU ↔
      (g : Matrix (Fin (n + 1)) (Fin (n + 1)) k).IsUpperUnitriangular := by
  rw [slSplitTitsSystem_subgroupU, Subgroup.mem_comap, UpperUnitriangularGroup.mem_iff,
    SpecialLinearGroup.coe_GL_coe_matrix]

/-- **The Weyl group of the standard split Tits system of `SLₙ₊₁(k)` is irreducible.** -/
theorem isIrreducible_slSplitTitsSystem : (slSplitTitsSystem k n).IsIrreducible :=
  isIrreducible_slTitsSystem k n

/-- **In the standard split Tits system of `SLₙ₊₁(k)`, the normal core `Z = ⋂ g B g⁻¹` of `B`
meets `U` trivially**: the matrices in `Z` are diagonal. -/
theorem normalCore_inf_slSplitTitsSystem_subgroupU :
    (slSplitTitsSystem k n).subgroupB.normalCore ⊓ (slSplitTitsSystem k n).subgroupU = ⊥ := by
  rw [slSplitTitsSystem_toTitsSystem, normalCore_slTitsSystem_subgroupB,
    slSplitTitsSystem_subgroupU, ← Subgroup.comap_inf,
    UpperTriangularGroup.normalCore_inf_upperUnitriangularGroup, MonoidHom.comap_bot,
    MonoidHom.ker_eq_bot_iff]
  exact SpecialLinearGroup.toGL_injective

/-- The `U` subgroup of the standard split Tits system of `SLₙ₊₁(k)` is nontrivial when there are
at least two coordinates: it contains the transvection `1 + E₀ₙ`. -/
theorem slSplitTitsSystem_subgroupU_ne_bot (hn : n ≠ 0) :
    (slSplitTitsSystem k n).subgroupU ≠ ⊥ := by
  have h0 : (0 : Fin (n + 1)) < Fin.last n := Fin.pos_iff_ne_zero.mpr (by simpa using hn)
  intro h
  have hmem : SpecialLinearGroup.transvection h0.ne (1 : k) ∈
      (slSplitTitsSystem k n).subgroupU := by
    rw [slSplitTitsSystem_subgroupU, Subgroup.mem_comap, toGL_transvection_eq_transvectionUnit,
      ← UpperUnitriangularGroup.coe_transvection h0 (1 : k)]
    exact (UpperUnitriangularGroup.transvection h0 (1 : k)).property
  rw [h, Subgroup.mem_bot] at hmem
  have hentry := congrArg
    (fun g : GL (Fin (n + 1)) k ↦ (g : Matrix (Fin (n + 1)) (Fin (n + 1)) k) 0 (Fin.last n))
    ((toGL_transvection_eq_transvectionUnit h0.ne (1 : k)).symm.trans
      (congrArg SpecialLinearGroup.toGL hmem))
  simp [coe_transvectionUnit_apply_same, h0.ne] at hentry

end

end TauCeti
