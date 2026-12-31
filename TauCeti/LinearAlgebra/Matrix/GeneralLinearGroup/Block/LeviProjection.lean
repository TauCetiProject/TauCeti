/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Block.DiagonalPart
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Basic
import TauCeti.LinearAlgebra.Matrix.Block.DiagonalPart.Triangular

/-!
# The projection of a standard parabolic subgroup of `GL m R` onto its Levi subgroup

Let `b : m → α` be a ranking of a finite index type by a linear order. The block upper triangular
subgroup `P = TauCeti.blockTriangularGroup R b` of `GL m R` contains the block diagonal subgroup
`M = TauCeti.leviSubgroup b R`. Replacing the entries above the diagonal blocks by zero is a
homomorphism `P → M`. It is the identity on `M`, and its kernel is the block upper unitriangular
subgroup `N = TauCeti.unitriangularSubgroup b R`. So `P` is the semidirect product of `M` and `N`.

The target is a subgroup of `GL m R`. The same projection with values in the product of the groups
`GL {i // b i = a} R` is `TauCeti.BlockTriangularGroup.diagBlocks`.

## Main definitions

* `TauCeti.leviProjection b R`: the homomorphism from `blockTriangularGroup R b` onto
  `leviSubgroup b R`.

## Main results

* `TauCeti.leviProjection_inclusion`: the projection is the identity on the Levi subgroup.
* `TauCeti.leviProjection_eq_one_iff`: the kernel is the block upper unitriangular subgroup.
* `TauCeti.leviProjection_comp_blockDiagonalHom_surjective`: the product of the groups
  `GL {i // b i = a} R` maps onto the Levi subgroup.
* `TauCeti.leviProjection_mem_blockTriangularGroup_iff`,
  `TauCeti.leviProjection_mem_unitriangularSubgroup_iff`: for a finer ranking `b'`, a block
  triangular matrix lies in the parabolic subgroup of `b'`, or in its unipotent radical, exactly
  when its projection does.
-/

public section

open Matrix

variable {m α : Type*} [LinearOrder α] {b : m → α} {R : Type*}

namespace TauCeti

variable [Fintype m] [DecidableEq m] [CommRing R]

variable (b R) in
/-- **The projection of a standard parabolic subgroup of `GL m R` onto its Levi subgroup**: it
replaces the entries above the diagonal blocks of a block upper triangular matrix by zero. -/
def leviProjection : blockTriangularGroup R b →* leviSubgroup b R where
  toFun p :=
    { val :=
        { val := (p : GL m R).val.blockDiagonalPart b
          inv := (p⁻¹ : GL m R).val.blockDiagonalPart b
          val_inv := by
            rw [← (mem_blockTriangularGroup_iff.1 p.property).blockDiagonalPart_mul
              (mem_blockTriangularGroup_iff.1 (inv_mem p.property)), Units.mul_inv,
              blockDiagonalPart_one]
          inv_val := by
            rw [← (mem_blockTriangularGroup_iff.1 (inv_mem p.property)).blockDiagonalPart_mul
              (mem_blockTriangularGroup_iff.1 p.property), Units.inv_mul, blockDiagonalPart_one] }
      property := (mem_leviSubgroup b).2 fun i j h ↦ by simp [h] }
  map_one' := Subtype.ext <| Units.ext (blockDiagonalPart_one b)
  map_mul' p q := Subtype.ext <| Units.ext <|
    (mem_blockTriangularGroup_iff.1 p.property).blockDiagonalPart_mul
      (mem_blockTriangularGroup_iff.1 q.property)

/-- The matrix of the Levi projection is the block diagonal part. -/
@[simp]
theorem coe_leviProjection (p : blockTriangularGroup R b) :
    ((leviProjection b R p : GL m R) : Matrix m m R) = (p : GL m R).val.blockDiagonalPart b :=
  (rfl)

/-- The Levi projection is the identity on the Levi subgroup. -/
@[simp]
theorem leviProjection_inclusion (g : leviSubgroup b R) :
    leviProjection b R (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup g) = g :=
  Subtype.ext <| Units.ext <| blockDiagonalPart_eq_of_mem_leviSubgroup b g.property

/-- The Levi projection is surjective. -/
theorem leviProjection_surjective : Function.Surjective (leviProjection b R) :=
  fun g ↦ ⟨_, leviProjection_inclusion g⟩

section Refinement

variable {β : Type*} [LinearOrder β] {b' : m → β} (h : ∀ i j, b i < b j → b' i < b' j)

include h

/-- For a ranking `b'` finer than `b`, a block triangular matrix for `b` is block triangular for
`b'` exactly when its Levi projection is. -/
theorem leviProjection_mem_blockTriangularGroup_iff (p : blockTriangularGroup R b) :
    (leviProjection b R p : GL m R) ∈ blockTriangularGroup R b' ↔
      (p : GL m R) ∈ blockTriangularGroup R b' := by
  rw [mem_blockTriangularGroup_iff, mem_blockTriangularGroup_iff, coe_leviProjection]
  refine forall₃_congr fun i j hij ↦ ?_
  rw [blockDiagonalPart_apply]
  split_ifs with hb
  · rfl
  · have hji : b j < b i :=
      lt_of_le_of_ne (not_lt.1 fun hij' ↦ (h _ _ hij').not_gt hij) (Ne.symm hb)
    exact iff_of_true rfl (mem_blockTriangularGroup_iff.1 p.property hji)

/-- For a ranking `b'` finer than `b`, a block triangular matrix for `b` is block unitriangular for
`b'` exactly when its Levi projection is. -/
theorem leviProjection_mem_unitriangularSubgroup_iff (p : blockTriangularGroup R b) :
    (leviProjection b R p : GL m R) ∈ unitriangularSubgroup b' R ↔
      (p : GL m R) ∈ unitriangularSubgroup b' R := by
  rw [mem_unitriangularSubgroup, mem_unitriangularSubgroup, blockUnitriangular_iff_forall_le,
    blockUnitriangular_iff_forall_le, coe_leviProjection]
  refine forall₃_congr fun i j hij ↦ ?_
  rw [blockDiagonalPart_apply]
  split_ifs with hb
  · rfl
  · have hji : b j < b i :=
      lt_of_le_of_ne (not_lt.1 fun hij' ↦ (h _ _ hij').not_ge hij) (Ne.symm hb)
    rw [one_apply_ne (ne_of_apply_ne b hb)]
    exact iff_of_true rfl (mem_blockTriangularGroup_iff.1 p.property hji)

end Refinement

/-- **The kernel of the Levi projection** is the block upper unitriangular subgroup. -/
@[simp]
theorem leviProjection_eq_one_iff (p : blockTriangularGroup R b) :
    leviProjection b R p = 1 ↔ (p : GL m R) ∈ unitriangularSubgroup b R := by
  rw [← leviProjection_mem_unitriangularSubgroup_iff (fun _ _ ↦ id) p]
  refine ⟨fun hp ↦ hp ▸ one_mem _, fun hp ↦ Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦ ?_⟩
  rw [mem_unitriangularSubgroup, blockUnitriangular_iff_forall_le] at hp
  by_cases hij : b i = b j
  · exact hp i j hij.ge
  · exact ((mem_leviSubgroup b).1 (leviProjection b R p).property i j hij).trans
      (one_apply_ne (ne_of_apply_ne b hij)).symm

/-- The kernel of the Levi projection, as a subgroup of the parabolic subgroup. -/
theorem ker_leviProjection :
    (leviProjection b R).ker = (unitriangularSubgroup b R).subgroupOf (blockTriangularGroup R b) :=
  Subgroup.ext leviProjection_eq_one_iff

variable (b R) in
/-- The product of the general linear groups of the diagonal blocks maps onto the Levi subgroup:
every element of `leviSubgroup b R` is the Levi projection of the block diagonal matrix of a family
of invertible matrices. -/
theorem leviProjection_comp_blockDiagonalHom_surjective [Fintype α] :
    Function.Surjective
      ((leviProjection b R).comp (BlockTriangularGroup.blockDiagonalHom R b)) := by
  intro y
  refine ⟨BlockTriangularGroup.diagBlocks R b
    (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup y), ?_⟩
  have hker : (BlockTriangularGroup.diagBlocks R b).ker = (leviProjection b R).ker := by
    rw [BlockTriangularGroup.ker_diagBlocks, ker_leviProjection]
  rw [MonoidHom.comp_apply]
  refine ((MonoidHom.eq_iff (leviProjection b R)).2 ?_).trans (leviProjection_inclusion y)
  rw [← hker, ← MonoidHom.eq_iff, BlockTriangularGroup.diagBlocks_blockDiagonalHom]

end TauCeti
