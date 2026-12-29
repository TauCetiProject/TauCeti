/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Block.DiagonalPart
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular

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

* `Matrix.BlockTriangular.blockDiagonalPart_mul`: on block triangular matrices, taking the block
  diagonal part is multiplicative.
* `TauCeti.leviProjection_inclusion`: the projection is the identity on the Levi subgroup.
* `TauCeti.leviProjection_eq_one_iff`: the kernel is the block upper unitriangular subgroup.
* `TauCeti.leviProjection_mem_blockTriangularGroup_iff`,
  `TauCeti.leviProjection_mem_unitriangularSubgroup_iff`: for a finer ranking `b'`, a block
  triangular matrix lies in the parabolic subgroup of `b'`, or in its unipotent radical, exactly
  when its projection does.
-/

public section

open Matrix

variable {m α : Type*} [LinearOrder α] {b : m → α} {R : Type*}

/-- On block triangular matrices, taking the block diagonal part is multiplicative. -/
theorem Matrix.BlockTriangular.blockDiagonalPart_mul [Fintype m] [NonUnitalNonAssocSemiring R]
    {A B : Matrix m m R} (hA : A.BlockTriangular b) (hB : B.BlockTriangular b) :
    (A * B).blockDiagonalPart b = A.blockDiagonalPart b * B.blockDiagonalPart b := by
  ext i j
  rw [blockDiagonalPart_apply, Matrix.mul_apply, Matrix.mul_apply]
  split_ifs with hij
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases lt_trichotomy (b i) (b k) with h | h | h
    · simp [hB (hij ▸ h), h.ne]
    · simp [h, h ▸ hij]
    · simp [hA h, h.ne']
  · refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
    by_cases h : b i = b k
    · simp [← h, hij]
    · simp [h]

namespace TauCeti

variable [Fintype m] [DecidableEq m] [CommRing R]

omit [Fintype m] [CommRing R] in
/-- The identity matrix has block diagonal part `1`. -/
private theorem blockDiagonalPart_one [Zero R] [One R] :
    (1 : Matrix m m R).blockDiagonalPart b = 1 :=
  blockDiagonalPart_eq_self fun _ _ h ↦ one_apply_ne (ne_of_apply_ne b h)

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
  map_one' := Subtype.ext <| Units.ext blockDiagonalPart_one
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

omit [Fintype m] [DecidableEq m] in
/-- If `b'` is finer than `b`, two indices with the same rank for `b'` have the same rank for
`b`. -/
private theorem rank_eq_of_rank_eq {i j : m} (hij : b' i = b' j) : b i = b j :=
  le_antisymm (not_lt.1 fun hji ↦ (h _ _ hji).ne' hij) (not_lt.1 fun hij' ↦ (h _ _ hij').ne hij)

/-- The parabolic subgroup of a finer ranking is contained in that of the coarser one. -/
theorem blockTriangularGroup_le_of_lt_imp_lt :
    blockTriangularGroup R b' ≤ blockTriangularGroup R b := fun _ hg ↦
  mem_blockTriangularGroup_iff.2 fun _ _ hij ↦ mem_blockTriangularGroup_iff.1 hg (h _ _ hij)

/-- The Levi subgroup of a finer ranking is contained in that of the coarser one. -/
theorem leviSubgroup_le_of_lt_imp_lt : leviSubgroup b' R ≤ leviSubgroup b R := fun _ hg ↦
  (mem_leviSubgroup b).2 fun _ _ hij ↦
    (mem_leviSubgroup b').1 hg _ _ fun hij' ↦ hij (rank_eq_of_rank_eq h hij')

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

/-- For a ranking `b'` finer than `b`, projecting first to the Levi subgroup of `b` and then to that
of `b'` is projecting to the Levi subgroup of `b'`. -/
theorem blockDiagonalPart_leviProjection (p : blockTriangularGroup R b) :
    ((leviProjection b R p : GL m R) : Matrix m m R).blockDiagonalPart b' =
      (p : GL m R).val.blockDiagonalPart b' := by
  ext i j
  simp only [blockDiagonalPart_apply, coe_leviProjection]
  split_ifs with hij hb
  · rfl
  · exact (hb (rank_eq_of_rank_eq h hij)).elim
  · rfl

end Refinement

/-- **The kernel of the Levi projection** is the block upper unitriangular subgroup. -/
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

/-- The block upper unitriangular subgroup is normal in the block upper triangular subgroup. -/
instance normal_unitriangularSubgroup_subgroupOf_blockTriangularGroup :
    ((unitriangularSubgroup b R).subgroupOf (blockTriangularGroup R b)).Normal :=
  Subgroup.normal_subgroupOf_of_le_normalizer
    (blockTriangularGroup_le_normalizer_unitriangularSubgroup R b)

end TauCeti
