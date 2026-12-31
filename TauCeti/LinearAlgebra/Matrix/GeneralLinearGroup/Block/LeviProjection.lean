/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import TauCeti.LinearAlgebra.Matrix.Block.DiagonalPart
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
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
* `TauCeti.leviProjection_mem_blockTriangularGroup_iff`,
  `TauCeti.leviProjection_mem_unitriangularSubgroup_iff`: for a finer ranking `b'`, a block
  triangular matrix lies in the parabolic subgroup of `b'`, or in its unipotent radical, exactly
  when its projection does.
* `TauCeti.mem_range_generalLinearGroupMap_of_mul_mem`: for a ring homomorphism `R → S`, if the
  product of a block diagonal and a block upper unitriangular matrix over `S` is in the image of
  `GL m R`, then so is the block diagonal factor.
* `TauCeti.coe_blockTriangularGroup_eq_mul`: the factorization `P = M N`.
* `TauCeti.coe_unitriangularSubgroup_eq_mul`: for a finer ranking `b'`, the unipotent radical `N'`
  of the parabolic subgroup of `b'` factors as `N' = (N' ∩ M) N`.
-/

public section

open Matrix
open scoped Pointwise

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

/-- Let `f : R → S` be a ring homomorphism, `g` a block diagonal and `u` a block upper unitriangular
matrix over `S`. If `g * u` is the image of an invertible matrix over `R`, then so is `g`. -/
theorem mem_range_generalLinearGroupMap_of_mul_mem {S : Type*} [CommRing S] {f : R →+* S}
    {g u : GL m S} (hg : g ∈ leviSubgroup b S) (hu : u ∈ unitriangularSubgroup b S)
    (h : g * u ∈ (GeneralLinearGroup.map (n := m) f).range) :
    g ∈ (GeneralLinearGroup.map (n := m) f).range := by
  obtain ⟨p, hp⟩ := h
  let q : blockTriangularGroup S b :=
    Subgroup.inclusion leviSubgroup_le_blockTriangularGroup ⟨g, hg⟩ *
      ⟨u, unitriangularSubgroup_le_blockTriangularGroup b hu⟩
  have hq : leviProjection b S q = ⟨g, hg⟩ := by
    rw [map_mul, leviProjection_inclusion, (leviProjection_eq_one_iff _).2 hu, mul_one]
  have hqp : ((q⁻¹ : blockTriangularGroup S b) : GL m S) = GeneralLinearGroup.map f p⁻¹ := by
    rw [map_inv, hp, Subgroup.coe_inv, Subgroup.coe_mul, Subgroup.coe_inclusion]
  -- `g⁻¹` is the block diagonal part of the image of `p⁻¹`, so the entries of `u = g⁻¹ (g u)` are
  -- in the image of `f`.
  have hgi (i j : m) : (g⁻¹ : GL m S).val i j ∈ f.range := by
    have hgq : (g⁻¹ : GL m S) = leviProjection b S q⁻¹ := by
      rw [map_inv, hq, Subgroup.coe_inv]
    rw [hgq, coe_leviProjection, blockDiagonalPart_apply, hqp]
    split_ifs
    · exact ⟨_, rfl⟩
    · exact zero_mem _
  have hui (i j : m) : u.val i j ∈ f.range := by
    rw [← inv_mul_cancel_left g u, ← hp, Units.val_mul, Matrix.mul_apply]
    exact sum_mem fun k _ ↦ mul_mem (hgi i k) ⟨_, rfl⟩
  -- Hence `u` is the image of a block upper unitriangular matrix over `R`.
  choose w hw using hui
  have hv : (of fun i j ↦ if b i < b j then w i j else (1 : Matrix m m R) i j).BlockUnitriangular
      b := blockUnitriangular_iff_forall_le.2 fun i j hij ↦ ite_eq_right hij.not_gt
  obtain ⟨v, hv'⟩ := (isUnit_iff_isUnit_det _).2 hv.isUnit_det
  have hvu : GeneralLinearGroup.map f v = u := Units.ext <| Matrix.ext fun i j ↦ by
    rw [GeneralLinearGroup.map_apply, hv', of_apply]
    split_ifs with hij
    · exact hw i j
    · rw [blockUnitriangular_iff_forall_le.1 ((mem_unitriangularSubgroup b).1 hu) i j
        (not_lt.1 hij), Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
  exact ⟨p * v⁻¹, by rw [map_mul, map_inv, hp, hvu, mul_inv_cancel_right]⟩

/-- **The Levi decomposition** `P = M N` of a standard parabolic subgroup of `GL m R`. -/
theorem coe_blockTriangularGroup_eq_mul :
    (blockTriangularGroup R b : Set (GL m R)) = leviSubgroup b R * unitriangularSubgroup b R := by
  refine subset_antisymm (fun p hp ↦ ?_) (Set.mul_subset_iff.2 fun g hg u hu ↦
    mul_mem (leviSubgroup_le_blockTriangularGroup hg)
      (unitriangularSubgroup_le_blockTriangularGroup b hu))
  let l := leviProjection b R ⟨p, hp⟩
  let i := Subgroup.inclusion (leviSubgroup_le_blockTriangularGroup (R := R) (τ := b))
  exact Set.mem_mul.2 ⟨l, l.property, l⁻¹ * p,
    (leviProjection_eq_one_iff ((i l)⁻¹ * ⟨p, hp⟩)).1 (by simp [i, l]), mul_inv_cancel_left _ _⟩

/-- For a ranking `b'` finer than `b`, the unipotent radical `N'` of the parabolic subgroup of `b'`
is `(N' ∩ M) N`, for the Levi subgroup `M` and the unipotent radical `N` of the parabolic subgroup
of `b`. -/
theorem coe_unitriangularSubgroup_eq_mul {β : Type*} [LinearOrder β] {b' : m → β}
    (h : ∀ i j, b i < b j → b' i < b' j) :
    (unitriangularSubgroup b' R : Set (GL m R)) =
      ((unitriangularSubgroup b' R ⊓ leviSubgroup b R : Subgroup (GL m R)) : Set (GL m R)) *
        unitriangularSubgroup b R := by
  have hle := unitriangularSubgroup_le_of_lt_imp_lt (R := R) h
  refine subset_antisymm (fun u hu ↦ ?_)
    (Set.mul_subset_iff.2 fun g hg n hn ↦ mul_mem hg.1 (hle hn))
  have hu' := blockTriangularGroup_le_of_lt_imp_lt h
    (unitriangularSubgroup_le_blockTriangularGroup b' hu)
  obtain ⟨g, hg, n, hn, rfl⟩ := Set.mem_mul.1 (coe_blockTriangularGroup_eq_mul.subset hu')
  exact Set.mul_mem_mul ⟨(Subgroup.mul_mem_cancel_right _ (hle hn)).1 hu, hg⟩ hn

end TauCeti
