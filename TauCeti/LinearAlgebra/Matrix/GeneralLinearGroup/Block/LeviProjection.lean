/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Block.DiagonalPart
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Basic
import TauCeti.LinearAlgebra.Matrix.Block.DiagonalPart.Triangular
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary.TorsionFree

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
* `TauCeti.map_inclusion_leviProjection`: a homomorphism that is trivial on the block upper
  unitriangular subgroup factors through the projection.
* `TauCeti.leviProjection_mem_blockTriangularGroup_iff`,
  `TauCeti.leviProjection_mem_unitriangularSubgroup_iff`: for a finer ranking `b'`, a block
  triangular matrix lies in the parabolic subgroup of `b'`, or in its unipotent radical, exactly
  when its projection does.
* `TauCeti.leviProjection_blockDiagonalHom`: the projection fixes the block diagonal matrices of
  families of invertible blocks.
* `TauCeti.leviProjection_comp_blockDiagonalHom_surjective`: every element of the Levi subgroup is
  block diagonal with invertible blocks.
* `TauCeti.monoidHom_leviSubgroup_eq_one_of_center`: over a commutative ring where the
  transvections in each block generate the matrices of determinant one, such as a field, a
  homomorphism from the Levi subgroup to a torsion-free monoid is trivial if it is trivial on the
  centre.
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

/-- A homomorphism from the parabolic subgroup that is trivial on the block upper unitriangular
subgroup takes the same value at a matrix and at its Levi projection. -/
theorem map_inclusion_leviProjection {N : Type*} [Monoid N] {f : blockTriangularGroup R b →* N}
    (hf : ∀ u : blockTriangularGroup R b, (u : GL m R) ∈ unitriangularSubgroup b R → f u = 1)
    (p : blockTriangularGroup R b) :
    f (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup (leviProjection b R p)) = f p := by
  have h : leviProjection b R
      ((Subgroup.inclusion leviSubgroup_le_blockTriangularGroup (leviProjection b R p))⁻¹ * p) =
        1 := by
    rw [map_mul, map_inv, leviProjection_inclusion, inv_mul_cancel]
  conv_rhs => rw [← mul_inv_cancel_left (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup
    (leviProjection b R p)) p, map_mul, hf _ ((leviProjection_eq_one_iff _).1 h), mul_one]

section Blocks

open BlockTriangularGroup

/-- The Levi projection fixes the block diagonal matrix of a family of invertible blocks. -/
@[simp]
theorem leviProjection_blockDiagonalHom [Fintype α] (g : (a : α) → GL {i // b i = a} R) :
    leviProjection b R (blockDiagonalHom R b g) =
      ⟨blockDiagonalHom R b g, blockDiagonalHom_mem_leviSubgroup g⟩ :=
  leviProjection_inclusion ⟨_, blockDiagonalHom_mem_leviSubgroup g⟩

/-- **Every element of the Levi subgroup is block diagonal with invertible blocks**: the
homomorphism from `∏ₐ GL {i // b i = a} R` to the Levi subgroup that sends a family of blocks to the
block diagonal matrix is surjective. -/
theorem leviProjection_comp_blockDiagonalHom_surjective [Fintype α] :
    Function.Surjective ((leviProjection b R).comp (blockDiagonalHom R b)) := by
  intro g
  let p := Subgroup.inclusion leviSubgroup_le_blockTriangularGroup g
  refine ⟨diagBlocks R b p, ?_⟩
  -- The block diagonal matrix with the blocks of `g` differs from `g` by an element of the kernel.
  have h : blockDiagonalHom R b (diagBlocks R b p) * p⁻¹ ∈ (diagBlocks R b).ker := by
    rw [MonoidHom.mem_ker, map_mul, diagBlocks_blockDiagonalHom, map_inv, mul_inv_cancel]
  rwa [ker_diagBlocks, ← ker_leviProjection, MonoidHom.mem_ker, map_mul, map_inv,
    leviProjection_inclusion, mul_inv_eq_one] at h

omit [LinearOrder α] in
/-- Let `R` be a commutative ring over which, for each diagonal block, the transvections generate
the matrices of determinant one, such as a field, a semilocal ring
(`TauCeti.elementarySubgroup_eq_ker_det_of_finite_maximalSpectrum`) or a Euclidean domain
(`TauCeti.elementarySubgroup_eq_ker_det_of_euclideanDomain`). A homomorphism from the block diagonal
Levi subgroup to a torsion-free monoid, such as `ℚ≥0`, is trivial as soon as it is trivial on the
centre. -/
theorem monoidHom_leviSubgroup_eq_one_of_center
    (h : ∀ a [Fintype {i // b i = a}],
      elementarySubgroup {i // b i = a} R = GeneralLinearGroup.det.ker)
    {N : Type*} [Monoid N] [IsMulTorsionFree N] {f : leviSubgroup b R →* N}
    (hf : ∀ z ∈ Subgroup.center (leviSubgroup b R), f z = 1) : f = 1 := by
  -- Replace the type `α` of labels by the range of `b`, which is finite.
  wlog hα : Finite α generalizing α
  · have hb : leviSubgroup (Set.rangeFactorization b) R = leviSubgroup b R :=
      (leviSubgroup_comp_of_injective _ Subtype.val_injective R).symm
    -- The block of `a` in the range of `b` is the block of the label `a.val`.
    have h' (a : Set.range b) (p : m → Prop) (hp : p = fun i ↦ b i = a) [Fintype {i // p i}] :
        elementarySubgroup {i // p i} R = GeneralLinearGroup.det.ker := by
      subst hp
      exact h a
    revert f
    rw [← hb]
    exact fun hf ↦ this
      (fun a ↦ h' a (Set.rangeFactorization b · = a) <| funext fun _ ↦ propext Subtype.ext_iff)
      hf inferInstance
  have := Fintype.ofFinite α
  -- The projection onto the Levi subgroup needs an order on the labels. Any order will do.
  let : LinearOrder α := LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective
  let ψ := (leviProjection b R).comp (blockDiagonalHom R b)
  have hψ : Function.Surjective ψ := leviProjection_comp_blockDiagonalHom_surjective
  -- It suffices to consider one block, where the scalar matrices map to the centre.
  refine (MonoidHom.cancel_right hψ).1 <|
    monoidHom_pi_generalLinearGroup_eq_one_of_mulSingle_scalar (fun a ↦ h a) fun a u ↦
      hf _ <| Subgroup.map_center_le_center hψ <| Subgroup.mem_map_of_mem ψ ?_
  rw [Subgroup.center_pi, Subgroup.mulSingle_mem_pi]
  exact fun _ ↦ scalar_mem_center u

end Blocks

end TauCeti
