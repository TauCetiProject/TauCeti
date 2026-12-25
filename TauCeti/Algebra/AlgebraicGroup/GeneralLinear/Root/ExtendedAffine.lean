/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Base
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.ExtendedAffine
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Length

import TauCeti.GroupTheory.Perm.PermCongr

/-!
# Coordinates on the extended affine Weyl group of GL

The extended affine Weyl group of the diagonal root datum of `GL_n` is the semidirect
product of the entire integer coordinate lattice and the permutation group. The pair
`(a, w)` acts by `x_i ↦ x_(w⁻¹ i) + a_i`. In these coordinates an affine reflection
for the root `e_i - e_j` at level `c` has translation `c (e_i - e_j)` and permutation
`swap i j`.

The Iwahori–Matsumoto length formula in these coordinates counts the affine root
hyperplanes separating the standard alcove from its image. In particular the constant
translations, which come from scalar cocharacters, have length zero.

See I. G. Macdonald, *Affine Hecke Algebras and Orthogonal Polynomials* (2003), Chapters 1–2,
for the affine root hyperplanes and the extended affine Weyl group.
-/

public section

open Function Equiv

namespace TauCeti.GeneralLinear

universe u

variable {n : ℕ}

/-- The extended affine Weyl group of the diagonal root datum of `GL_n`, in the coordinates
`ℤ^n ⋊ S_n`. The symmetric group permutes the coordinates of the full cocharacter lattice. -/
noncomputable def diagonalExtendedAffineWeylGroupMulEquiv (n : ℕ) :
    PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n) ≃*
      (diagonalRootDatum.{u} n).extendedAffineWeylGroup :=
  ((WreathProduct.congr (D := Multiplicative ℤ) Equiv.ulift.symm).trans
    SplitTorus.coordinateExtendedAffineWeylGroupMulEquiv).trans
    (MulEquiv.subgroupCongr (by rw [diagonalRootDatum_eq_coordinateRootDatum]))

private theorem coe_diagonalExtendedAffineWeylGroupMulEquiv
    (g : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)) :
    (diagonalExtendedAffineWeylGroupMulEquiv.{u} n g).val =
      (SplitTorus.coordinateExtendedAffineWeylGroupMulEquiv
        (WreathProduct.congr (Equiv.ulift.{u}.symm) g)).val :=
  rfl

/-- In affine Weyl coordinates, the action on cocharacters is permutation followed by
translation. -/
@[simp]
theorem diagonalExtendedAffineWeylGroupMulEquiv_apply_apply
    (g : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n))
    (x : ULift.{u} (Fin n) → ℤ) (i : ULift.{u} (Fin n)) :
    (diagonalExtendedAffineWeylGroupMulEquiv n g).val x i =
      x (.up (g.right.symm i.down)) + (g.left i.down).toAdd := by
  rw [coe_diagonalExtendedAffineWeylGroupMulEquiv,
    SplitTorus.coordinateExtendedAffineWeylGroupMulEquiv_apply_apply, WreathProduct.congr_left,
    WreathProduct.congr_right, Equiv.symm_permCongr_apply, Equiv.symm_symm]
  rfl

/-- The translation coordinate of an affine automorphism is its value at the origin. -/
@[simp]
theorem diagonalExtendedAffineWeylGroupMulEquiv_symm_apply_left_apply
    (f : (diagonalRootDatum.{u} n).extendedAffineWeylGroup) (i : Fin n) :
    (((diagonalExtendedAffineWeylGroupMulEquiv n).symm f).left i).toAdd = f.val 0 (.up i) := by
  obtain ⟨g, rfl⟩ := (diagonalExtendedAffineWeylGroupMulEquiv n).surjective f
  simp

/-- The subgroup of cocharacter translations corresponds to the left factor. -/
@[simp]
theorem diagonalExtendedAffineWeylGroupMulEquiv_inl (a : Fin n → Multiplicative ℤ) :
    diagonalExtendedAffineWeylGroupMulEquiv.{u} n (SemidirectProduct.inl a) =
      (diagonalRootDatum n).cocharacterTranslation (.ofAdd fun i ↦ (a i.down).toAdd) := by
  apply Subtype.ext
  ext x i
  simp [add_comm, Equiv.Perm.one_def]

/-- The finite Weyl subgroup of the diagonal root datum corresponds to the permutation factor. -/
@[simp]
theorem diagonalExtendedAffineWeylGroupMulEquiv_inr (w : Perm (Fin n)) :
    diagonalExtendedAffineWeylGroupMulEquiv.{u} n (SemidirectProduct.inr w) =
      (diagonalRootDatum n).weylGroupToExtendedAffine
        ((diagonalWeylGroupMulEquivCoordinateWeylGroup n).symm
          (SplitTorus.coordinatePermMulEquivWeylGroup (Equiv.ulift.symm.permCongrHom w))) := by
  apply Subtype.ext
  ext x i
  obtain ⟨y, rfl⟩ := ((diagonalWeylGroupMulEquivCoordinateWeylGroup n).symm
    (SplitTorus.coordinatePermMulEquivWeylGroup
      (Equiv.ulift.symm.permCongrHom w))).val.coweightEquiv.surjective x
  simp [RootPairing.coweightAffineHom_apply,
    diagonalWeylGroupMulEquivCoordinateWeylGroup_symm_coweightMap_apply, Equiv.permCongr_apply]

/-- The affine reflection at level `c` for the root indexed by `p = (i, j)` has
coordinates `(c (e_i - e_j), swap i j)`. Taking level zero gives the finite simple
reflections for consecutive coordinates. The highest root, from the first to the last
coordinate, at level one gives the remaining simple affine reflection when `n ≥ 2`. -/
theorem coe_diagonalExtendedAffineWeylGroupMulEquiv_eq_affineCoreflection
    (p : DiagonalRootIndex.{u} n) (c : ℤ) :
    (diagonalExtendedAffineWeylGroupMulEquiv n
      ⟨fun i ↦ .ofAdd (c * diagonalCoroot.{u} p.val.1.down p.val.2.down (.up i)),
        swap p.val.1.down p.val.2.down⟩).val =
      (diagonalRootDatum n).affineCoreflection p c := by
  rw [coe_diagonalExtendedAffineWeylGroupMulEquiv, diagonalRootDatum_eq_coordinateRootDatum,
    ← SplitTorus.coe_coordinateExtendedAffineWeylGroupMulEquiv_eq_affineCoreflection]
  congr 2
  refine SemidirectProduct.ext ?_ ?_
  · funext i
    rw [WreathProduct.congr_left, diagonalCoroot_eq_coordinateCoroot]
    rfl
  · rw [WreathProduct.congr_right]
    exact Equiv.symm_trans_swap_trans _ _ Equiv.ulift.symm

/-- The inverse coordinate equivalence sends an affine reflection to its translation and swap. -/
@[simp]
theorem diagonalExtendedAffineWeylGroupMulEquiv_symm_apply_affineCoreflection
    (p : DiagonalRootIndex.{u} n) (c : ℤ)
    (h : (diagonalRootDatum n).affineCoreflection p c ∈
      (diagonalRootDatum n).extendedAffineWeylGroup) :
    (diagonalExtendedAffineWeylGroupMulEquiv n).symm
        ⟨(diagonalRootDatum n).affineCoreflection p c, h⟩ =
      ⟨fun i ↦ .ofAdd (c * diagonalCoroot.{u} p.val.1.down p.val.2.down (.up i)),
        swap p.val.1.down p.val.2.down⟩ := by
  apply (diagonalExtendedAffineWeylGroupMulEquiv n).symm_apply_eq.mpr
  exact Subtype.ext (coe_diagonalExtendedAffineWeylGroupMulEquiv_eq_affineCoreflection p c).symm

/-- The linear part of an extended affine Weyl element acts by permuting coordinates. -/
@[simp]
theorem diagonalExtendedAffineWeylGroupMulEquiv_linear_apply
    (g : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n))
    (x : ULift.{u} (Fin n) → ℤ) (i : ULift.{u} (Fin n)) :
    (diagonalExtendedAffineWeylGroupMulEquiv n g).val.linear x i =
      x (.up (g.right.symm i.down)) := by
  rw [coe_diagonalExtendedAffineWeylGroupMulEquiv,
    SplitTorus.coordinateExtendedAffineWeylGroupMulEquiv_linear_apply,
    WreathProduct.congr_right, Equiv.symm_permCongr_apply, Equiv.symm_symm]
  rfl

/-- The permutation coordinate of an affine automorphism gives the reindexing of its
linear part. -/
theorem diagonalExtendedAffineWeylGroupMulEquiv_symm_apply_right_symm_apply
    (f : (diagonalRootDatum.{u} n).extendedAffineWeylGroup)
    (x : ULift.{u} (Fin n) → ℤ) (i : Fin n) :
    x (.up (((diagonalExtendedAffineWeylGroupMulEquiv n).symm f).right.symm i)) =
      f.val.linear x (.up i) := by
  obtain ⟨g, rfl⟩ := (diagonalExtendedAffineWeylGroupMulEquiv n).surjective f
  simp

/-- The Iwahori–Matsumoto length in permutation and translation coordinates. For the ordered
root `(i, j)`, the two indicators give the integer parts of the root on the standard alcove
and on the permuted alcove. The remaining terms account for the change under translation. -/
theorem iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv (n : ℕ)
    [DecidableEq (diagonalRootDatum.{u} (n + 1)).rationalRootSystem.Component]
    (g : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))) :
    (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ g) =
      ∑ p : DiagonalRootIndex.{u} (n + 1),
        ((if p.val.1.down < p.val.2.down then 0 else -1) -
          (if g.right.symm p.val.1.down < g.right.symm p.val.2.down then 0 else -1) -
          ((g.left p.val.1.down).toAdd - (g.left p.val.2.down).toAdd)).toNat := by
  classical
  let π := SplitTorus.coordinatePermRootIndex (Equiv.ulift.symm.permCongrHom g.right.symm)
  rw [RootPairing.Base.iwahoriWeylLength_eq_sum_toNat _ _ (π := π) (by
    intro p x
    simp [diagonalRootDatum_root'_apply, π, SplitTorus.coordinatePermRootIndex_coe,
      Equiv.permCongr_apply])]
  simp [diagonalRootBase_isPos_iff, diagonalRootDatum_root'_apply, π,
    SplitTorus.coordinatePermRootIndex_coe, Equiv.permCongr_apply]

/-- For any base of the diagonal root datum, a translation has length zero exactly when its
cocharacter is scalar. -/
theorem iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv_inl_eq_zero_iff
    (b : (diagonalRootDatum.{u} n).Base)
    [DecidableEq (diagonalRootDatum.{u} n).rationalRootSystem.Component]
    (a : Fin n → Multiplicative ℤ) :
    b.iwahoriWeylLength
      (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (SemidirectProduct.inl a)) = 0 ↔
        ∀ i j, a i = a j := by
  rw [diagonalExtendedAffineWeylGroupMulEquiv_inl,
    RootPairing.Base.iwahoriWeylLength_cocharacterTranslation_eq_zero_iff]
  -- `P.flip.coroot'` is `P.root'` by definition.
  exact RootPairing.mem_corootKer.symm.trans <| mem_corootKer_flip_diagonalRootDatum_iff.trans <| by
    simp [ULift.forall]

end TauCeti.GeneralLinear
