/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Base
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.ExtendedAffine
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Straight
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Monomial
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.KottwitzInvariant
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.AlcoveShift
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.FiniteFactor
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.NewtonPoint

import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Dominance
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.FundamentalGroup
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.Algebra.Group.Units.Hom
import TauCeti.Algebra.Ring.Hom
import TauCeti.GroupTheory.Perm.PermCongr
import TauCeti.LinearAlgebra.Matrix.Determinant.OffsetSign
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Character
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.IwasawaBruhat
import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Straight.Classes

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

The coordinates also give:

* the action on roots and on root indices
  (`TauCeti.GeneralLinear.root'_linear_diagonalExtendedAffineWeylGroupMulEquiv`,
  `TauCeti.GeneralLinear.weylGroupToPerm_diagonalExtendedAffineWeylGroupMulEquiv_apply`,
  `TauCeti.GeneralLinear.weylGroupToPerm_diagonalExtendedAffineWeylGroupMulEquiv_symm_apply`), and
  the inversions of a permutation
  (`TauCeti.GeneralLinear.mem_inversions_diagonalExtendedAffineWeylGroupMulEquiv_iff`);
* the action of the longest element on characters, which reverses the coordinates
  (`TauCeti.GeneralLinear.longestElement_smul_apply`);
* the shift of the standard alcove along a root
  (`TauCeti.GeneralLinear.alcoveShift_diagonalExtendedAffineWeylGroupMulEquiv`), the sign of this
  shift for an inverse
  (`TauCeti.GeneralLinear.alcoveShift_inv_diagonalExtendedAffineWeylGroupMulEquiv_nonneg_iff`), and
  the criterion for all these shifts to be nonzero, for an element `x t_λ y` in dominant normal form
  (`TauCeti.GeneralLinear.forall_alcoveShift_inr_mul_inl_mul_inr_ne_zero_iff`);
* the criterion for straight elements
  (`TauCeti.GeneralLinear.isStraight_diagonalExtendedAffineWeylGroupMulEquiv_iff`), that
  translations are straight
  (`TauCeti.GeneralLinear.isStraight_diagonalExtendedAffineWeylGroupMulEquiv_inl`), and that two
  straight elements are conjugate if and only if they have the same dominant Newton point
  (`TauCeti.GeneralLinear.twistedConjClasses_mk_eq_mk_iff_dominantNewtonPoint_eq_of_isStraight`);
* the minimality of `t_λ y` in its coset under the finite Weyl group
  (`isMinimalInFiniteCoset_diagonalExtendedAffineWeylGroupMulEquiv_inl_mul_inr_iff`), and the finite
  factor `σ⁻¹(y) x` of `x t_λ y`
  (`finiteFactor_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl_mul_inr`), if `λ` is
  decreasing and no inversion of `y⁻¹` is orthogonal to `λ`;
* the lengths of `x t_λ` and `w₀ t_λ y` in terms of the finite factor, if `λ` is decreasing and, for
  the second one, no inversion of `y⁻¹` is orthogonal to `λ`
  (`iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl_eq_finiteFactor_add`,
  `iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv_revPerm_mul_eq_finiteFactor_add`);
* the lift of the group to monomial matrices (`TauCeti.GeneralLinear.iwahoriWeylLift`), its action
  on column vectors (`TauCeti.GeneralLinear.iwahoriWeylLift_mulVec_apply`), the orders of the
  determinants of its diagonal blocks
  (`TauCeti.GeneralLinear.ord_det_toBlock_iwahoriWeylLift`) and of the whole matrix
  (`TauCeti.GeneralLinear.ord_det_iwahoriWeylLift`), its action on transvections by conjugation
  (`TauCeti.GeneralLinear.iwahoriWeylLift_inv_mul_transvectionUnit_mul_iwahoriWeylLift`), and a
  sufficient condition on the entries of an integral matrix for its conjugate by a lift to be
  integral (`TauCeti.GeneralLinear.exists_map_eq_iwahoriWeylLift_mul_map_mul_inv`) and to be upper
  triangular modulo an ideal
  (`iwahoriWeylLift_mul_map_mul_inv_mem_map_upperTriangularCongruenceSubgroup`,
  `iwahoriWeylLift_mul_map_mul_inv_mem_map_upperTriangularCongruenceSubgroup_of_ite_le`);
* if `σ u = u`, the map from the conjugacy classes of the group to the `σ`-conjugacy classes of
  `GL_n` (`TauCeti.GeneralLinear.mapIwahoriWeylLiftInv`), for which the translation by `x` is lifted
  to the diagonal matrix with entries `u ^ x i`. In particular conjugate elements then have
  `σ`-conjugate lifts (`TauCeti.GeneralLinear.mk_iwahoriWeylLift_eq_of_mk_eq`). If `σ` also
  preserves a `ℤᵐ⁰`-valued valuation, the Kottwitz invariant of the image of a class is `ord u`
  times the coordinate sum of its Kottwitz class
  (`TauCeti.GeneralLinear.kottwitzInvariant_mapIwahoriWeylLiftInv`);
* a rule for products of Iwahori double cosets, for elements `w₁` and `w₂` which contract
  complementary parts of the Iwahori subgroup
  (`TauCeti.GeneralLinear.iwahoriWeylLift_mul_mul_iwahoriWeylLift_mem_doubleCoset`), and its special
  case that `w₁` is a permutation
  (`TauCeti.GeneralLinear.iwahoriWeylLift_inr_mul_mul_iwahoriWeylLift_mem_doubleCoset`);
* the Iwahori–Bruhat decomposition: over a discretely valued field, the values of this lift
  represent all double cosets of the Iwahori subgroup
  (`TauCeti.GeneralLinear.exists_mem_doubleCoset_iwahoriWeylLift`).

See I. G. Macdonald, *Affine Hecke Algebras and Orthogonal Polynomials* (2003), Chapters 1–2,
for the affine root hyperplanes and the extended affine Weyl group.
-/

public section

open Function Equiv
open scoped Matrix WithZero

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

/-- The coordinates of a cocharacter translation: its permutation is trivial. -/
@[simp]
theorem diagonalExtendedAffineWeylGroupMulEquiv_symm_cocharacterTranslation
    (x : Multiplicative (ULift.{u} (Fin n) → ℤ)) :
    (diagonalExtendedAffineWeylGroupMulEquiv n).symm
        ((diagonalRootDatum n).cocharacterTranslation x) =
      SemidirectProduct.inl fun i ↦ .ofAdd (x.toAdd (.up i)) := by
  rw [MulEquiv.symm_apply_eq, diagonalExtendedAffineWeylGroupMulEquiv_inl]
  simp only [toAdd_ofAdd, ULift.up_down, ofAdd_toAdd]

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
  simp [RootPairing.coweightAffineHom_apply, Equiv.permCongr_apply]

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

/-- The transposition of the two coordinates of a root corresponds to the reflection in that root.
This is not a simp lemma, because `diagonalExtendedAffineWeylGroupMulEquiv_inr` computes the image
of every permutation. -/
theorem diagonalExtendedAffineWeylGroupMulEquiv_inr_swap (p : DiagonalRootIndex.{u} n) :
    diagonalExtendedAffineWeylGroupMulEquiv n
        (SemidirectProduct.inr (swap p.val.1.down p.val.2.down)) =
      (diagonalRootDatum n).weylGroupToExtendedAffine (RootPairing.weylGroup.ofIdx _ p) := by
  obtain ⟨⟨⟨i⟩, ⟨j⟩⟩, hij⟩ := p
  rw [diagonalExtendedAffineWeylGroupMulEquiv_inr,
    diagonalWeylGroupMulEquivCoordinateWeylGroup_symm_swap i j fun h ↦ hij (congrArg ULift.up h)]

/-- The transposition of the coordinates `k` and `k + 1` corresponds to the reflection in the
`k`-th simple root. -/
theorem diagonalExtendedAffineWeylGroupMulEquiv_inr_swap_castSucc_succ (k : Fin n) :
    diagonalExtendedAffineWeylGroupMulEquiv.{u} (n + 1)
        (SemidirectProduct.inr (swap k.castSucc k.succ)) =
      (diagonalRootDatum (n + 1)).weylGroupToExtendedAffine
        (RootPairing.weylGroup.ofIdx _ (diagonalSimpleRootIndex n k)) := by
  simpa only [diagonalSimpleRootIndex_fst, diagonalSimpleRootIndex_snd] using
    diagonalExtendedAffineWeylGroupMulEquiv_inr_swap (diagonalSimpleRootIndex.{u} n k)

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

/-- The root indexed by `p`, composed with the linear part of `g`, is the root whose two coordinates
are moved by the inverse of the permutation of `g`. -/
theorem root'_linear_diagonalExtendedAffineWeylGroupMulEquiv
    (g : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n))
    (p : DiagonalRootIndex.{u} n) (x : ULift.{u} (Fin n) → ℤ) :
    (diagonalRootDatum.{u} n).root' p ((diagonalExtendedAffineWeylGroupMulEquiv n g).val.linear x) =
      (diagonalRootDatum.{u} n).root'
        (SplitTorus.coordinatePermRootIndex (Equiv.ulift.symm.permCongrHom g.right.symm) p) x := by
  simp [diagonalRootDatum_root'_apply, SplitTorus.coordinatePermRootIndex_coe,
    Equiv.permCongr_apply]

/-- The inverse of the finite Weyl part of `g` moves the two coordinates of a root index by the
inverse of the permutation of `g`. -/
theorem weylGroupToPerm_diagonalExtendedAffineWeylGroupMulEquiv_symm_apply
    (g : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n))
    (p : DiagonalRootIndex.{u} n) :
    ((diagonalRootDatum.{u} n).weylGroupToPerm
      ((diagonalRootDatum.{u} n).extendedAffineWeylGroupToWeylGroup
        (diagonalExtendedAffineWeylGroupMulEquiv n g))).symm p =
      SplitTorus.coordinatePermRootIndex (Equiv.ulift.symm.permCongrHom g.right.symm) p := by
  -- A root is determined by its values on the cocharacters.
  refine (diagonalRootDatum.{u} n).root.injective
    ((LinearMap.IsPerfPair.bijective_left (diagonalRootDatum.{u} n).toLinearMap).injective
      (LinearMap.ext fun x ↦ ?_))
  exact (RootPairing.root'_linear_extendedAffineWeylGroup _ _ _ _).symm.trans
    (root'_linear_diagonalExtendedAffineWeylGroupMulEquiv g p x)

/-- **The action of the finite part on the root indices**: the finite part of `(a, w)` sends the
index `(i, j)` to `(w i, w j)`. -/
theorem weylGroupToPerm_diagonalExtendedAffineWeylGroupMulEquiv_apply
    (g : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n))
    (p : DiagonalRootIndex.{u} n) :
    (diagonalRootDatum.{u} n).weylGroupToPerm
      ((diagonalRootDatum.{u} n).extendedAffineWeylGroupToWeylGroup
        (diagonalExtendedAffineWeylGroupMulEquiv n g)) p =
      SplitTorus.coordinatePermRootIndex (Equiv.ulift.symm.permCongrHom g.right) p := by
  rw [← Equiv.eq_symm_apply, weylGroupToPerm_diagonalExtendedAffineWeylGroupMulEquiv_symm_apply]
  apply Subtype.ext
  simp [SplitTorus.coordinatePermRootIndex_coe, Equiv.permCongr_apply]

/-- **The inversions of a permutation**, for the standard base of `GL_(n+1)`: the positive root
`e_i - e_j`, with `i < j`, is an inversion of the finite part of `(a, w)` exactly when
`w j < w i`. -/
theorem mem_inversions_diagonalExtendedAffineWeylGroupMulEquiv_iff {n : ℕ}
    {g : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
    {p : DiagonalRootIndex.{u} (n + 1)} :
    p ∈ inversions (diagonalRootDatum.{u} (n + 1)) (diagonalRootBase n)
      ((diagonalRootDatum.{u} (n + 1)).extendedAffineWeylGroupToWeylGroup
        (diagonalExtendedAffineWeylGroupMulEquiv _ g)) ↔
      p.val.1.down < p.val.2.down ∧ g.right p.val.2.down < g.right p.val.1.down := by
  have hne : g.right p.val.2.down ≠ g.right p.val.1.down :=
    g.right.injective.ne fun h ↦ p.property (ULift.down_injective h.symm)
  rw [mem_inversions, diagonalRootBase_isPos_iff, diagonalRootBase_isPos_iff,
    weylGroupToPerm_diagonalExtendedAffineWeylGroupMulEquiv_apply]
  simp [SplitTorus.coordinatePermRootIndex_coe, Equiv.permCongr_apply, hne.le_iff_lt]

/-- The element `t_a y` of `ℤ ^ n ⋊ S_n` in terms of the root datum, as a product of a translation
and an element of the finite Weyl group. -/
theorem diagonalExtendedAffineWeylGroupMulEquiv_inl_mul_inr
    (a : Fin n → Multiplicative ℤ) (y : Perm (Fin n)) :
    diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (.inl a * .inr y) =
      (diagonalRootDatum _).cocharacterTranslation (.ofAdd fun i ↦ (a i.down).toAdd) *
        (diagonalRootDatum _).weylGroupToExtendedAffine
          ((diagonalRootDatum _).extendedAffineWeylGroupToWeylGroup
            (diagonalExtendedAffineWeylGroupMulEquiv _ (.inr y))) := by
  simp

/-- The element `x t_a y` of `ℤ ^ n ⋊ S_n` in terms of the root datum, as a product of two
elements of the finite Weyl group and a translation. -/
theorem diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl_mul_inr
    (x y : Perm (Fin n)) (a : Fin n → Multiplicative ℤ) :
    diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (.inr x * .inl a * .inr y) =
      (diagonalRootDatum _).weylGroupToExtendedAffine
          ((diagonalRootDatum _).extendedAffineWeylGroupToWeylGroup
            (diagonalExtendedAffineWeylGroupMulEquiv _ (.inr x))) *
        ((diagonalRootDatum _).cocharacterTranslation (.ofAdd fun i ↦ (a i.down).toAdd) *
          (diagonalRootDatum _).weylGroupToExtendedAffine
            ((diagonalRootDatum _).extendedAffineWeylGroupToWeylGroup
              (diagonalExtendedAffineWeylGroupMulEquiv _ (.inr y)))) := by
  simp [mul_assoc]

/-- **The longest permutation is the longest element** of the Weyl group of `GL_(n+1)` for the
standard base. -/
theorem extendedAffineWeylGroupToWeylGroup_diagonalExtendedAffineWeylGroupMulEquiv_inr_revPerm
    (n : ℕ) :
    (diagonalRootDatum.{u} (n + 1)).extendedAffineWeylGroupToWeylGroup
        (diagonalExtendedAffineWeylGroupMulEquiv _ (.inr Fin.revPerm)) =
      longestElement (diagonalRootDatum.{u} (n + 1)) (diagonalRootBase n) := by
  rw [eq_longestElement_iff]
  ext p
  rw [mem_inversions_diagonalExtendedAffineWeylGroupMulEquiv_iff, mem_posRoots,
    diagonalRootBase_isPos_iff]
  simp

/-- **The longest element reverses the coordinates of a character** of the diagonal torus of
`GL_(n+1)`. -/
@[simp]
theorem longestElement_smul_apply (x : ULift.{u} (Fin (n + 1)) →₀ ℤ) (a : ULift.{u} (Fin (n + 1))) :
    (longestElement (diagonalRootDatum.{u} (n + 1)) (diagonalRootBase n) • x) a =
      x ⟨a.down.rev⟩ := by
  rw [← extendedAffineWeylGroupToWeylGroup_diagonalExtendedAffineWeylGroupMulEquiv_inr_revPerm,
    diagonalExtendedAffineWeylGroupMulEquiv_inr,
    RootPairing.extendedAffineWeylGroupToWeylGroup_weylGroupToExtendedAffine,
    diagonalWeylGroupMulEquivCoordinateWeylGroup_symm_smul_apply,
    SplitTorus.coordinatePermMulEquivWeylGroup_smul_apply]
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
  rw [RootPairing.Base.iwahoriWeylLength_eq_sum_toNat _ _
    (root'_linear_diagonalExtendedAffineWeylGroupMulEquiv g)]
  simp [diagonalRootBase_isPos_iff, diagonalRootDatum_root'_apply,
    SplitTorus.coordinatePermRootIndex_coe, Equiv.permCongr_apply]

/-- **The shift of the fundamental alcove in permutation and translation coordinates.** The two
indicators give the integer parts of the root `(i, j)` on the permuted alcove and on the standard
one. -/
theorem alcoveShift_diagonalExtendedAffineWeylGroupMulEquiv (n : ℕ)
    (g : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1)))
    (p : DiagonalRootIndex.{u} (n + 1)) :
    (diagonalRootBase n).alcoveShift (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ g) p =
      (g.left p.val.1.down).toAdd - (g.left p.val.2.down).toAdd +
        (if g.right.symm p.val.1.down < g.right.symm p.val.2.down then 0 else -1) -
          if p.val.1.down < p.val.2.down then 0 else -1 := by
  classical
  rw [RootPairing.Base.alcoveShift_def,
    weylGroupToPerm_diagonalExtendedAffineWeylGroupMulEquiv_symm_apply]
  simp [diagonalRootBase_isPos_iff, diagonalRootDatum_root'_apply,
    SplitTorus.coordinatePermRootIndex_coe, Equiv.permCongr_apply]

/-- For `w = (a, r)`, the shift of the fundamental alcove by `w⁻¹` along the root `e_i - e_j` is
nonnegative exactly when `[r j < r i] ≤ [j < i] + a (r j) - a (r i)`. This is the condition on the
entry `(i, j)` of a matrix in
`iwahoriWeylLift_mul_map_mul_inv_mem_map_upperTriangularCongruenceSubgroup_of_ite_le`. -/
theorem alcoveShift_inv_diagonalExtendedAffineWeylGroupMulEquiv_nonneg_iff
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1)))
    (p : DiagonalRootIndex.{u} (n + 1)) :
    0 ≤ (diagonalRootBase n).alcoveShift (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ w)⁻¹ p ↔
      (if w.right p.val.2.down < w.right p.val.1.down then 1 else 0) ≤
        (if p.val.2.down < p.val.1.down then 1 else 0) +
          (w.left (w.right p.val.2.down)).toAdd - (w.left (w.right p.val.1.down)).toAdd := by
  have hne : p.val.1.down ≠ p.val.2.down := ULift.down_injective.ne p.property
  have hne' := w.right.injective.ne hne
  have hinv (m : Fin (n + 1)) : (w⁻¹.left m).toAdd = -(w.left (w.right m)).toAdd := by simp
  rw [← map_inv, alcoveShift_diagonalExtendedAffineWeylGroupMulEquiv]
  simp only [SemidirectProduct.inv_right, ← Perm.inv_def, inv_inv, hinv]
  split_ifs <;> first | order | omega

/-- **Shrunken elements in coordinates.** Let `λ` be nonincreasing and not constant on the
inversions of `y⁻¹`, so that `x t_λ y` is in dominant normal form. All shifts of the fundamental
alcove `A` by `x t_λ y` are nonzero if and only if for all `i < j` with `x i < x j` the difference
`λ i - λ j` is at least `1`, and at least `2` if `(i, j)` is an inversion of `y⁻¹`.

The shifts are nonzero exactly when the image of `A` meets no strip `0 < α < 1` for a positive root
`α`. So this says that `x t_λ y` is shrunken for the base alcove `A`, with `t_λ` acting as the
translation by `λ`. For the base alcove `-A`, with `t^λ` acting as the translation by `-λ`, the
criterion `RootPairing.isShrunken_coweightAffineHom_mul_constVAdd_neg_mul_iff` has the same
inequalities. -/
theorem forall_alcoveShift_inr_mul_inl_mul_inr_ne_zero_iff {n : ℕ} {x y : Perm (Fin (n + 1))}
    {lam : Fin (n + 1) → ℤ} (hlam : Antitone lam)
    (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → lam i ≠ lam j) :
    (∀ p : DiagonalRootIndex.{u} (n + 1), (diagonalRootBase n).alcoveShift
        (diagonalExtendedAffineWeylGroupMulEquiv.{u} _
          (.inr x * .inl (fun i ↦ .ofAdd (lam i)) * .inr y)) p ≠ 0) ↔
      ∀ i j, i < j → x i < x j → (if y⁻¹ j < y⁻¹ i then 2 else 1) ≤ lam i - lam j := by
  have hshift (i j : Fin (n + 1)) (hij : i ≠ j) :
      (diagonalRootBase n).alcoveShift (diagonalExtendedAffineWeylGroupMulEquiv.{u} _
          (.inr x * .inl (fun i ↦ .ofAdd (lam i)) * .inr y))
        ⟨(.up (x i), .up (x j)), by simpa using hij⟩ =
      lam i - lam j + (if y⁻¹ i < y⁻¹ j then 0 else -1) - if x i < x j then 0 else -1 := by
    have h (k) : (x * y).symm (x k) = y⁻¹ k := by
      rw [Equiv.symm_apply_eq]
      simp
    rw [alcoveShift_diagonalExtendedAffineWeylGroupMulEquiv]
    simp [h]
  refine ⟨fun h i j hij hxij ↦ ?_, fun h p ↦ ?_⟩
  · have hne := h ⟨(.up (x i), .up (x j)), by simpa using hij.ne⟩
    have hle := hlam hij.le
    have hy := hy i j hij
    have hinv := y⁻¹.injective.ne hij.ne
    rw [hshift i j hij.ne, ite_eq_left hxij] at hne
    split_ifs at hne ⊢ <;> omega
  · obtain ⟨⟨⟨i⟩, ⟨j⟩⟩, hp⟩ := p
    obtain ⟨i, rfl⟩ := x.surjective i
    obtain ⟨j, rfl⟩ := x.surjective j
    have hij : i ≠ j := by simpa using hp
    rw [hshift i j hij]
    have hx := x.injective.ne hij
    have hinv := y⁻¹.injective.ne hij
    rcases hij.lt_or_gt with hij | hij
    all_goals
      have hle := hlam hij.le
      have hy := hy _ _ hij
      have h := h _ _ hij
      split_ifs at h ⊢ <;> omega

/-- If a power of `g` is the translation by `x`, then `x` is invariant under the permutation of `g`,
since `g` commutes with its powers. -/
theorem apply_up_right_apply_eq_of_isNormTranslation {n m : ℕ}
    {g : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)}
    {x : ULift.{u} (Fin n) → ℤ}
    (h : (diagonalRootDatum.{u} n).extendedAffineWeylGroup.subtype.IsNormTranslation
      (.id _) (diagonalExtendedAffineWeylGroupMulEquiv n g) m x) (i : Fin n) :
    x (.up (g.right i)) = x (.up i) := by
  -- The identity endomorphism fixes `g`, so the linear part of `g` fixes the translation vector.
  have h' := (MonoidHom.isNormTranslation_apply_iff h.isPeriodicPt).1 h
  have hx := congrFun (congr($(h.map_twistedNorm_eq.symm.trans h'.map_twistedNorm_eq) 0))
    (.up (g.right i))
  simpa using hx

/-- **Translations are straight** in the extended affine Weyl group of `GL_(n+1)`. -/
theorem isStraight_diagonalExtendedAffineWeylGroupMulEquiv_inl {n : ℕ}
    [DecidableEq (diagonalRootDatum.{u} (n + 1)).rationalRootSystem.Component]
    (a : Fin (n + 1) → Multiplicative ℤ) :
    (MonoidHom.id _).IsStraight (diagonalRootBase n).iwahoriWeylLength
      (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (SemidirectProduct.inl a)) := by
  rw [diagonalExtendedAffineWeylGroupMulEquiv_inl]
  exact RootPairing.Base.isStraight_cocharacterTranslation_of_apply_eq_self rfl

/-- **Straight elements in permutation and translation coordinates.** Let a power of `g` be the
translation by `x`, so that `x` is a positive multiple of the Newton point of `g`. Then `g` is
straight if and only if it is fundamental for `x`: for all `i` and `j` with `x i ≤ x j`, conjugation
by a monomial lift of `g` (`TauCeti.GeneralLinear.iwahoriWeylLift`) for a uniformizer maps the
entries which the Iwahori subgroup allows at `(i, j)` to entries which it allows at
`(g.right i, g.right j)`. The two indicators are the least valuations of these entries. -/
theorem isStraight_diagonalExtendedAffineWeylGroupMulEquiv_iff {n m : ℕ}
    [DecidableEq (diagonalRootDatum.{u} (n + 1)).rationalRootSystem.Component]
    {g : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
    {x : ULift.{u} (Fin (n + 1)) → ℤ}
    (h : (diagonalRootDatum.{u} (n + 1)).extendedAffineWeylGroup.subtype.IsNormTranslation
      (.id _) (diagonalExtendedAffineWeylGroupMulEquiv _ g) m x) :
    (MonoidHom.id _).IsStraight (diagonalRootBase n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ g) ↔
      ∀ i j, x (.up i) ≤ x (.up j) →
        (if g.right j < g.right i then 1 else 0) ≤ (if j < i then 1 else 0) +
          (g.left (g.right j)).toAdd - (g.left (g.right i)).toAdd := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero h.ne_zero
  have hν (p : DiagonalRootIndex.{u} (n + 1)) :
      0 ≤ ((diagonalRootDatum.{u} (n + 1)).baseChange ℚ).root' p
        ((diagonalRootDatum.{u} (n + 1)).extendedAffineWeylGroup.subtype.newtonPoint (.id _)
          (diagonalExtendedAffineWeylGroupMulEquiv _ g)) ↔ x p.val.2 ≤ x p.val.1 := by
    rw [RootPairing.root'_newtonPoint_nonneg_iff h, diagonalRootDatum_root'_apply, sub_nonneg]
  rw [RootPairing.Base.isStraight_iff_forall_alcoveShift_nonneg (one_mem _) (fun f ↦ by simp)
    (mk_mem_periodicPts hm h.isPeriodicPt)]
  simp only [hν, alcoveShift_diagonalExtendedAffineWeylGroupMulEquiv]
  have hx := apply_up_right_apply_eq_of_isNormTranslation h
  have hx' (i : Fin (n + 1)) : x (.up (g.right.symm i)) = x (.up i) := by
    rw [← hx, apply_symm_apply]
  refine ⟨fun hs i j hij ↦ ?_, fun hs p hp ↦ ?_⟩
  · obtain rfl | hne := eq_or_ne i j
    · simp
    have := hs ⟨(.up (g.right j), .up (g.right i)), by simpa using hne.symm⟩ (by simpa [hx])
    simp only [symm_apply_apply] at this
    split_ifs at this ⊢ <;> omega
  · have := hs (g.right.symm p.val.2.down) (g.right.symm p.val.1.down) (by simpa [hx'])
    simp only [apply_symm_apply] at this
    split_ifs at this ⊢ <;> omega

/-- **Two straight elements of the Iwahori–Weyl group of split `GL_n` are conjugate exactly when
they have the same dominant Newton point**, for every base of the diagonal root datum. -/
theorem twistedConjClasses_mk_eq_mk_iff_dominantNewtonPoint_eq_of_isStraight
    (b : (diagonalRootDatum.{u} n).Base)
    [DecidableEq (diagonalRootDatum.{u} n).rationalRootSystem.Component]
    {v w : (diagonalRootDatum.{u} n).extendedAffineWeylGroup}
    (hv : (MonoidHom.id _).IsStraight b.iwahoriWeylLength v)
    (hw : (MonoidHom.id _).IsStraight b.iwahoriWeylLength w) :
    MonoidHom.TwistedConjClasses.mk (.id _) v = .mk _ w ↔
      b.dominantNewtonPoint (.id _) v = b.dominantNewtonPoint (.id _) w :=
  RootPairing.Base.twistedConjClasses_mk_eq_mk_iff_dominantNewtonPoint_eq_of_isStraight
    (μ := (1 : Unit →* _)) (φ := ()) (one_mem _) IsOfFinOrder.one (fun _ ↦ one_mem _)
    (fun _ ↦ by simp) hv hw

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

/-- For a decreasing vector `a` the cocharacter of `GL_(n+1)` with coordinates `a` is dominant for
the standard base. -/
theorem toAdd_comp_down_mem_dominantChamber {n : ℕ} {a : Fin (n + 1) → Multiplicative ℤ}
    (ha : Antitone a) :
    (fun i ↦ (a i.down).toAdd) ∈
      RootPairing.dominantChamber (diagonalRootDatum.{u} (n + 1)).flip (diagonalRootBase n).flip :=
  mem_dominantChamber_flip_diagonalRootBase_iff.2 fun _ _ h ↦ Multiplicative.toAdd_le.2 (ha h)

section FiniteFactor

variable {n : ℕ} [DecidableEq (diagonalRootDatum.{u} (n + 1)).rationalRootSystem.Component]
  {a : Fin (n + 1) → Multiplicative ℤ}

open RootPairing.Base in
/-- **Minimality of `t_a y`**: the product of the translation by `a` and the permutation `y` has
minimal length in its coset under the finite Weyl group exactly when the vector `a` is decreasing
and no inversion of `y⁻¹` is orthogonal to `a`. -/
theorem isMinimalInFiniteCoset_diagonalExtendedAffineWeylGroupMulEquiv_inl_mul_inr_iff
    {y : Perm (Fin (n + 1))} :
    (diagonalRootBase.{u} n).IsMinimalInFiniteCoset
        (diagonalExtendedAffineWeylGroupMulEquiv _ (.inl a * .inr y)) ↔
      Antitone a ∧ ∀ i j, i < j → y⁻¹ j < y⁻¹ i → a i ≠ a j := by
  rw [diagonalExtendedAffineWeylGroupMulEquiv_inl_mul_inr,
    isMinimalInFiniteCoset_cocharacterTranslation_mul_weylGroupToExtendedAffine_iff,
    mem_dominantChamber_flip_diagonalRootBase_iff]
  refine and_congr ⟨fun h i j hij ↦ Multiplicative.toAdd_le.1 (h hij),
    fun h i j hij ↦ Multiplicative.toAdd_le.2 (h hij)⟩ ?_
  simp only [← map_inv, mem_inversions_diagonalExtendedAffineWeylGroupMulEquiv_iff,
    diagonalRootDatum_root'_apply, sub_ne_zero, Multiplicative.toAdd.injective.ne_iff]
  exact ⟨fun h i j hij hy ↦ h ⟨(⟨i⟩, ⟨j⟩), by simpa using hij.ne⟩ ⟨hij, hy⟩,
    fun h p hp ↦ h _ _ hp.1 hp.2⟩

omit [DecidableEq (diagonalRootDatum.{u} (n + 1)).rationalRootSystem.Component] in
/-- **The finite factor of `x t_a y`** is `σ⁻¹(y) x`, for every automorphism `σ` of the based root
datum, a decreasing vector `a` and permutations `x` and `y` such that no inversion of `y⁻¹` is
orthogonal to `a`. -/
theorem finiteFactor_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl_mul_inr
    (σ : (diagonalRootBase.{u} n).basedAut) (ha : Antitone a) {y : Perm (Fin (n + 1))}
    (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → a i ≠ a j) (x : Perm (Fin (n + 1))) :
    (diagonalRootBase.{u} n).finiteFactor σ
        (diagonalExtendedAffineWeylGroupMulEquiv _ (.inr x * .inl a * .inr y)) =
      (diagonalRootBase n).conjWeylGroup σ⁻¹
          ((diagonalRootDatum _).extendedAffineWeylGroupToWeylGroup
            (diagonalExtendedAffineWeylGroupMulEquiv _ (.inr y))) *
        (diagonalRootDatum _).extendedAffineWeylGroupToWeylGroup
          (diagonalExtendedAffineWeylGroupMulEquiv _ (.inr x)) := by
  classical
  have h :=
    isMinimalInFiniteCoset_diagonalExtendedAffineWeylGroupMulEquiv_inl_mul_inr_iff.{u}.2 ⟨ha, hy⟩
  rw [diagonalExtendedAffineWeylGroupMulEquiv_inl_mul_inr] at h
  rw [diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl_mul_inr, h.finiteFactor_eq]

open RootPairing.Base in
/-- **The length of `x t_λ`** for a decreasing vector `λ` and a permutation `x` is
`ℓ(η_σ(x t_λ)) + ℓ(t_λ)`, for the finite factor `η_σ` (`RootPairing.Base.finiteFactor`) of every
automorphism `σ` of the based root datum. -/
theorem iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl_eq_finiteFactor_add
    (σ : (diagonalRootBase.{u} n).basedAut) (ha : Antitone a) (x : Perm (Fin (n + 1))) :
    (diagonalRootBase n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (.inr x * .inl a)) =
      (inversions _ (diagonalRootBase n) ((diagonalRootBase n).finiteFactor σ
        (diagonalExtendedAffineWeylGroupMulEquiv _ (.inr x * .inl a)))).ncard +
        (diagonalRootBase n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (.inl a)) := by
  rw [map_mul, diagonalExtendedAffineWeylGroupMulEquiv_inl,
    diagonalExtendedAffineWeylGroupMulEquiv_inr]
  exact
    iwahoriWeylLength_weylGroupToExtendedAffine_mul_cocharacterTranslation_eq_finiteFactor_add
      σ (toAdd_comp_down_mem_dominantChamber ha) _

open RootPairing.Base in
/-- **The length of `w₀ t_λ y`** is `ℓ(η_σ(w₀ t_λ y)) + ℓ(t_λ)`, where `w₀` is the longest
permutation, `λ` is a decreasing vector and `y` is a permutation such that no inversion of `y⁻¹` is
orthogonal to `λ`. Here `η_σ` is the finite factor (`RootPairing.Base.finiteFactor`) for any
automorphism `σ` of the based root datum. -/
theorem iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv_revPerm_mul_eq_finiteFactor_add
    (σ : (diagonalRootBase.{u} n).basedAut) (ha : Antitone a) {y : Perm (Fin (n + 1))}
    (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → a i ≠ a j) :
    (diagonalRootBase n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (.inr Fin.revPerm * .inl a * .inr y)) =
      (inversions _ (diagonalRootBase n) ((diagonalRootBase n).finiteFactor σ
        (diagonalExtendedAffineWeylGroupMulEquiv _
          (.inr Fin.revPerm * .inl a * .inr y)))).ncard +
        (diagonalRootBase n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (.inl a)) := by
  have h :=
    isMinimalInFiniteCoset_diagonalExtendedAffineWeylGroupMulEquiv_inl_mul_inr_iff.{u}.2 ⟨ha, hy⟩
  rw [diagonalExtendedAffineWeylGroupMulEquiv_inl_mul_inr,
    isMinimalInFiniteCoset_cocharacterTranslation_mul_weylGroupToExtendedAffine_iff] at h
  rw [diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl_mul_inr,
    extendedAffineWeylGroupToWeylGroup_diagonalExtendedAffineWeylGroupMulEquiv_inr_revPerm,
    diagonalExtendedAffineWeylGroupMulEquiv_inl]
  exact iwahoriWeylLength_longestElement_mul_eq_finiteFactor_add σ h.1 h.2

/-- If the transposition of the indices `k` and `k + 1` lengthens `w = (x, r)` from the left, then
`x k ≥ x (k + 1)`, and the inequality is strict if `r⁻¹` reverses the order of `k` and `k + 1`. -/
theorem ite_le_toAdd_left_sub_of_iwahoriWeylLength_lt
    {w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))} {k : Fin n}
    (hw : (diagonalRootBase.{u} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w) <
      (diagonalRootBase.{u} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (.inr (swap k.castSucc k.succ) * w))) :
    (if w.right⁻¹ k.castSucc < w.right⁻¹ k.succ then 0 else 1) ≤
      (w.left k.castSucc).toAdd - (w.left k.succ).toAdd := by
  have h : 0 ≤ (diagonalRootBase.{u} n).alcoveShift
      (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w) (diagonalSimpleRootIndex n k) := by
    have h := (diagonalRootBase.{u} n).iwahoriWeylLength_ofIdx_mul
      ((mem_diagonalRootBase_support n _).2 ⟨k, rfl⟩) (diagonalExtendedAffineWeylGroupMulEquiv _ w)
    rw [← diagonalExtendedAffineWeylGroupMulEquiv_inr_swap_castSucc_succ, ← map_mul] at h
    by_contra hneg
    rw [ite_eq_right hneg] at h
    omega
  simp only [alcoveShift_diagonalExtendedAffineWeylGroupMulEquiv, diagonalSimpleRootIndex_fst,
    diagonalSimpleRootIndex_snd, k.castSucc_lt_succ, ite_true, ← Perm.inv_def] at h
  split_ifs at h ⊢ <;> omega

end FiniteFactor

/-! ### Monomial matrices -/

section Lift

variable {ι k k' : Type*} [Fintype ι] [DecidableEq ι] [CommRing k] [CommRing k']

/-- The lift of the extended affine Weyl group to monomial matrices over `k`, for a unit `u` of
`k`. The translation by `a` is sent to the diagonal matrix with entries `u ^ (-a i)`, and a
permutation to its permutation matrix. So conjugation by the lift of the translation by `a`
multiplies the entry `(i, j)` of a matrix by `u ^ (a j - a i)`. For a uniformizer `u` of a
discretely valued field this lifts the Iwahori–Weyl group. -/
def iwahoriWeylLift (u : kˣ) :
    PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι →* GL ι k :=
  SemidirectProduct.lift
    (Matrix.GeneralLinearGroup.diagonal.comp ((zpowersHom kˣ u⁻¹).compLeft ι)) permutationGL
    fun σ ↦ MonoidHom.ext fun a ↦ by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        permutationGL_mul_diagGL, mul_inv_cancel_right]
      exact congrArg _ (funext fun i ↦ by simp)

/-- The lift of the translation by `a` is the diagonal matrix with entries `u ^ (-a i)`. -/
@[simp]
theorem iwahoriWeylLift_inl (u : kˣ) (a : ι → Multiplicative ℤ) :
    iwahoriWeylLift u (SemidirectProduct.inl a) =
      Matrix.GeneralLinearGroup.diagonal fun i ↦ u ^ (-(a i).toAdd) := by
  rw [iwahoriWeylLift, SemidirectProduct.lift_inl, MonoidHom.comp_apply]
  exact congrArg _ (funext fun i ↦ by simp)

/-- The lift of a permutation is its permutation matrix. -/
@[simp]
theorem iwahoriWeylLift_inr (u : kˣ) (σ : Perm ι) :
    iwahoriWeylLift u (SemidirectProduct.inr σ) = permutationGL σ :=
  SemidirectProduct.lift_inr _ _ _ σ

/-- The lift of `(a, σ)` is the product of the diagonal matrix with entries `u ^ (-a i)` and the
permutation matrix of `σ`. -/
theorem iwahoriWeylLift_apply (u : kˣ)
    (g : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι) :
    iwahoriWeylLift u g =
      Matrix.GeneralLinearGroup.diagonal (fun i ↦ u ^ (-(g.left i).toAdd)) *
        permutationGL g.right := by
  rw [← iwahoriWeylLift_inl, ← iwahoriWeylLift_inr u, ← map_mul,
    SemidirectProduct.inl_left_mul_inr_right]

/-- The lift of the translation by the constant vector `-m` is the scalar matrix of `u ^ m`. -/
theorem iwahoriWeylLift_inl_const (u : kˣ) (m : ℤ) :
    iwahoriWeylLift u (SemidirectProduct.inl fun _ : ι ↦ .ofAdd (-m)) =
      Matrix.GeneralLinearGroup.scalar ι (u ^ m) := by
  rw [iwahoriWeylLift_inl, ← diagGL_const]
  simp

/-- The standard lift of an Iwahori–Weyl element is a monomial matrix. -/
@[simp]
theorem _root_.Units.iwahoriWeylLift_mem_monomialGL {n : ℕ} (u : kˣ)
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)) :
    iwahoriWeylLift u w ∈ monomialGL k n := by
  rw [iwahoriWeylLift_apply]
  exact diagGL_mul_permutationGL_mem_monomialGL _ _

/-- The lift of `(a, σ)` acts on column vectors by moving the coordinate at `σ⁻¹ i` to `i` and
multiplying it by `u ^ (-a i)`. -/
theorem iwahoriWeylLift_mulVec_apply (u : kˣ)
    (g : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι) (x : ι → k) (i : ι) :
    ((iwahoriWeylLift u g).val *ᵥ x) i = (u ^ (-(g.left i).toAdd) : kˣ) * x (g.right⁻¹ i) := by
  simp [iwahoriWeylLift_apply, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal,
    Matrix.permMatrix_mulVec]

/-- If `σ` preserves the labelling `τ` of the coordinates, then the lift of `(a, σ)` lies in the
Levi subgroup of `τ`, the block-diagonal matrices for `τ`. -/
theorem iwahoriWeylLift_mem_leviSubgroup {α : Type*} {τ : ι → α} (u : kˣ)
    {g : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι} (hg : ∀ i, τ (g.right i) = τ i) :
    iwahoriWeylLift u g ∈ leviSubgroup τ k := by
  rw [iwahoriWeylLift_apply]
  exact mul_mem (diagGL_mem_leviSubgroup τ _) (permutationGL_mem_leviSubgroup hg)

/-- Conjugation by the lift of `(a, σ)` moves the entry of a matrix at `(σ⁻¹ i, σ⁻¹ j)` to the
position `(i, j)` and multiplies it by `u ^ (a j - a i)`. -/
theorem coe_iwahoriWeylLift_mul_mul_inv_apply (u : kˣ)
    (g : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι) (x : Matrix ι ι k) (i j : ι) :
    ((iwahoriWeylLift u g).val * x * (iwahoriWeylLift u g)⁻¹.val) i j =
      (u ^ ((g.left j).toAdd - (g.left i).toAdd) : kˣ) * x (g.right⁻¹ i) (g.right⁻¹ j) := by
  rw [iwahoriWeylLift_apply, coe_diagGL_mul_permutationGL_mul_mul_inv_apply, mul_right_comm,
    ← Units.val_mul, ← zpow_neg, neg_neg, ← zpow_add, neg_add_eq_sub]

/-- **The orders of the diagonal blocks of the lift.** Let the set of indices with `P` be stable
under `σ`. Then the determinant of the block of the lift of `(a, σ)` at these indices has the order
`∑ i, -a i`, over the indices `i` with `P i`, times the order of `u`. -/
theorem ord_det_toBlock_iwahoriWeylLift (v : Valuation k ℤᵐ⁰) (u : kˣ)
    {g : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι} {P : ι → Prop} [DecidablePred P]
    (hP : ∀ i, P (g.right i) ↔ P i) :
    v.ord ((iwahoriWeylLift u g).val.toBlock P P).det =
      (∑ i with P i, -(g.left i).toAdd) * v.ord (u : k) := by
  -- the block is again a diagonal matrix times a permutation matrix
  have hblock : (iwahoriWeylLift u g).val.toBlock P P =
      (Matrix.GeneralLinearGroup.diagonal (fun i : {i // P i} ↦ u ^ (-(g.left i).toAdd)) *
        permutationGL (g.right.subtypePerm hP)).val := by
    ext i j
    rw [Matrix.toBlock_apply, iwahoriWeylLift_apply, coe_mul_permutationGL_apply,
      coe_mul_permutationGL_apply]
    simp [Subtype.ext_iff]
  rw [hblock, det_diagGL_mul_permutationGL, v.ord_intCast_units_mul,
    v.ord_prod _ fun i _ ↦ ((Units.isUnit _).map v).ne_zero, Finset.sum_mul,
    ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  simp [Valuation.ord_def, map_units_zpow]

/-- The order of the determinant of the lift of `(a, σ)` is `-(∑ a i) ord u`. -/
theorem ord_det_iwahoriWeylLift (v : Valuation k ℤᵐ⁰) (u : kˣ)
    (g : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι) :
    v.ord (iwahoriWeylLift u g).val.det = -(∑ i, (g.left i).toAdd) * v.ord (u : k) := by
  -- the whole matrix is the block at all indices
  have h := ord_det_toBlock_iwahoriWeylLift v u (g := g) (P := fun _ ↦ True) fun _ ↦ Iff.rfl
  have hdet : ((iwahoriWeylLift u g).val.toBlock (fun _ ↦ True) fun _ ↦ True).det =
      (iwahoriWeylLift u g).val.det :=
    Matrix.det_submatrix_equiv_self (Equiv.subtypeUnivEquiv fun _ ↦ trivial) _
  simpa [hdet] using h

/-- Conjugation by the inverse of the lift of `(a, σ)` sends the transvection `1 + c E_ij` to
`1 + u ^ (a i - a j) c E_(σ⁻¹ i, σ⁻¹ j)`. -/
theorem iwahoriWeylLift_inv_mul_transvectionUnit_mul_iwahoriWeylLift (u : kˣ)
    (g : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι) {i j : ι} (hij : i ≠ j) (c : k) :
    (iwahoriWeylLift u g)⁻¹ * transvectionUnit hij c * iwahoriWeylLift u g =
      transvectionUnit (g.right⁻¹.injective.ne hij)
        ((u ^ ((g.left i).toAdd - (g.left j).toAdd) : kˣ) * c) := by
  rw [iwahoriWeylLift_apply, diagGL_mul_permutationGL_inv_mul_transvectionUnit_mul, mul_right_comm,
    ← Units.val_mul, ← zpow_neg, neg_neg, ← zpow_add, ← sub_eq_add_neg]

/-- A ring homomorphism sends the lift for `u` to the lift for the image of `u`. -/
@[simp]
theorem map_iwahoriWeylLift (f : k →+* k') (u : kˣ)
    (g : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι) :
    Matrix.GeneralLinearGroup.map f (iwahoriWeylLift u g) =
      iwahoriWeylLift (Units.map (f : k →* k') u) g := by
  rw [iwahoriWeylLift_apply, iwahoriWeylLift_apply, map_mul, map_permutationGL]
  congr 1
  ext i j
  simp [← map_zpow]

/-- An endomorphism of the ring which fixes `u` fixes every lift for `u`. -/
theorem map_iwahoriWeylLift_of_apply_eq {f : k →+* k} {u : kˣ} (hu : f u = u)
    (g : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι) :
    Matrix.GeneralLinearGroup.map f (iwahoriWeylLift u g) = iwahoriWeylLift u g := by
  have : Units.map (f : k →* k) u = u := Units.ext hu
  rw [map_iwahoriWeylLift, this]

end Lift

/-! ### The map on conjugacy classes -/

section Classes

open MonoidHom

variable {R : Type*} [CommRing R] {σ : R →+* R} {u : Rˣ} (hu : σ u = u)

variable (n σ) in
/-- The map from the conjugacy classes of the Iwahori–Weyl group of `GL_n` to the `σ`-conjugacy
classes of `GL_n(R)`, for an element `u` fixed by `σ`. The class of the translation by `x` is sent
to the class of the diagonal matrix with entries `u ^ x i`. So this map is given by the lifts for
`u⁻¹`, as `TauCeti.GeneralLinear.iwahoriWeylLift u` has the entries `u ^ (-x i)`. If `σ` preserves a
`ℤᵐ⁰`-valued valuation with `ord u = 1`, this is the sign for which the map preserves Kottwitz
classes and, over a field, Newton points. -/
noncomputable def mapIwahoriWeylLiftInv :
    (MonoidHom.id (diagonalRootDatum.{u} n).extendedAffineWeylGroup).TwistedConjClasses →
      (Matrix.GeneralLinearGroup.map (n := Fin n) σ).TwistedConjClasses :=
  TwistedConjClasses.map ((iwahoriWeylLift u⁻¹).comp
    (diagonalExtendedAffineWeylGroupMulEquiv.{u} n).symm.toMonoidHom) (by
      have h : Units.map (σ : R →* R) u = u := Units.ext hu
      ext1 g
      simp [h])

/-- The class of `f` is sent to the class of its lift for `u⁻¹`. -/
@[simp]
theorem mapIwahoriWeylLiftInv_mk (f : (diagonalRootDatum.{u} n).extendedAffineWeylGroup) :
    mapIwahoriWeylLiftInv n σ hu (.mk _ f) =
      .mk _ (iwahoriWeylLift u⁻¹ ((diagonalExtendedAffineWeylGroupMulEquiv n).symm f)) := by
  simp [mapIwahoriWeylLiftInv]

include hu in
/-- **Conjugate elements of the Iwahori–Weyl group have `σ`-conjugate lifts.** Here `σ` fixes the
element `u` which defines the lifts. -/
theorem mk_iwahoriWeylLift_eq_of_mk_eq
    {w w' : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)}
    (h : TwistedConjClasses.mk (.id _) (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ w) =
      .mk _ (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ w')) :
    TwistedConjClasses.mk (Matrix.GeneralLinearGroup.map σ) (iwahoriWeylLift u w) =
      .mk _ (iwahoriWeylLift u w') := by
  have hu' : σ (u⁻¹ : Rˣ) = (u⁻¹ : Rˣ) := map_units_inv_of_map_eq hu
  simpa only [mapIwahoriWeylLiftInv_mk, MulEquiv.symm_apply_apply, inv_inv] using
    congrArg (mapIwahoriWeylLiftInv n σ hu') h

/-- The image of the class of `f` has the Kottwitz invariant `(∑ i, x i) * ord u`, where `x` is the
translation part of `f`. -/
theorem kottwitzInvariant_mapIwahoriWeylLiftInv_mk {v : Valuation R ℤᵐ⁰} (hv : ∀ x, v (σ x) = v x)
    (f : (diagonalRootDatum.{u} n).extendedAffineWeylGroup) :
    TwistedConjClasses.kottwitzInvariant hv (mapIwahoriWeylLiftInv n σ hu (.mk _ f)) =
      (∑ i, f.val 0 i) * v.ord (u : R) := by
  have hord : v.ord ((u⁻¹ : Rˣ) : R) = -v.ord (u : R) := by simp [Valuation.ord_def, map_units_inv]
  have hsum : ∑ i : Fin n, f.val 0 (.up i) = ∑ i, f.val 0 i :=
    Equiv.ulift.{u}.symm.sum_comp (f.val 0)
  rw [mapIwahoriWeylLiftInv_mk, TwistedConjClasses.kottwitzInvariant_mk, ord_det_iwahoriWeylLift,
    hord, neg_mul_neg, ← hsum]
  simp

/-- **The map on classes and the Kottwitz classes.** Let `σ` preserve the valuation. If the Kottwitz
class of `c` in `π₁(GL_n) = ℤ ^ n ⧸ ℤΦ^∨` is that of the cocharacter `x`, the image of `c` has the
Kottwitz invariant `(∑ i, x i) * ord u`. So the map preserves Kottwitz classes if `ord u = 1`. The
group `π₁(GL_n)` arises here as the coinvariants for any monoid `Γ` which acts trivially. -/
theorem kottwitzInvariant_mapIwahoriWeylLiftInv {Γ : Type*} [Monoid Γ] {v : Valuation R ℤᵐ⁰}
    (hv : ∀ x, v (σ x) = v x)
    {c : (MonoidHom.id (diagonalRootDatum.{u} n).extendedAffineWeylGroup).TwistedConjClasses}
    {x : ULift.{u} (Fin n) → ℤ}
    (h : RootPairing.twistedConjClassesToCoinvariants
      (μ := (1 : Γ →* (diagonalRootDatum.{u} n).Aut)) (fun _ ↦ rfl) c =
        (diagonalRootDatum.{u} n).hodgeSharp 1 x) :
    TwistedConjClasses.kottwitzInvariant hv (mapIwahoriWeylLiftInv n σ hu c) =
      (∑ i, x i) * v.ord (u : R) := by
  obtain ⟨f, rfl⟩ := TwistedConjClasses.mk_surjective _ c
  rw [RootPairing.twistedConjClassesToCoinvariants_mk, ← sub_eq_zero, ← map_sub,
    hodgeSharp_diagonalRootDatum_one_eq_zero_iff] at h
  have hsum : ∑ i, f.val 0 i = ∑ i, x i := by simpa [sub_eq_zero] using h
  rw [kottwitzInvariant_mapIwahoriWeylLiftInv_mk, hsum]

end Classes

section Integral

open _root_.Matrix

variable {ι O L : Type*} [Fintype ι] [CommRing O] [CommRing L] [Algebra O L] {u : Lˣ} {π : O}

/-- **Conjugates of integral matrices with entries in `O`.** Let `u` be the image in the `O`-algebra
`L` of an element `π` of `O`, let `w = (a, s)` be an element of the Iwahori–Weyl group, and let the
entries of `g ∈ GL_n(O)` be `π ^ δ i j * h i j`. If `0 ≤ a (s j) - a (s i) + δ i j` whenever
`h i j ≠ 0`, then the conjugate of `g` by the lift of `w` comes from a matrix in `GL_n(O)`. Its
entry at `(s i, s j)` is `π ^ (a (s j) - a (s i) + δ i j) * h i j`. -/
theorem exists_map_eq_iwahoriWeylLift_mul_map_mul_inv [DecidableEq ι]
    (hu : (u : L) = algebraMap O L π)
    {w : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι} {g : GL ι O} (δ : ι → ι → ℕ)
    (h : Matrix ι ι O) (hg : ∀ i j, g i j = π ^ δ i j * h i j)
    (hle : ∀ i j, h i j ≠ 0 →
      0 ≤ (w.left (w.right j)).toAdd - (w.left (w.right i)).toAdd + δ i j) :
    ∃ x : GL ι O, GeneralLinearGroup.map (algebraMap O L) x =
        iwahoriWeylLift u w * GeneralLinearGroup.map (algebraMap O L) g *
          (iwahoriWeylLift u w)⁻¹ ∧
      ∀ i j, x (w.right i) (w.right j) =
        π ^ ((w.left (w.right j)).toAdd - (w.left (w.right i)).toAdd + δ i j).toNat * h i j := by
  let C : Matrix ι ι O := .of fun i j ↦
    π ^ ((w.left (w.right j)).toAdd - (w.left (w.right i)).toAdd + δ i j).toNat * h i j
  have hC (i j : ι) : C i j =
      π ^ ((w.left (w.right j)).toAdd - (w.left (w.right i)).toAdd + δ i j).toNat * h i j :=
    of_apply _ i j
  -- The offsets of the exponents add up to `0`, so the determinant does not change.
  have hdet : C.det = g.val.det := by
    have hg' : (.of fun i j ↦ π ^ δ i j * h i j) = g.val := by ext i j; rw [of_apply, hg]
    simpa [C, hg', neg_add_eq_sub] using
      h.det_pow_add_toNat_mul (fun i ↦ -(w.left (w.right i)).toAdd)
        (fun j ↦ (w.left (w.right j)).toAdd) δ
        (fun i j hlt ↦ by_contra fun h' ↦ by have := hle i j h'; omega) (by simp) π
  refine ⟨.mk'' (C.submatrix ⇑w.right⁻¹ ⇑w.right⁻¹)
    (by rw [det_submatrix_equiv_self, hdet]; exact g.isUnit.map detMonoidHom), ?_,
    fun i j ↦ by simp [hC]⟩
  ext k l
  obtain ⟨i, rfl⟩ := w.right.surjective k
  obtain ⟨j, rfl⟩ := w.right.surjective l
  simp only [Units.val_mul, coe_iwahoriWeylLift_mul_mul_inv_apply, GeneralLinearGroup.map_apply,
    GeneralLinearGroup.val_mk'', submatrix_apply, Perm.inv_def, symm_apply_apply, hC, hg]
  by_cases h0 : h i j = 0
  · simp [h0]
  · rw [map_mul, map_mul, map_pow_toNat_eq_val_zpow (algebraMap O L) hu.symm (hle i j h0),
      _root_.zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val, hu, map_pow,
      mul_assoc]

/-- **Conjugation of an integral matrix into the matrices that are upper triangular modulo `J`.**
Let `u` be the image in the `O`-algebra `L` of an element `π` of the ideal `J` of `O`, and let
`w = (a, s)` be an element of the Iwahori–Weyl group. If `a (s i) ≤ a (s j)` at each nonzero entry
`(i, j)` of `g ∈ GL_n(O)`, and `a (s i) < a (s j)` if moreover `s j < s i` and the entry is not in
`J`, then the conjugate of `g` by the lift of `w` comes from a matrix in `GL_n(O)` that is upper
triangular modulo `J`. If `O` is a local ring and `J` is its maximal ideal, these matrices form the
Iwahori subgroup. -/
theorem iwahoriWeylLift_mul_map_mul_inv_mem_map_upperTriangularCongruenceSubgroup
    [LinearOrder ι] {J : Ideal O} (hπ : π ∈ J) (hu : (u : L) = algebraMap O L π)
    {w : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι} {g : GL ι O}
    (hle : ∀ i j, g i j ≠ 0 → w.left (w.right i) ≤ w.left (w.right j))
    (hlt : ∀ i j, g i j ∉ J → w.right j < w.right i →
      w.left (w.right i) < w.left (w.right j)) :
    iwahoriWeylLift u w * GeneralLinearGroup.map (algebraMap O L) g * (iwahoriWeylLift u w)⁻¹ ∈
      (upperTriangularCongruenceSubgroup ι J).map (GeneralLinearGroup.map (algebraMap O L)) := by
  obtain ⟨x, hx, hx'⟩ := exists_map_eq_iwahoriWeylLift_mul_map_mul_inv hu (w := w) (g := g) 0 g.val
    (by simp) (by simpa using hle)
  refine ⟨x, mem_upperTriangularCongruenceSubgroup_iff.2 fun k l hlk ↦ ?_, hx⟩
  obtain ⟨i, rfl⟩ := w.right.surjective k
  obtain ⟨j, rfl⟩ := w.right.surjective l
  rw [hx']
  by_cases h : g i j ∈ J
  · exact Ideal.mul_mem_left _ _ h
  · have : (w.left (w.right i)).toAdd < (w.left (w.right j)).toAdd :=
      Multiplicative.toAdd_lt.2 (hlt i j h hlk)
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hπ _ (by simpa using this))

/-- **Conjugation of a matrix that is upper triangular modulo `π`.** Let `u` be the image of `π ∈ O`
in the `O`-algebra `L`, let `w = (a, r)` be an element of the Iwahori–Weyl group, and let
`g ∈ GL_n(O)` be upper triangular modulo `π`. Conjugation by the lift of `w` moves the position
`(i, j)` to `(r i, r j)`. If `[r j < r i] ≤ [j < i] + a (r j) - a (r i)` for every nonzero entry
`(i, j)` of `g`, then the conjugate of `g` also comes from a matrix in `GL_n(O)` that is upper
triangular modulo `π`. -/
theorem iwahoriWeylLift_mul_map_mul_inv_mem_map_upperTriangularCongruenceSubgroup_of_ite_le
    [LinearOrder ι] (hu : (u : L) = algebraMap O L π)
    {w : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι} {g : GL ι O}
    (hg : g ∈ upperTriangularCongruenceSubgroup ι (Ideal.span {π}))
    (hw : ∀ i j, g i j ≠ 0 → (if w.right j < w.right i then 1 else 0) ≤
      (if j < i then 1 else 0) + (w.left (w.right j)).toAdd - (w.left (w.right i)).toAdd) :
    iwahoriWeylLift u w * GeneralLinearGroup.map (algebraMap O L) g * (iwahoriWeylLift u w)⁻¹ ∈
      (upperTriangularCongruenceSubgroup ι (Ideal.span {π})).map
        (GeneralLinearGroup.map (algebraMap O L)) := by
  -- Divide the entries of `g` below the diagonal by `π`.
  have hh (i j : ι) : ∃ c, g i j = π ^ (if j < i then 1 else 0) * c ∧ (g i j = 0 → c = 0) := by
    by_cases h0 : g i j = 0
    · exact ⟨0, by simp [h0]⟩
    by_cases hij : j < i
    · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1
        (mem_upperTriangularCongruenceSubgroup_iff.1 hg hij)
      exact ⟨c, by simp [hij, hc], fun h ↦ absurd h h0⟩
    · exact ⟨g i j, by simp [hij], fun h ↦ absurd h h0⟩
  choose h hh h0 using hh
  have ha (i j) (hij : h i j ≠ 0) : (if w.right j < w.right i then 1 else 0) ≤
      (w.left (w.right j)).toAdd - (w.left (w.right i)).toAdd + (if j < i then 1 else 0 : ℕ) := by
    have := hw i j (mt (h0 i j) hij)
    push_cast
    omega
  obtain ⟨x, hx, hx'⟩ := exists_map_eq_iwahoriWeylLift_mul_map_mul_inv hu (w := w)
    (fun i j ↦ if j < i then 1 else 0) (.of h) (fun i j ↦ by rw [of_apply]; exact hh i j)
    fun i j hij ↦ le_trans (by split_ifs <;> decide) (ha i j (by rwa [of_apply] at hij))
  refine ⟨x, mem_upperTriangularCongruenceSubgroup_iff.2 fun k l hlk ↦
    Ideal.mem_span_singleton.2 ?_, hx⟩
  obtain ⟨i, rfl⟩ := w.right.surjective k
  obtain ⟨j, rfl⟩ := w.right.surjective l
  rw [hx', of_apply]
  by_cases hij : h i j = 0
  · simp [hij]
  · have := ha i j hij
    rw [ite_eq_left hlk] at this
    exact dvd_mul_of_dvd_left (dvd_pow_self π (by omega)) _

end Integral

section Iwahori

open DoubleCoset IsLocalRing OrderDual _root_.Matrix

variable {ι O L : Type*} [Fintype ι] [LinearOrder ι] [CommRing O] [IsLocalRing O] [CommRing L]
  [Algebra O L] {u : Lˣ} {π : O} (hπ : π ∈ maximalIdeal O) (hu : (u : L) = algebraMap O L π)

include hπ hu

/-- **Products of Iwahori double cosets.** Let `u` be the image in the `O`-algebra `L` of an element
of the maximal ideal of the local ring `O`, let `w₁ = (a, s)` and `w₂ = (c, t)` be elements of the
Iwahori–Weyl group, and let `ν` be a labelling of the indices by a linear order. Suppose that

* `h₁`: `a (s i) ≤ a (s j)` if `ν j < ν i`, with strict inequality if moreover `i < j` and
  `s j < s i`. So conjugation by the lift of `w₁` maps the part of the Iwahori subgroup `I` at the
  positions `(i, j)` with `ν j < ν i` into `I`.
* `h₂`: `c j ≤ c i` if `ν i ≤ ν j`, with strict inequality if moreover `i < j` and
  `t⁻¹ j < t⁻¹ i`. So conjugation by the inverse of the lift of `w₂` maps the part of `I` at the
  positions `(i, j)` with `ν i ≤ ν j` into `I`.

Then the product of the double cosets of `w₁` and `w₂` is the double coset of `w₁ w₂`: the product
of the lift of `w₁`, an element of `I` and the lift of `w₂` lies in the double coset of the lift of
`w₁ w₂`. -/
theorem iwahoriWeylLift_mul_mul_iwahoriWeylLift_mem_doubleCoset {α : Type*} [LinearOrder α]
    {w₁ w₂ : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι} (ν : ι → α)
    (h₁ : ∀ i j, ν j < ν i → w₁.left (w₁.right i) ≤ w₁.left (w₁.right j) ∧
      (i < j → w₁.right j < w₁.right i → w₁.left (w₁.right i) < w₁.left (w₁.right j)))
    (h₂ : ∀ i j, ν i ≤ ν j → w₂.left j ≤ w₂.left i ∧
      (i < j → w₂.right⁻¹ j < w₂.right⁻¹ i → w₂.left j < w₂.left i))
    {g : GL ι L} (hg : g ∈ (iwahori ι O).map (GeneralLinearGroup.map (algebraMap O L))) :
    iwahoriWeylLift u w₁ * g * iwahoriWeylLift u w₂ ∈
      doubleCoset (iwahoriWeylLift u (w₁ * w₂))
        ((iwahori ι O).map (GeneralLinearGroup.map (algebraMap O L)) : Set (GL ι L))
        ((iwahori ι O).map (GeneralLinearGroup.map (algebraMap O L))) := by
  obtain ⟨g, hg, rfl⟩ := hg
  obtain ⟨l, hl, h, hh, hl', hh', rfl⟩ := exists_eq_blockUnitriangular_mul_blockTriangular
    (ringJacobson_eq_maximalIdeal O).ge hg ν
  -- an entry outside the maximal ideal lies on or above the diagonal
  have hlt {k : GL ι O} (hk : k ∈ iwahori ι O) {i j : ι} (hij : k i j ∉ maximalIdeal O)
      (hne : i ≠ j) : i < j :=
    (not_lt.1 fun h ↦ hij (mem_upperTriangularCongruenceSubgroup_iff.1 hk h)).lt_of_ne hne
  have hl₀ {i j : ι} (hij : l i j ≠ 0) (hne : i ≠ j) : ν j < ν i := not_le.1 fun h ↦ hij <|
    (blockUnitriangular_iff_forall_le.1 hl' i j (toDual_le_toDual.2 h)).trans (one_apply_ne hne)
  have hl₁ := iwahoriWeylLift_mul_map_mul_inv_mem_map_upperTriangularCongruenceSubgroup hπ hu
    (w := w₁) (g := l)
    (fun i j hij ↦ by
      rcases eq_or_ne i j with rfl | hne
      exacts [le_rfl, (h₁ i j (hl₀ hij hne)).1])
    (fun i j hij hr ↦ by
      have hne : i ≠ j := by rintro rfl; exact hr.false
      exact (h₁ i j (hl₀ (fun h ↦ hij (h ▸ zero_mem _)) hne)).2 (hlt hl hij hne) hr)
  have hh₀ {i j : ι} (hij : h i j ≠ 0) : ν i ≤ ν j := not_lt.1 fun h ↦ hij (hh' h)
  have hh₂ := iwahoriWeylLift_mul_map_mul_inv_mem_map_upperTriangularCongruenceSubgroup hπ hu
    (w := w₂⁻¹) (g := h)
    (fun i j hij ↦ by simpa using (h₂ i j (hh₀ hij)).1)
    (fun i j hij hr ↦ by
      have hne : i ≠ j := by rintro rfl; exact hr.false
      simpa using
        (h₂ i j (hh₀ fun h ↦ hij (h ▸ zero_mem _))).2 (hlt hh hij hne) (by simpa using hr))
  refine mem_doubleCoset.2 ⟨_, hl₁, _, hh₂, ?_⟩
  simp only [map_mul, map_inv]
  group

/-- **The product of the Iwahori double cosets of a permutation and of `w`.** Let `w = (c, t)` be an
element of the Iwahori–Weyl group such that `c` is nonincreasing, and `c i ≠ c j` for every
inversion `(i, j)` of `t⁻¹`. Then for every permutation `s` the product of the double cosets of `s`
and `w` is the double coset of `s w`. -/
theorem iwahoriWeylLift_inr_mul_mul_iwahoriWeylLift_mem_doubleCoset (s : Perm ι)
    {w : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι} (hw : Antitone w.left)
    (hw' : ∀ i j, i < j → w.right⁻¹ j < w.right⁻¹ i → w.left i ≠ w.left j)
    {g : GL ι L} (hg : g ∈ (iwahori ι O).map (GeneralLinearGroup.map (algebraMap O L))) :
    iwahoriWeylLift u (.inr s) * g * iwahoriWeylLift u w ∈
      doubleCoset (iwahoriWeylLift u (.inr s * w))
        ((iwahori ι O).map (GeneralLinearGroup.map (algebraMap O L)) : Set (GL ι L))
        ((iwahori ι O).map (GeneralLinearGroup.map (algebraMap O L))) :=
  iwahoriWeylLift_mul_mul_iwahoriWeylLift_mem_doubleCoset hπ hu id
    (fun _ _ hij ↦ ⟨by simp, fun h ↦ absurd h hij.not_gt⟩)
    (fun i j hij ↦ ⟨hw hij, fun h h' ↦ (hw hij).lt_of_ne' (hw' i j h h')⟩) hg

end Iwahori

/-! ### The Iwahori–Bruhat decomposition -/

section IwahoriBruhat

open _root_.Matrix DoubleCoset

variable {R K ι : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] [Fintype ι] [LinearOrder ι]

/-- **The Iwahori–Bruhat decomposition over a discretely valued field.** If `u ∈ Kˣ` is the image of
a uniformizer of the discrete valuation ring `R`, every element of `GL_ι(K)` lies in the double
coset `I m_w I` of the lift `m_w` of some element `w` of the Iwahori–Weyl group, where `I` is the
Iwahori subgroup of `GL_ι(R)`. -/
theorem exists_mem_doubleCoset_iwahoriWeylLift {ϖ : R} (hϖ : Irreducible ϖ) {u : Kˣ}
    (hu : (u : K) = algebraMap R K ϖ) (g : GL ι K) :
    ∃ w : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι,
      g ∈ doubleCoset (iwahoriWeylLift u w)
        ((iwahori ι R).map (GeneralLinearGroup.map (algebraMap R K)))
        ((iwahori ι R).map (GeneralLinearGroup.map (algebraMap R K))) := by
  -- Pass to the valuation subring of `K` isomorphic to `R`.
  let A : ValuationSubring K := (ValuationRing.valuation R K).valuationSubring
  have hA : (iwahori ι A).map (GeneralLinearGroup.map (algebraMap A K)) =
      (iwahori ι R).map (GeneralLinearGroup.map (algebraMap R K)) := by
    simpa using (map_map_algebraMap_iwahori_of_surjective (m := ι) (K := K) (L := K)
      (f := ((ValuationRing.equivInteger R K : R ≃+* A) : R →+* A)) (g := RingHom.id K)
      (fun x ↦ (ValuationRing.coe_equivInteger_apply R K x).symm)
      (ValuationRing.equivInteger R K).surjective).symm
  have hle : (iwahoriOne ι A).map (GeneralLinearGroup.map (algebraMap A K)) ≤
      (iwahori ι R).map (GeneralLinearGroup.map (algebraMap R K)) :=
    hA ▸ Subgroup.map_mono iwahoriOne_le_iwahori
  obtain ⟨x, hx, t, σ, y, hy, rfl⟩ :=
    exists_eq_mul_diagGL_mul_permutationGL_mul_mem_map_iwahoriOne A g
  -- Split the entries of `t` into units of `R` and powers of `ϖ`.
  have ht (i : ι) : ∃ (e : ℤ) (v : Rˣ), t i = Units.map (algebraMap R K) v * u ^ e := by
    obtain ⟨e, v, h⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ
      (t i).ne_zero
    exact ⟨e, v, Units.ext (by simp [h, hu, Units.smul_def, Algebra.smul_def])⟩
  choose e v hv using ht
  refine ⟨⟨fun i ↦ .ofAdd (-e i), σ⟩, mem_doubleCoset.mpr
    ⟨x * GeneralLinearGroup.map (algebraMap R K) (GeneralLinearGroup.diagonal v),
      mul_mem (hle hx) (Subgroup.mem_map_of_mem _ (diagGL_mem_upperTriangularCongruenceSubgroup v)),
      y, hle hy, ?_⟩⟩
  have : t = (fun i ↦ Units.map (algebraMap R K : R →* K) (v i)) * fun i ↦ u ^ e i := funext hv
  simp [iwahoriWeylLift_apply, this, map_diagGL, mul_assoc]

end IwahoriBruhat

end TauCeti.GeneralLinear
