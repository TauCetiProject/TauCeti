/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Base
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.WeylGroup
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Length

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

private noncomputable def diagonalPermMulEquiv (n : ℕ) :
    Perm (Fin n) ≃* Subgroup.closure (Set.range (diagonalRootDatum.{u} n).coreflection) :=
  (Equiv.ulift.symm.permCongrHom.trans
    SplitTorus.coordinatePermMulEquivCoreflectionGroup).trans
      (MulEquiv.subgroupCongr (by rw [diagonalRootDatum_eq_coordinateRootDatum]))

private theorem diagonalPermMulEquiv_apply (w : Perm (Fin n))
    (x : ULift.{u} (Fin n) → ℤ) (i : ULift.{u} (Fin n)) :
    (diagonalPermMulEquiv n w).val x i = x (.up (w.symm i.down)) := by
  simp [diagonalPermMulEquiv, MulEquiv.subgroupCongr_apply, Equiv.permCongr_def]

private def diagonalCoordinateMulEquiv (n : ℕ) :
    (Fin n → Multiplicative ℤ) ≃* Multiplicative (ULift.{u} (Fin n) → ℤ) :=
  (MulEquiv.piMultiplicative _).symm.trans
    (LinearEquiv.piCongrLeft' ℤ (fun _ ↦ ℤ) Equiv.ulift.symm).toAddEquiv.toMultiplicative

/-- The extended affine Weyl group of the diagonal root datum of `GL_n`, in the coordinates
`ℤ^n ⋊ S_n`. The symmetric group permutes the coordinates of the full cocharacter lattice. -/
noncomputable def diagonalExtendedAffineWeylGroupMulEquiv (n : ℕ) :
    PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n) ≃*
      (diagonalRootDatum.{u} n).extendedAffineWeylGroup :=
  (SemidirectProduct.congr (diagonalCoordinateMulEquiv n) (diagonalPermMulEquiv n) (by
    intro w
    ext x ⟨i⟩
    simp [diagonalPermMulEquiv_apply, diagonalCoordinateMulEquiv])).trans
      (diagonalRootDatum n).cocharacterSemidirectMulEquiv

/-- In affine Weyl coordinates, the action on cocharacters is permutation followed by
translation. -/
@[simp]
theorem diagonalExtendedAffineWeylGroupMulEquiv_apply_apply
    (g : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n))
    (x : ULift.{u} (Fin n) → ℤ) (i : ULift.{u} (Fin n)) :
    (diagonalExtendedAffineWeylGroupMulEquiv n g).val x i =
      x (.up (g.right.symm i.down)) + (g.left i.down).toAdd := by
  rw [diagonalExtendedAffineWeylGroupMulEquiv, MulEquiv.trans_apply,
    RootPairing.cocharacterSemidirectMulEquiv_apply_apply, Pi.add_apply]
  simp [diagonalPermMulEquiv_apply, diagonalCoordinateMulEquiv]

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

/-- The affine reflection at level `c` for the root indexed by `p = (i, j)` has
coordinates `(c (e_i - e_j), swap i j)`. Taking level zero gives the finite simple
reflections for consecutive coordinates. The highest root, from the first to the last
coordinate, at level one gives the remaining simple affine reflection in rank at least one. -/
theorem coe_diagonalExtendedAffineWeylGroupMulEquiv_eq_affineCoreflection
    (p : DiagonalRootIndex.{u} n) (c : ℤ) :
    (diagonalExtendedAffineWeylGroupMulEquiv n
      ⟨fun i ↦ .ofAdd (c * diagonalCoroot.{u} p.val.1.down p.val.2.down (.up i)),
        swap p.val.1.down p.val.2.down⟩).val =
      (diagonalRootDatum n).affineCoreflection p c := by
  ext x i
  rw [diagonalExtendedAffineWeylGroupMulEquiv_apply_apply, RootPairing.affineCoreflection_apply,
    Pi.add_apply, diagonalRootDatum_coroot, diagonalRootDatum_coreflection_apply]
  simp only [symm_swap, swap_apply_def, ULift.down_inj, Pi.smul_apply, smul_eq_mul,
    toAdd_ofAdd, ULift.up_down]
  split_ifs <;> rfl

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
  have h := congrFun
    (AffineEquiv.apply_eq_linear_add (diagonalExtendedAffineWeylGroupMulEquiv n g).val x) i
  simpa only [Pi.add_apply, diagonalExtendedAffineWeylGroupMulEquiv_apply_apply, Pi.zero_apply,
    zero_add, add_left_inj, eq_comm] using h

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

/-- A translation has length zero exactly when its cocharacter is scalar. -/
theorem iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv_inl_eq_zero_iff (n : ℕ)
    [DecidableEq (diagonalRootDatum.{u} (n + 1)).rationalRootSystem.Component]
    (a : Fin (n + 1) → Multiplicative ℤ) :
    (diagonalRootBase n).iwahoriWeylLength
      (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (SemidirectProduct.inl a)) = 0 ↔
        ∀ i j, a i = a j := by
  rw [diagonalExtendedAffineWeylGroupMulEquiv_inl,
    RootPairing.Base.iwahoriWeylLength_cocharacterTranslation_eq_zero_iff]
  simp only [diagonalRootDatum_root'_apply, sub_eq_zero]
  constructor
  · intro h i j
    by_cases hij : i = j
    · simp [hij]
    · let p : DiagonalRootIndex.{u} (n + 1) :=
        ⟨(.up i, .up j), fun h ↦ hij (congrArg ULift.down h)⟩
      exact Multiplicative.toAdd.injective (h p)
  · intro h p
    rw [h p.val.1.down p.val.2.down]

end TauCeti.GeneralLinear
