/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.WeylGroup
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.FiniteWeyl
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Semidirect

/-!
# Coordinates on the extended affine Weyl group of the coordinate-difference root datum

For a finite coordinate type `σ`, the extended affine Weyl group of
`SplitTorus.coordinateRootDatum σ` is the semidirect product `ℤ^σ ⋊ Perm σ` of the entire
cocharacter lattice and the permutation group of the coordinates. The pair `(a, w)` acts by
`x_i ↦ x_(w⁻¹ i) + a_i`. In these coordinates the affine reflection for the root `e_i - e_j` at
level `c` has translation `c (e_i - e_j)` and permutation `swap i j`.

## Main declarations

* `TauCeti.SplitTorus.coordinateExtendedAffineWeylGroupMulEquiv`: the multiplicative equivalence
  from `ℤ^σ ⋊ Perm σ` to the extended affine Weyl group.
* `TauCeti.SplitTorus.coordinateExtendedAffineWeylGroupMulEquiv_apply_apply`: its action on
  cocharacters.
* `TauCeti.SplitTorus.coe_coordinateExtendedAffineWeylGroupMulEquiv_eq_affineCoreflection` and
  `coordinateExtendedAffineWeylGroupMulEquiv_symm_apply_affineCoreflection`: the coordinates of the
  affine reflections.

## References

* I. G. Macdonald, *Affine Hecke Algebras and Orthogonal Polynomials* (2003), Chapters 1–2.
-/

public section

open Equiv

namespace TauCeti.SplitTorus

variable {σ : Type*} [Finite σ]

/-- The extended affine Weyl group of the coordinate-difference root datum, in the coordinates
`ℤ^σ ⋊ Perm σ`. The permutations act on the coordinates of the full cocharacter lattice. -/
noncomputable def coordinateExtendedAffineWeylGroupMulEquiv :
    PermutationWreathProduct (Multiplicative ℤ) (Perm σ) σ ≃*
      (coordinateRootDatum σ).extendedAffineWeylGroup :=
  (SemidirectProduct.congr (MulEquiv.piMultiplicative _).symm
    coordinatePermMulEquivCoreflectionGroup (by
      intro w
      ext x i
      simp)).trans
    (coordinateRootDatum σ).cocharacterSemidirectMulEquiv

/-- In affine Weyl coordinates, the action on cocharacters is permutation followed by
translation. -/
@[simp]
theorem coordinateExtendedAffineWeylGroupMulEquiv_apply_apply
    (g : PermutationWreathProduct (Multiplicative ℤ) (Perm σ) σ) (x : σ → ℤ) (i : σ) :
    (coordinateExtendedAffineWeylGroupMulEquiv g).val x i =
      x (g.right.symm i) + (g.left i).toAdd := by
  rw [coordinateExtendedAffineWeylGroupMulEquiv, MulEquiv.trans_apply,
    RootPairing.cocharacterSemidirectMulEquiv_apply_apply, Pi.add_apply]
  simp

/-- The translation coordinate of an affine automorphism is its value at the origin. -/
@[simp]
theorem coordinateExtendedAffineWeylGroupMulEquiv_symm_apply_left_apply
    (f : (coordinateRootDatum σ).extendedAffineWeylGroup) (i : σ) :
    ((coordinateExtendedAffineWeylGroupMulEquiv.symm f).left i).toAdd = f.val 0 i := by
  obtain ⟨g, rfl⟩ := coordinateExtendedAffineWeylGroupMulEquiv.surjective f
  simp

/-- The subgroup of cocharacter translations corresponds to the left factor. -/
@[simp]
theorem coordinateExtendedAffineWeylGroupMulEquiv_inl (a : σ → Multiplicative ℤ) :
    coordinateExtendedAffineWeylGroupMulEquiv (SemidirectProduct.inl a) =
      (coordinateRootDatum σ).cocharacterTranslation (.ofAdd fun i ↦ (a i).toAdd) := by
  apply Subtype.ext
  ext x i
  simp [add_comm, Equiv.Perm.one_def]

/-- The finite Weyl subgroup corresponds to the permutation factor. -/
@[simp]
theorem coordinateExtendedAffineWeylGroupMulEquiv_inr (w : Perm σ) :
    coordinateExtendedAffineWeylGroupMulEquiv (SemidirectProduct.inr w) =
      (coordinateRootDatum σ).weylGroupToExtendedAffine (coordinatePermMulEquivWeylGroup w) := by
  apply Subtype.ext
  ext x i
  obtain ⟨y, rfl⟩ := (coordinatePermMulEquivWeylGroup w).val.coweightEquiv.surjective x
  simp [RootPairing.coweightAffineHom_apply]

/-- The affine reflection at level `c` for the root indexed by `p = (i, j)` has
coordinates `(c (e_i - e_j), swap i j)`. -/
theorem coe_coordinateExtendedAffineWeylGroupMulEquiv_eq_affineCoreflection [DecidableEq σ]
    (p : CoordinateRootIndex σ) (c : ℤ) :
    (coordinateExtendedAffineWeylGroupMulEquiv
      ⟨fun i ↦ .ofAdd (c * coordinateCoroot p.val.1 p.val.2 i), swap p.val.1 p.val.2⟩).val =
      (coordinateRootDatum σ).affineCoreflection p c := by
  cases Subsingleton.elim ‹DecidableEq σ› (Classical.decEq σ)
  ext x i
  rw [coordinateExtendedAffineWeylGroupMulEquiv_apply_apply, RootPairing.affineCoreflection_apply,
    Pi.add_apply, coordinateRootDatum_coroot, coordinateRootDatum_coreflection_apply]
  simp only [symm_swap, Pi.smul_apply, smul_eq_mul, toAdd_ofAdd]

/-- The inverse coordinate equivalence sends an affine reflection to its translation and swap. -/
@[simp]
theorem coordinateExtendedAffineWeylGroupMulEquiv_symm_apply_affineCoreflection [DecidableEq σ]
    (p : CoordinateRootIndex σ) (c : ℤ)
    (h : (coordinateRootDatum σ).affineCoreflection p c ∈
      (coordinateRootDatum σ).extendedAffineWeylGroup) :
    coordinateExtendedAffineWeylGroupMulEquiv.symm
        ⟨(coordinateRootDatum σ).affineCoreflection p c, h⟩ =
      ⟨fun i ↦ .ofAdd (c * coordinateCoroot p.val.1 p.val.2 i), swap p.val.1 p.val.2⟩ := by
  apply coordinateExtendedAffineWeylGroupMulEquiv.symm_apply_eq.mpr
  exact Subtype.ext (coe_coordinateExtendedAffineWeylGroupMulEquiv_eq_affineCoreflection p c).symm

/-- The linear part of an extended affine Weyl element acts by permuting coordinates. -/
@[simp]
theorem coordinateExtendedAffineWeylGroupMulEquiv_linear_apply
    (g : PermutationWreathProduct (Multiplicative ℤ) (Perm σ) σ) (x : σ → ℤ) (i : σ) :
    (coordinateExtendedAffineWeylGroupMulEquiv g).val.linear x i = x (g.right.symm i) := by
  have h := congrFun
    (AffineEquiv.apply_eq_linear_add (coordinateExtendedAffineWeylGroupMulEquiv g).val x) i
  simpa only [Pi.add_apply, coordinateExtendedAffineWeylGroupMulEquiv_apply_apply, Pi.zero_apply,
    zero_add, add_left_inj, eq_comm] using h

/-- The permutation coordinate of an affine automorphism gives the reindexing of its
linear part. -/
theorem coordinateExtendedAffineWeylGroupMulEquiv_symm_apply_right_symm_apply
    (f : (coordinateRootDatum σ).extendedAffineWeylGroup) (x : σ → ℤ) (i : σ) :
    x ((coordinateExtendedAffineWeylGroupMulEquiv.symm f).right.symm i) = f.val.linear x i := by
  obtain ⟨g, rfl⟩ := coordinateExtendedAffineWeylGroupMulEquiv.surjective f
  simp

end TauCeti.SplitTorus
