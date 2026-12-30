/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Prod
public import TauCeti.LinearAlgebra.SymplecticGroup.Sum
import TauCeti.LinearAlgebra.BilinearForm.Isometry

/-!
# Products of symplectic bases

The product of a basis indexed by `l ⊕ l` and a basis indexed by `m ⊕ m` is indexed by
`(l ⊕ l) ⊕ (m ⊕ m)`. Regrouped by `Equiv.sumSumSumComm` it is indexed by `(l ⊕ m) ⊕ (l ⊕ m)`, the
shape of a symplectic basis. This file computes the matrix of an orthogonal sum of bilinear forms
in the regrouped basis. In particular the orthogonal sum of the standard symplectic forms on
`R^{l ⊕ l}` and `R^{m ⊕ m}` is isometric to the standard symplectic form on `R^{(l ⊕ m) ⊕ (l ⊕ m)}`.

## Main definitions

* `LinearMap.BilinForm.toBilin'JProdIsometryEquiv`: the isometry from the orthogonal sum of two
  standard symplectic forms to the standard symplectic form.

## Main results

* `LinearMap.BilinForm.toMatrix_prod_reindex_sumSumSumComm`: the matrix of an orthogonal sum is the
  symplectic direct sum `Matrix.symplecticSum` of the matrices of the two forms.
* `LinearMap.BilinForm.toMatrix_prod_reindex_sumSumSumComm_eq_J`: the regrouped product of two
  symplectic bases is a symplectic basis of the orthogonal sum.
-/

public section

open Matrix Module

namespace LinearMap.BilinForm

/-- **The matrix of an orthogonal sum in regrouped coordinates.** In the product of a basis indexed
by `l ⊕ l` and a basis indexed by `m ⊕ m`, regrouped by `Equiv.sumSumSumComm`, the matrix of the
orthogonal sum of two forms is the symplectic direct sum of their matrices. -/
theorem toMatrix_prod_reindex_sumSumSumComm {R M N l m : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] [Fintype l] [DecidableEq l] [Fintype m]
    [DecidableEq m] (B : LinearMap.BilinForm R M) (C : LinearMap.BilinForm R N)
    (b : Basis (l ⊕ l) R M) (c : Basis (m ⊕ m) R N) :
    LinearMap.BilinForm.toMatrix ((b.prod c).reindex (Equiv.sumSumSumComm l m l m).symm)
        (B.prod C) =
      symplecticSum (LinearMap.BilinForm.toMatrix b B) (LinearMap.BilinForm.toMatrix c C) := by
  rw [symplecticSum_def, ← toMatrix_prod]
  ext i j
  simp [LinearMap.BilinForm.toMatrix_apply]

/-- **The product of symplectic bases.** If the matrices of `B` and `C` in the bases `b` and `c` are
the standard symplectic matrices, then so is the matrix of the orthogonal sum `B.prod C` in the
product basis, regrouped by `Equiv.sumSumSumComm`. -/
theorem toMatrix_prod_reindex_sumSumSumComm_eq_J {R M N l m : Type*} [CommRing R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] [Fintype l] [DecidableEq l] [Fintype m]
    [DecidableEq m] {B : LinearMap.BilinForm R M} {C : LinearMap.BilinForm R N}
    {b : Basis (l ⊕ l) R M} {c : Basis (m ⊕ m) R N}
    (hb : LinearMap.BilinForm.toMatrix b B = J l R)
    (hc : LinearMap.BilinForm.toMatrix c C = J m R) :
    LinearMap.BilinForm.toMatrix ((b.prod c).reindex (Equiv.sumSumSumComm l m l m).symm)
        (B.prod C) = J (l ⊕ m) R := by
  rw [toMatrix_prod_reindex_sumSumSumComm, hb, hc, symplecticSum_J]

section Standard

variable (R l m : Type*) [CommRing R] [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m]

/-- **The orthogonal sum of standard symplectic forms is standard.** The isometry regroups the
coordinates along `Equiv.sumSumSumComm`. -/
noncomputable def toBilin'JProdIsometryEquiv :
    ((toBilin' (J l R)).prod (toBilin' (J m R))).IsometryEquiv (toBilin' (J (l ⊕ m) R)) :=
  (((Pi.basisFun R (l ⊕ l)).prod (Pi.basisFun R (m ⊕ m))).reindex
    (Equiv.sumSumSumComm l m l m).symm).isometryEquivOfToMatrixEq
      (Pi.basisFun R ((l ⊕ m) ⊕ (l ⊕ m))) <| by
    rw [toMatrix_prod_reindex_sumSumSumComm_eq_J] <;>
      rw [toMatrix_basisFun, toMatrix'_toBilin']

/-- On the coordinates of the first summand, `toBilin'JProdIsometryEquiv` is the first
component. -/
@[simp]
theorem toBilin'JProdIsometryEquiv_apply_sumMap_inl (x : (l ⊕ l → R) × (m ⊕ m → R)) (i : l ⊕ l) :
    toBilin'JProdIsometryEquiv R l m x (Sum.map Sum.inl Sum.inl i) = x.1 i := by
  cases i <;> simp [toBilin'JProdIsometryEquiv]

/-- On the coordinates of the second summand, `toBilin'JProdIsometryEquiv` is the second
component. -/
@[simp]
theorem toBilin'JProdIsometryEquiv_apply_sumMap_inr (x : (l ⊕ l → R) × (m ⊕ m → R)) (i : m ⊕ m) :
    toBilin'JProdIsometryEquiv R l m x (Sum.map Sum.inr Sum.inr i) = x.2 i := by
  cases i <;> simp [toBilin'JProdIsometryEquiv]

/-- The inverse of `toBilin'JProdIsometryEquiv` restricts a vector to the coordinates of each
summand. -/
@[simp]
theorem toBilin'JProdIsometryEquiv_symm_apply (y : (l ⊕ m) ⊕ (l ⊕ m) → R) :
    (toBilin'JProdIsometryEquiv R l m).symm y =
      (fun i ↦ y (Sum.map Sum.inl Sum.inl i), fun i ↦ y (Sum.map Sum.inr Sum.inr i)) := by
  obtain ⟨x, rfl⟩ := (toBilin'JProdIsometryEquiv R l m).surjective y
  simp

end Standard

end LinearMap.BilinForm
