/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Isometry
public import TauCeti.LinearAlgebra.BilinearForm.Isometry.Symplectic.Generation
public import TauCeti.LinearAlgebra.BilinearForm.Prod
public import TauCeti.LinearAlgebra.GeneralLinearGroup.Unipotent
public import TauCeti.LinearAlgebra.SymplecticGroup.Sum
public import Mathlib.LinearAlgebra.FixedSubmodule
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Change of coordinates for symplectic isometries

The symplectic coordinate equivalence identifies the linear action of an
isometry with its conjugate in standard coordinates. In all ranks, this
preserves unipotence and the dimension of the fixed submodule. In a symplectic basis, indexed by
`l ⊕ l`, taking matrices identifies the isometry group with `Matrix.symplecticGroup`.

## Main declarations

* `LinearMap.BilinForm.toLin_isometryGroupEquivGLSymplecticFin`: the coordinate action is conjugate
  to the original action.
* `LinearMap.BilinForm.isUnipotent_isometryGroupEquivGLSymplecticFin_iff`: unipotence is invariant.
* `LinearMap.BilinForm.finrank_fixedSubmodule_isometryGroupEquivGLSymplecticFin`: fixed dimensions
  are invariant.
* `LinearMap.BilinForm.isometryGroupEquivSymplecticGroup`: in a basis in which the form has the
  matrix `Matrix.J`, taking matrices identifies the isometry group with `Matrix.symplecticGroup`.
* `LinearMap.BilinForm.toMatrix_prod_reindex_sumSumSumComm`: in the product of bases indexed by
  `l ⊕ l` and `m ⊕ m`, regrouped to be indexed by `(l ⊕ m) ⊕ (l ⊕ m)`, the matrix of an orthogonal
  sum of forms is the symplectic direct sum of their matrices.
-/

public section

open Function Matrix Module TauCeti

namespace LinearMap.BilinForm

section Coordinates

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {ω : LinearMap.BilinForm R V} {m : ℕ} {e : V ≃ₗ[R] (Fin (m + m) → R)}
  (he : ∀ x y, ω x y = e x ⬝ᵥ (JFin m R *ᵥ e y))

/-- The standard representation in symplectic coordinates is conjugate to the
original action on the underlying module. -/
theorem toLin_isometryGroupEquivGLSymplecticFin (g : ω.isometryGroup) :
    Matrix.GeneralLinearGroup.toLin (isometryGroupEquivGLSymplecticFin he g).val =
      GeneralLinearGroup.congrLinearEquiv e (GeneralLinearGroup.ofLinearEquiv g.val) := by
  apply Units.ext
  apply LinearMap.ext
  intro u
  rw [Matrix.GeneralLinearGroup.coe_toLin, Matrix.mulVecLin_apply,
    GeneralLinearGroup.congrLinearEquiv_apply]
  simp only [GeneralLinearGroup.coe_ofLinearEquiv, LinearEquiv.trans_apply,
    GeneralLinearGroup.coe_toLinearEquiv]
  exact isometryGroupEquivGLSymplecticFin_apply_mulVec he g u

/-- Unipotence of an isometry can be tested in any symplectic coordinates. -/
theorem isUnipotent_isometryGroupEquivGLSymplecticFin_iff (g : ω.isometryGroup) :
    (Matrix.GeneralLinearGroup.toLin (isometryGroupEquivGLSymplecticFin he g).val).IsUnipotent ↔
      (GeneralLinearGroup.ofLinearEquiv g.val).IsUnipotent := by
  rw [toLin_isometryGroupEquivGLSymplecticFin, GeneralLinearGroup.isUnipotent_congrLinearEquiv_iff]

/-- Symplectic coordinates preserve the dimension of the fixed submodule. -/
theorem finrank_fixedSubmodule_isometryGroupEquivGLSymplecticFin (g : ω.isometryGroup) :
    finrank R (Matrix.GeneralLinearGroup.toLin
      (isometryGroupEquivGLSymplecticFin he g).val).toLinearEquiv.toLinearMap.fixedSubmodule =
    finrank R g.val.toLinearMap.fixedSubmodule := by
  have hconj :
      (GeneralLinearGroup.congrLinearEquiv e
        (GeneralLinearGroup.ofLinearEquiv g.val)).toLinearEquiv.toLinearMap =
        e.conj g.val.toLinearMap := by
    apply LinearMap.ext
    intro x
    simp only [GeneralLinearGroup.congrLinearEquiv_apply, LinearEquiv.coe_toLinearMap,
      GeneralLinearGroup.coe_toLinearEquiv, GeneralLinearGroup.coe_ofLinearEquiv,
      LinearEquiv.trans_apply, LinearEquiv.conj_apply_apply]
  rw [toLin_isometryGroupEquivGLSymplecticFin, hconj, LinearMap.fixedSubmodule_eq_ker,
    LinearMap.fixedSubmodule_eq_ker]
  have h := e.finrank_ker_conj (g.val.toLinearMap - LinearMap.id)
  rw [map_sub, LinearEquiv.conj_id] at h
  exact h

end Coordinates

section SymplecticBasis

variable {R M l : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype l] [DecidableEq l]
  {B : LinearMap.BilinForm R M} (b : Basis (l ⊕ l) R M)
  (hb : LinearMap.BilinForm.toMatrix b B = J l R)

/-- **The isometry group in a symplectic basis.** If the matrix of `B` in the basis `b` is the
standard symplectic matrix `Matrix.J`, then taking matrices in `b` identifies the isometry group of
`B` with the symplectic group. -/
noncomputable def isometryGroupEquivSymplecticGroup :
    B.isometryGroup ≃* symplecticGroup l R where
  toFun g := ⟨LinearMap.toMatrix b b (g : M ≃ₗ[R] M).toLinearMap,
    (mem_isometryGroup.1 g.property).toMatrix_mem_symplecticGroup b hb⟩
  invFun A := ⟨Matrix.toLinearEquiv b (A : Matrix (l ⊕ l) (l ⊕ l) R)
    (SymplecticGroup.symplectic_det A.property), mem_isometryGroup.2 <| by
      have h : BilinForm.IsIsometry B (Matrix.toLin b b (A : Matrix (l ⊕ l) (l ⊕ l) R)) := by
        rw [BilinForm.isIsometry_toLin_iff_mem_isometryMatrices, hb, mem_isometryMatrices]
        exact SymplecticGroup.mem_iff'.1 A.property
      exact h⟩
  left_inv g := Subtype.ext <| LinearEquiv.ext fun x ↦ by simp
  right_inv A := Subtype.ext <| by
    exact LinearMap.toMatrix_toLin b b _
  map_mul' g h := Subtype.ext <| LinearMap.toMatrix_mul b _ _

/-- The symplectic matrix of an isometry is its matrix in the symplectic basis. -/
@[simp]
theorem coe_isometryGroupEquivSymplecticGroup (g : B.isometryGroup) :
    (isometryGroupEquivSymplecticGroup b hb g : Matrix (l ⊕ l) (l ⊕ l) R) =
      LinearMap.toMatrix b b (g : M ≃ₗ[R] M).toLinearMap :=
  (rfl)

/-- The isometry of a symplectic matrix `A` is the linear map with matrix `A` in the symplectic
basis. -/
@[simp]
theorem isometryGroupEquivSymplecticGroup_symm_apply (A : symplecticGroup l R) (x : M) :
    ((isometryGroupEquivSymplecticGroup b hb).symm A : M ≃ₗ[R] M) x =
      Matrix.toLin b b (A : Matrix (l ⊕ l) (l ⊕ l) R) x :=
  (rfl)

end SymplecticBasis

/-- **The matrix of an orthogonal sum in regrouped coordinates.** In the product of a basis indexed
by `l ⊕ l` and a basis indexed by `m ⊕ m`, regrouped by `Equiv.sumSumSumComm`, the matrix of the
orthogonal sum of two forms is the symplectic direct sum of their matrices. In particular the
regrouped product of two symplectic bases is a symplectic basis, by `Matrix.symplecticSum_J`. -/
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

end LinearMap.BilinForm
