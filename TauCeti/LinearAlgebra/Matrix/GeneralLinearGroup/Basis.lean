/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.LinearEquiv.Basic

/-!
# Invertible matrices of linear automorphisms in a basis

Mathlib identifies `GL ι k` with the general linear group `LinearMap.GeneralLinearGroup k V` of a
module with a finite basis (`Matrix.GeneralLinearGroup.toLin'`), and that group with the linear
automorphisms `V ≃ₗ[k] V` (`LinearMap.GeneralLinearGroup.generalLinearEquiv`).  This file records
the composite, which sends a linear automorphism to its invertible matrix in the chosen basis.

## Main definitions

* `Module.Basis.toGL`: the group isomorphism `(V ≃ₗ[k] V) ≃* GL ι k` given by a basis.
* `Matrix.GeneralLinearGroup.columnBasis`: the basis of `ι → k` given by the columns of an
  invertible matrix. Each basis has this form (`Matrix.GeneralLinearGroup.columnBasis_surjective`).

## Main statements

* `Module.Basis.toLin'_toGL`: reading the matrix back through `toLin'` recovers the automorphism.
* `Module.Basis.coe_toGL`: the matrix of `f` is `LinearMap.toMatrix b b f`, so its `(i, j)` entry
  is the `i`-th coordinate of `f (b j)`.
* `Module.Basis.det_toGL` and `Module.Basis.toGL_smul_repr`: the matrix preserves the
  determinant and acts in basis coordinates, using `LinearMap.det_toMatrix` and
  `LinearMap.toMatrix_mulVec_repr`.
* `Module.Basis.val_toGL_basisFun_mulVec`: in the standard basis of `ι → k`, the matrix of `e`
  sends the column vector `x` to `e x`.
* `Module.Basis.toGL_map`: mapping the basis by a linear automorphism conjugates the matrix,
  using `LinearMap.toMatrix_map_left` and `LinearMap.toMatrix_map_right`.
* `Module.Basis.toGL_smulOfUnit`: multiplication by a unit has the scalar matrix of that unit.
* `Module.Basis.finTwoProd_toGL_symm_apply`: in the standard basis of `R × R`, an invertible
  `2 × 2` matrix acts by multiplication of column vectors.
* `Module.Basis.fin_two_basis_generators`: an invertible two-by-two change of basis has
  nonzero first generator and generates the whole module.
-/

public section

open scoped MatrixGroups

namespace Matrix

/-- An invertible matrix acts on coordinate vectors as the identity exactly when it is `1`. -/
theorem toLin'_coe_eq_one_iff {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    {g : GL n R} : toLin' (g : Matrix n n R) = 1 ↔ g = 1 :=
  ⟨fun h ↦ Units.ext (toLin'.injective (h.trans mulVecLin_one.symm)),
    fun h ↦ by subst h; simp; rfl⟩

end Matrix

namespace Module.Basis

variable {k V ι : Type*} [CommRing k] [AddCommGroup V] [Module k V] [Fintype ι] [DecidableEq ι]

/-- The invertible matrix of a linear automorphism in the basis `b`, as a group isomorphism
between the linear automorphisms of `V` and `GL ι k`. -/
noncomputable def toGL (b : Module.Basis ι k V) : (V ≃ₗ[k] V) ≃* GL ι k :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv k V).symm.trans
    (Matrix.GeneralLinearGroup.toLin' b).symm

/-- The matrix of `f` in the basis `b` acts through `Matrix.GeneralLinearGroup.toLin' b` as `f`
itself. -/
@[simp]
theorem toLin'_toGL (b : Module.Basis ι k V) (f : V ≃ₗ[k] V) :
    Matrix.GeneralLinearGroup.toLin' b (b.toGL f) =
      (LinearMap.GeneralLinearGroup.generalLinearEquiv k V).symm f := by
  simp [toGL]

/-- The invertible matrix of `f` in the basis `b` is its matrix `LinearMap.toMatrix b b f`: the
`(i, j)` entry is the `i`-th coordinate of `f (b j)`. -/
@[simp]
theorem coe_toGL (b : Module.Basis ι k V) (f : V ≃ₗ[k] V) :
    (b.toGL f : Matrix ι ι k) = LinearMap.toMatrix b b f := by
  -- Both matrices are determined by the linear maps they define in the basis `b`.
  apply (Matrix.toLin b b).injective
  ext v
  have hf : ((LinearMap.GeneralLinearGroup.generalLinearEquiv k V).symm f).toLinearEquiv = f :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv k V).apply_symm_apply f
  have h := Matrix.GeneralLinearGroup.toLin'_apply b (b.toGL f) v
  rw [toLin'_toGL, hf] at h
  simpa [Matrix.toLin_apply, Fintype.linearCombination_apply] using h.symm

/-- The determinant of the invertible matrix of an automorphism in a finite basis is the
determinant of the automorphism. -/
@[simp]
theorem det_toGL (b : Module.Basis ι k V) (f : V ≃ₗ[k] V) : (b.toGL f).det = f.det := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, coe_toGL, LinearMap.det_toMatrix,
    LinearEquiv.coe_det]

/-- The invertible matrix of an automorphism acts on the coordinate vector of `x` by sending it
to the coordinate vector of the image of `x`. -/
@[simp]
theorem toGL_smul_repr (b : Module.Basis ι k V) (f : V ≃ₗ[k] V) (x : V) :
    b.toGL f • (b.repr x : ι → k) = (b.repr (f x) : ι → k) := by
  simpa only [Units.smul_def, Matrix.smul_eq_mulVec, coe_toGL, LinearEquiv.coe_toLinearMap]
    using LinearMap.toMatrix_mulVec_repr b b f.toLinearMap x

open Matrix in
/-- In the standard basis of `ι → k`, the invertible matrix of a linear automorphism `e` acts on
column vectors as `e`: it sends `x` to `e x`. -/
theorem val_toGL_basisFun_mulVec (e : (ι → k) ≃ₗ[k] (ι → k)) (x : ι → k) :
    (((Pi.basisFun k ι).toGL e : GL ι k) : Matrix ι ι k) *ᵥ x = e x := by
  simpa only [← Module.Basis.equivFun_apply, Pi.basisFun_equivFun, LinearEquiv.refl_apply,
    Units.smul_def, Matrix.smul_eq_mulVec] using (Pi.basisFun k ι).toGL_smul_repr e x

/-- In the basis obtained by applying `e` to `b`, the matrix of `f` is conjugated by the inverse
of the matrix of `e` in `b`. -/
theorem toGL_map (b : Module.Basis ι k V) (e f : V ≃ₗ[k] V) :
    (b.map e).toGL f = MulAut.conj (b.toGL e)⁻¹ (b.toGL f) := by
  rw [MulAut.conj_apply, inv_inv, ← map_inv, ← map_mul, ← map_mul]
  apply Units.ext
  simp only [coe_toGL, LinearMap.toMatrix_map_left, LinearMap.toMatrix_map_right,
    LinearEquiv.symm_eq_inv, LinearEquiv.coe_toLinearMap_mul, Module.End.mul_eq_comp]

/-- Multiplication by a unit `a` has matrix the scalar matrix `a` in every basis. -/
@[simp]
theorem toGL_smulOfUnit (b : Module.Basis ι k V) (a : kˣ) :
    b.toGL (LinearEquiv.smulOfUnit a) = Matrix.GeneralLinearGroup.scalar ι a := by
  apply (Matrix.GeneralLinearGroup.toLin' b).injective
  rw [toLin'_toGL]
  ext x
  -- The two general-linear-group wrappers have different coercions, so expose their common
  -- action on `V` before computing the scalar matrix in the basis.
  change LinearEquiv.smulOfUnit a x =
    (Matrix.GeneralLinearGroup.toLin' b (Matrix.GeneralLinearGroup.scalar ι a)).toLinearEquiv x
  rw [Matrix.GeneralLinearGroup.toLin'_apply]
  simp [Fintype.linearCombination_apply, Matrix.scalar, Pi.algebraMap_def,
    LinearEquiv.smulOfUnit_apply]

/-- In the standard basis of `R × R`, the linear automorphism of an invertible matrix `g` is
multiplication of column vectors by `g`: it sends `(x, y)` to `(g₀₀ x + g₀₁ y, g₁₀ x + g₁₁ y)`. -/
@[simp]
theorem finTwoProd_toGL_symm_apply {R : Type*} [CommRing R] (g : GL (Fin 2) R) (x y : R) :
    (Module.Basis.finTwoProd R).toGL.symm g (x, y) =
      (g 0 0 * x + g 0 1 * y, g 1 0 * x + g 1 1 * y) := by
  obtain ⟨f, rfl⟩ := (Module.Basis.finTwoProd R).toGL.surjective g
  have hxy : ((x, y) : R × R) = x • (1, 0) + y • (0, 1) := by simp
  rw [MulEquiv.symm_apply_apply, hxy, map_add, map_smul, map_smul]
  ext <;> simp [LinearMap.toMatrix_apply, mul_comm]


/-- An invertible change of a two-element basis has nonzero first generator and
still generates every element over the coefficient ring. -/
theorem fin_two_basis_generators
    {R M : Type*} [CommRing R] [Nontrivial R] [AddCommGroup M] [Module R M]
    (b : Module.Basis (Fin 2) R M) (γ : Matrix.GeneralLinearGroup (Fin 2) R) :
    (γ 0 0 • b 0 + γ 1 0 • b 1) ≠ 0 ∧
      ∀ z : M, ∃ m n : R,
        m • (γ 0 0 • b 0 + γ 1 0 • b 1) +
          n • (γ 0 1 • b 0 + γ 1 1 • b 1) = z := by
  let e := (Matrix.GeneralLinearGroup.toLin' b γ).toLinearEquiv
  let c := b.map e
  have hc (i : Fin 2) : c i = γ 0 i • b 0 + γ 1 i • b 1 := by
    simp [c, e, Matrix.GeneralLinearGroup.toLin'_apply, Finsupp.coe_single,
      Fintype.linearCombination_apply, Fin.sum_univ_two]
  constructor
  · simpa only [hc] using c.ne_zero 0
  · intro z
    refine ⟨c.repr z 0, c.repr z 1, ?_⟩
    simpa only [Fin.sum_univ_two, hc] using c.sum_repr z


end Module.Basis

namespace Matrix.GeneralLinearGroup

variable {k ι : Type*} [CommRing k] [Fintype ι] [DecidableEq ι]

/-- The columns of an invertible matrix, as a basis of `ι → k`. -/
noncomputable def columnBasis (P : GL ι k) : Module.Basis ι k (ι → k) :=
  (Pi.basisFun k ι).map ((Pi.basisFun k ι).toGL.symm P)

/-- The basis vector with index `j` is the column `j` of the matrix. -/
@[simp]
theorem columnBasis_apply (P : GL ι k) (j : ι) : columnBasis P j = P.val.col j := by
  rw [columnBasis, Module.Basis.map_apply, ← Module.Basis.val_toGL_basisFun_mulVec,
    MulEquiv.apply_symm_apply, Pi.basisFun_apply, Matrix.mulVec_single_one]

/-- The matrix `Q` takes the columns of `P` to the columns of `Q * P`. -/
theorem columnBasis_mul_apply (P Q : GL ι k) (j : ι) :
    columnBasis (Q * P) j = Q.val.mulVec (columnBasis P j) := by
  simp only [columnBasis_apply, ← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, Units.val_mul]

/-- The inverse matrix computes the coordinates in the basis of the columns. -/
@[simp]
theorem columnBasis_repr (P : GL ι k) (v : ι → k) (i : ι) :
    (columnBasis P).repr v i = (P⁻¹).val.mulVec v i := by
  rw [columnBasis, Module.Basis.map_repr, LinearEquiv.trans_apply, Pi.basisFun_repr,
    LinearEquiv.symm_eq_inv, ← map_inv, ← Module.Basis.val_toGL_basisFun_mulVec,
    MulEquiv.apply_symm_apply]

/-- The matrix of `A` from the basis of the columns of `Q` to the basis of the columns of `P` is
`P⁻¹ * A * Q`. -/
theorem columnBasis_repr_mulVec (P Q A : GL ι k) (i j : ι) :
    (columnBasis P).repr (A.val.mulVec (columnBasis Q j)) i = (P⁻¹ * A * Q).val i j := by
  rw [columnBasis_repr, columnBasis_apply, ← Matrix.mulVec_single_one, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, ← Units.val_mul, ← Units.val_mul, Matrix.mulVec_single_one,
    Matrix.col_apply]

/-- The change of basis from the columns of `Q` to the columns of `P` is `P⁻¹ * Q`. -/
theorem columnBasis_repr_columnBasis (P Q : GL ι k) (i j : ι) :
    (columnBasis P).repr (columnBasis Q j) i = (P⁻¹ * Q).val i j := by
  simpa using columnBasis_repr_mulVec P Q 1 i j

/-- Each basis of `ι → k` consists of the columns of an invertible matrix. -/
theorem columnBasis_surjective : Function.Surjective (columnBasis (k := k) (ι := ι)) := fun b ↦
  ⟨(Pi.basisFun k ι).toGL ((Pi.basisFun k ι).equiv b (Equiv.refl ι)), by
    rw [columnBasis, MulEquiv.symm_apply_apply, Module.Basis.map_equiv, Equiv.refl_symm,
      Module.Basis.reindex_refl]⟩

end Matrix.GeneralLinearGroup
