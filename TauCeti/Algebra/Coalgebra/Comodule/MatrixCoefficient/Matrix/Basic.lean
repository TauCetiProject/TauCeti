/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.RingTheory.Coalgebra.CoassocSimps
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Adjoin
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Comul
import TauCeti.LinearAlgebra.Basis.Basic

/-!
# The coefficient matrix of a comodule with a finite basis

For a right comodule `M` over `C` with a finite basis `(eⱼ)` and coordinate functionals `(eⁱ)`,
the matrix coefficients `c(eⁱ, eⱼ)` assemble into a square matrix over `C`. The comodule laws say
that this matrix is multiplicative under comultiplication and specializes to the identity matrix
under the counit.

When `C` is a Hopf algebra, the antipode identities say that the entrywise antipode transform is a
two-sided inverse of the coefficient matrix; over a commutative Hopf algebra its determinant is
therefore a unit. Over a commutative bialgebra the determinant is group-like, so it is a
character of the represented group: the determinant character of the comodule.

## Main declarations

* `TauCeti.Comodule.coefficientMatrix`: the matrix of basis matrix coefficients.
* `TauCeti.Comodule.coefficientMatrix_corestrict`: corestriction maps every coefficient entry
  along the coalgebra morphism.
* `Module.Basis.coefficientMatrix_reindex`: reindexing the basis reindexes rows and columns.
* `Module.Basis.coefficientMatrix_trivial`: the coefficient matrix of a trivial comodule is the
  identity.
* `TauCeti.Comodule.coact_basis_eq_sum_coefficientMatrix`: the coaction of a basis vector is the
  corresponding column of the coefficient matrix.
* `Module.Basis.equivFinsuppOfBasisLeft_coact`: the coordinates of the coaction of a vector are the
  product of the coefficient matrix with the coordinates of the vector.
* `Module.Basis.matrixCoefficientSubmodule_le_of_coefficientMatrix_mem` and
  `Module.Basis.mem_matrixCoefficientSubmodule_iff_exists_matrix`: span and linear-combination
  characterizations of the matrix-coefficient submodule via entries of `coefficientMatrix`.
* `TauCeti.Comodule.comul_coefficientMatrix_eq_sum`, `Module.Basis.coefficientMatrixRepr`, and
  `TauCeti.Comodule.counit_coefficientMatrix`: the coalgebra identities and `Coalgebra.Repr`
  packaging; `TauCeti.Comodule.comul_map_coefficientMatrix` is the first one after a coalgebra
  morphism.
* `TauCeti.Comodule.coefficientMatrix_mul_map_antipode` and
  `TauCeti.Comodule.map_antipode_mul_coefficientMatrix`: the two inverse-matrix identities.
* `TauCeti.Comodule.isUnit_det_coefficientMatrix`: the determinant is a unit.
* `TauCeti.Comodule.isGroupLikeElem_det_coefficientMatrix`: over a commutative bialgebra, the
  determinant is group-like, the determinant character of the comodule.

## References

This is the standard coefficient matrix of a finite free corepresentation; see Sweedler, *Hopf
Algebras*, Chapter 2, and Milne, *Algebraic Groups* (2017), Chapter 4, Remark 4.1.
-/

public section

open scoped TensorProduct
open Module

namespace TauCeti.Comodule

universe u v w x

noncomputable section

variable {R : Type u} {C : Type v} {M : Type w} {ι : Type x}
variable [CommSemiring R] [AddCommMonoid M] [Module R M]

section Coalgebra

variable [AddCommMonoid C] [Module R C] [Coalgebra R C] [Comodule R C M]

/-- The matrix of basis matrix coefficients of a comodule.

If `eⱼ` is a basis and `eⁱ` its coordinate functionals, the `(i, j)` entry is `c(eⁱ, eⱼ)`. -/
def coefficientMatrix (b : Basis ι R M) : Matrix ι ι C :=
  fun i j ↦ matrixCoefficient (R := R) (C := C) (b.coord i) (b j)

/-- An entry of the coefficient matrix is the corresponding basis matrix coefficient.

This is not a `simp` lemma: the coefficient matrix is the normal form, and the coalgebra
identities below are stated for its entries. -/
theorem coefficientMatrix_apply (b : Basis ι R M) (i j : ι) :
    coefficientMatrix (C := C) b i j =
      matrixCoefficient (R := R) (C := C) (b.coord i) (b j) := by
  rw [coefficientMatrix]

variable {D : Type*} [AddCommMonoid D] [Module R D] [Coalgebra R D]

/-- Corestricting a comodule along a coalgebra morphism maps that morphism over every entry of
the coefficient matrix. -/
@[simp]
theorem coefficientMatrix_corestrict (b : Basis ι R M) (f : C →ₗc[R] D) :
    letI : Comodule R D M := Corestrict f
    coefficientMatrix (C := D) b = (coefficientMatrix (C := C) b).map f := by
  let _ : Comodule R D M := Corestrict f
  ext i j
  rw [coefficientMatrix_apply, Matrix.map_apply, coefficientMatrix_apply,
    matrixCoefficient_def, matrixCoefficient_def, corestrict_coact_apply]
  have h := LinearMap.congr_fun
    (CoassocSimps.lid_comp_map (b.coord i) f.toLinearMap)
    (coact (R := R) (C := C) (M := M) (b j))
  rw [TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id]
  exact h

/-- Reindexing a basis reindexes the rows and columns of its coefficient matrix. -/
@[simp]
theorem _root_.Module.Basis.coefficientMatrix_reindex {κ : Type*} (b : Basis ι R M) (e : ι ≃ κ) :
    coefficientMatrix (C := C) (b.reindex e) =
      (coefficientMatrix (C := C) b).submatrix e.symm e.symm := by
  ext i j
  rw [Matrix.submatrix_apply, coefficientMatrix_apply, coefficientMatrix_apply,
    Basis.coord_reindex, Basis.reindex_apply]

/-- The counit of a coefficient entry is the corresponding identity-matrix entry. -/
@[simp]
theorem counit_coefficientMatrix [DecidableEq ι] (b : Basis ι R M) (i j : ι) :
    Coalgebra.counit (R := R) (A := C) (coefficientMatrix (C := C) b i j) =
      if i = j then 1 else 0 := by
  rw [coefficientMatrix_apply, counit_matrixCoefficient]
  simpa only [Basis.coord_apply, eq_comm] using b.repr_self_apply j i

/-- A submodule containing every entry of `coefficientMatrix b` contains the entire
matrix-coefficient submodule. -/
theorem _root_.Module.Basis.matrixCoefficientSubmodule_le_of_coefficientMatrix_mem [Finite ι]
    (b : Basis ι R M) {P : Submodule R C} (h : ∀ i j, coefficientMatrix (C := C) b i j ∈ P) :
    matrixCoefficientSubmodule (R := R) (C := C) (M := M) ≤ P := by
  cases nonempty_fintype ι
  refine matrixCoefficientSubmodule_le fun φ m ↦ ?_
  have hexp : matrixCoefficient (R := R) (C := C) φ m =
      ∑ j, ∑ i, (φ (b i) * b.repr m j) • coefficientMatrix (C := C) b i j := by
    conv_lhs => rw [← b.sum_repr m, ← matrixCoefficientLinear_apply]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.map_smul, matrixCoefficientLinear_apply, matrixCoefficient_def,
      coact_eq_sum_basis_matrixCoefficient (C := C) b (b j), map_sum, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [coefficientMatrix_apply, mul_comm (φ (b i)), mul_smul]
  rw [hexp]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (h i j)

variable [Fintype ι]

/-- The coaction of a basis vector is its column in the coefficient matrix. -/
theorem coact_basis_eq_sum_coefficientMatrix (b : Basis ι R M) (j : ι) :
    coact (R := R) (C := C) (M := M) (b j) =
      ∑ i, b i ⊗ₜ[R] coefficientMatrix (C := C) b i j :=
  coact_eq_sum_basis_matrixCoefficient (C := C) b (b j)

/-- The coordinates of the coaction of a vector `m`, in a basis of the comodule, are the product of
the coefficient matrix with the coordinates of `m`. -/
theorem _root_.Module.Basis.equivFinsuppOfBasisLeft_coact [DecidableEq ι] (b : Basis ι R M) (m : M)
    (i : ι) :
    TensorProduct.equivFinsuppOfBasisLeft b (coact (R := R) (C := C) m) i =
      ∑ j, b.repr m j • coefficientMatrix (C := C) b i j := by
  conv_lhs => rw [← b.sum_repr m]
  simp only [map_sum, map_smul, coact_basis_eq_sum_coefficientMatrix]
  simp [Finsupp.single_apply]

/-- An element of `C` belongs to the matrix-coefficient submodule of a comodule with finite basis
`b` precisely when it is an `R`-linear combination of entries of `coefficientMatrix b`. -/
theorem _root_.Module.Basis.mem_matrixCoefficientSubmodule_iff_exists_matrix (b : Basis ι R M)
    {x : C} : x ∈ matrixCoefficientSubmodule (R := R) (C := C) (M := M) ↔
      ∃ X : Matrix ι ι R, x = ∑ i, ∑ j, X i j • coefficientMatrix (C := C) b i j := by
  classical
  let L : Matrix ι ι R →ₗ[R] C :=
    Matrix.liftLinear R fun i j ↦ LinearMap.toSpanSingleton R C (coefficientMatrix (C := C) b i j)
  constructor
  · intro hx
    obtain ⟨X, rfl⟩ := b.matrixCoefficientSubmodule_le_of_coefficientMatrix_mem
      (P := LinearMap.range L) (fun i j ↦ ⟨Matrix.single i j 1, by simp [L]⟩) hx
    exact ⟨X, by simp [L, Matrix.liftLinear_apply]⟩
  · rintro ⟨X, rfl⟩
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
    rw [coefficientMatrix_apply]
    exact Submodule.smul_mem _ _ (matrixCoefficient_mem_submodule (b.coord i) (b j))

/-- Comultiplication of a coefficient entry is matrix multiplication across the two tensor
factors. -/
@[simp]
theorem comul_coefficientMatrix_eq_sum (b : Basis ι R M) (i j : ι) :
    Coalgebra.comul (R := R) (A := C) (coefficientMatrix (C := C) b i j) =
      ∑ k, coefficientMatrix (C := C) b i k ⊗ₜ[R] coefficientMatrix (C := C) b k j :=
  comul_matrixCoefficient_eq_sum (C := C) b (b.coord i) (b j)

/-- Comultiplication of the image of a coefficient entry under a coalgebra morphism is matrix
multiplication across the two tensor factors. -/
@[simp]
theorem comul_map_coefficientMatrix {F : Type*} [FunLike F C D] [CoalgHomClass F R C D] (f : F)
    (b : Basis ι R M) (i j : ι) :
    Coalgebra.comul (R := R) (f (coefficientMatrix (C := C) b i j)) =
      ∑ k, f (coefficientMatrix (C := C) b i k) ⊗ₜ[R] f (coefficientMatrix (C := C) b k j) := by
  simp only [← CoalgHomClass.map_comp_comul_apply, comul_coefficientMatrix_eq_sum, map_sum,
    TensorProduct.map_tmul, LinearMap.coe_ofClass]

/-- The finite-basis comultiplication expansion of `coefficientMatrix b i j`, packaged as a
`Coalgebra.Repr`. -/
def _root_.Module.Basis.coefficientMatrixRepr (b : Basis ι R M) (i j : ι) :
    Coalgebra.Repr R (coefficientMatrix (C := C) b i j) ι where
  index := Finset.univ
  left k := coefficientMatrix (C := C) b i k
  right k := coefficientMatrix (C := C) b k j
  eq := (comul_coefficientMatrix_eq_sum (C := C) b i j).symm

/-- The index finset of `b.coefficientMatrixRepr i j` is `Finset.univ`. -/
@[simp]
theorem _root_.Module.Basis.coefficientMatrixRepr_index (b : Basis ι R M) (i j : ι) :
    (b.coefficientMatrixRepr (C := C) i j).index = Finset.univ := (rfl)

/-- The `k`-th left leg of `b.coefficientMatrixRepr i j` is `coefficientMatrix b i k`. -/
@[simp]
theorem _root_.Module.Basis.coefficientMatrixRepr_left (b : Basis ι R M) (i j k : ι) :
    (b.coefficientMatrixRepr (C := C) i j).left k = coefficientMatrix (C := C) b i k := (rfl)

/-- The `k`-th right leg of `b.coefficientMatrixRepr i j` is `coefficientMatrix b k j`. -/
@[simp]
theorem _root_.Module.Basis.coefficientMatrixRepr_right (b : Basis ι R M) (i j k : ι) :
    (b.coefficientMatrixRepr (C := C) i j).right k = coefficientMatrix (C := C) b k j := (rfl)

end Coalgebra

section Bialgebra

variable [Semiring C] [Bialgebra R C]

/-- The coefficient matrix of a trivial comodule in any basis is the identity matrix. -/
@[simp]
theorem _root_.Module.Basis.coefficientMatrix_trivial [DecidableEq ι] (b : Basis ι R M) :
    letI := Comodule.trivial (R := R) (C := C) (M := M)
    coefficientMatrix (C := C) b = 1 := by
  let _ := Comodule.trivial (R := R) (C := C) (M := M)
  ext i j
  rw [coefficientMatrix_apply, matrixCoefficient_trivial, Basis.coord_apply, Basis.repr_self,
    Finsupp.single_apply, Matrix.one_apply, ite_smul, one_smul, zero_smul]

end Bialgebra

section HopfAlgebra

variable [Semiring C] [HopfAlgebra R C] [Comodule R C M] [Fintype ι]

/-- Multiplying the matrix of basis coefficients by its entrywise antipode transform gives the
image under `algebraMap` of a single basis coordinate: taking `p` and `q` basis indices, the
right-hand side is `1` when they agree and `0` otherwise. -/
theorem sum_matrixCoefficient_mul_antipode_eq_algebraMap (b : Basis ι R M) (p q : ι) :
    (∑ x : ι, matrixCoefficient (R := R) (C := C) (b.coord p) (b x) *
        HopfAlgebra.antipode R
          (matrixCoefficient (R := R) (C := C) (b.coord x) (b q))) =
      algebraMap R C (b.coord p (b q)) := by
  simpa only [coefficientMatrix_apply, b.coefficientMatrixRepr_index, b.coefficientMatrixRepr_left,
    b.coefficientMatrixRepr_right, counit_matrixCoefficient] using
    HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit (b.coefficientMatrixRepr (C := C) p q)

/-- The opposite multiplication order of `sum_matrixCoefficient_mul_antipode_eq_algebraMap`: the
entrywise antipode transform is also a left inverse of the matrix of basis coefficients. -/
theorem sum_antipode_mul_matrixCoefficient_eq_algebraMap (b : Basis ι R M) (p q : ι) :
    (∑ x : ι, HopfAlgebra.antipode R
          (matrixCoefficient (R := R) (C := C) (b.coord p) (b x)) *
        matrixCoefficient (R := R) (C := C) (b.coord x) (b q)) =
      algebraMap R C (b.coord p (b q)) := by
  simpa only [coefficientMatrix_apply, b.coefficientMatrixRepr_index, b.coefficientMatrixRepr_left,
    b.coefficientMatrixRepr_right, counit_matrixCoefficient] using
    HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit (b.coefficientMatrixRepr (C := C) p q)

variable [DecidableEq ι]

/-- The entrywise antipode of the coefficient matrix is a right inverse. -/
@[simp]
theorem coefficientMatrix_mul_map_antipode (b : Basis ι R M) :
    coefficientMatrix (C := C) b *
        (coefficientMatrix (C := C) b).map (HopfAlgebra.antipode R) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.map_apply, coefficientMatrix_apply, Matrix.one_apply]
  rw [sum_matrixCoefficient_mul_antipode_eq_algebraMap (C := C) b i j]
  simp only [Basis.coord_apply, Basis.repr_self_apply, apply_ite (algebraMap R C), map_one,
    map_zero, eq_comm]

/-- The entrywise antipode of the coefficient matrix is a left inverse. -/
@[simp]
theorem map_antipode_mul_coefficientMatrix (b : Basis ι R M) :
    (coefficientMatrix (C := C) b).map (HopfAlgebra.antipode R) *
        coefficientMatrix (C := C) b = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.map_apply, coefficientMatrix_apply, Matrix.one_apply]
  rw [sum_antipode_mul_matrixCoefficient_eq_algebraMap (C := C) b i j]
  simp only [Basis.coord_apply, Basis.repr_self_apply, apply_ite (algebraMap R C), map_one,
    map_zero, eq_comm]

end HopfAlgebra

section CommRing

variable [CommRing C] [HopfAlgebra R C] [Comodule R C M]
variable [Fintype ι] [DecidableEq ι]

/-- The determinant of the coefficient matrix is a unit. -/
theorem isUnit_det_coefficientMatrix (b : Basis ι R M) :
    IsUnit (Matrix.det (coefficientMatrix (C := C) b)) :=
  Matrix.isUnit_det_of_right_inverse (coefficientMatrix_mul_map_antipode (C := C) b)

end CommRing

end

section CommBialgebra

variable {R : Type u} {C : Type v} {M : Type w} {ι : Type x}
variable [CommRing R] [CommRing C] [Bialgebra R C]
variable [AddCommMonoid M] [Module R M] [Comodule R C M] [Fintype ι] [DecidableEq ι]

/-- **The determinant of a finite free comodule is a character.** The determinant of its
coefficient matrix is group-like. -/
theorem isGroupLikeElem_det_coefficientMatrix (b : Basis ι R M) :
    IsGroupLikeElem R (Matrix.det (coefficientMatrix (C := C) b)) := by
  constructor
  · have hmap : (coefficientMatrix (C := C) b).map (Bialgebra.counitAlgHom R C) = 1 := by
      ext i j
      simp [Matrix.one_apply]
    rw [← Bialgebra.counitAlgHom_apply, AlgHom.map_det, AlgHom.mapMatrix_apply, hmap,
      Matrix.det_one]
  · have hmap : (coefficientMatrix (C := C) b).map (Bialgebra.comulAlgHom R C) =
        (coefficientMatrix (C := C) b).map
            (Algebra.TensorProduct.includeLeft : C →ₐ[R] C ⊗[R] C) *
          (coefficientMatrix (C := C) b).map
            (Algebra.TensorProduct.includeRight : C →ₐ[R] C ⊗[R] C) := by
      ext i j
      simp [Matrix.mul_apply, Algebra.TensorProduct.tmul_mul_tmul]
    have hdet (f : C →ₐ[R] C ⊗[R] C) :
        ((coefficientMatrix (C := C) b).map f).det = f (coefficientMatrix (C := C) b).det :=
      (f.map_det _).symm
    simpa [hdet, Matrix.det_mul, Algebra.TensorProduct.tmul_mul_tmul] using
      congrArg Matrix.det hmap

end CommBialgebra

end TauCeti.Comodule
