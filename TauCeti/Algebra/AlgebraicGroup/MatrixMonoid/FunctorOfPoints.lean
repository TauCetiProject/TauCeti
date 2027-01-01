/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.Algebra.AlgebraicGroup.MatrixMonoid.Bialgebra
public import TauCeti.Algebra.MvPolynomial.Lift
public import TauCeti.Data.Matrix.Basic
public import Mathlib.RingTheory.Bialgebra.Convolution

/-!
# The points of the matrix monoid scheme

Let `R` be a commutative ring and `ι` a finite type. The matrix-coordinate bialgebra
`TauCeti.MatrixMonoid.coordinateBialgebra R ι` represents the monoid scheme `Mat_ι` of square
matrices indexed by `ι`: for every commutative `R`-algebra `A`, an algebra morphism from the
coordinate ring `R[Xᵢⱼ]` to `A` is the same as a matrix with entries in `A`, namely the image of
the generic matrix. This file proves that this bijection carries the convolution product of points
to the ordinary product of matrices, in the same order, and the convolution unit to the identity
matrix, so that

```text
(R[Xᵢⱼ] →ₐ[R] A, convolution) ≃* Matrix ι ι A,
```

naturally in `A` (`TauCeti.MatrixMonoid.pointsMulEquiv`). No hypothesis on `R`, `A` or `ι` is
needed beyond finiteness of `ι`; the empty index type gives the one-point monoid.

For a free module `V` with a basis indexed by `ι`, the matrices with entries in `A` are the
`A`-linear endomorphisms of `A ⊗[R] V`, so this is the functor of points of the monoid scheme
`End(V)` read in that basis.

This follows the point dictionary `TauCeti.GeneralLinear.pointsMulEquiv` for `GLₙ`, without the
determinant localization.

## Main declarations

* `TauCeti.MatrixMonoid.genericMatrix`: the generic matrix in the bundled coordinate bialgebra,
  whose comultiplication is `Δ X = (X ⊗ 1)(1 ⊗ X)` and whose counit is the identity matrix.
* `TauCeti.MatrixMonoid.pointToMatrix` and `TauCeti.MatrixMonoid.matrixToPoint`: the two
  directions of the bijection between points and matrices.
* `TauCeti.MatrixMonoid.pointsMulEquiv`: the monoid of points is the monoid of matrices.
* `TauCeti.MatrixMonoid.pointToMatrix_toConv_comp`: the identification is natural in the value
  algebra.
* `TauCeti.MatrixMonoid.algHom_ext_pointToMatrix` and
  `TauCeti.MatrixMonoid.bialgEquiv_ext_genericMatrix`: morphisms out of the coordinate bialgebra
  are determined by the image of the generic matrix.
* `TauCeti.MatrixMonoid.familyPointsEquiv`: the points of the affine space `Mat_ν ^ κ` are the
  families of matrices indexed by `κ`.
* `BialgHom.pointMatrix`: for a representation of an affine monoid scheme on `k ^ ν`, given by a
  homomorphism of bialgebras out of the coordinate bialgebra, the matrix by which a point acts.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§1.c and 3.c, the monoid scheme of matrices.
* J. A. Green, *Polynomial Representations of GLₙ*, §2.
-/

public section

open WithConv

namespace TauCeti

namespace MatrixMonoid

universe u v w

variable (R : Type u) [CommRing R] (ι : Type v) [Fintype ι] [DecidableEq ι]

/-- The generic matrix of the matrix monoid, read in the bundled coordinate bialgebra: its
`(i, j)` entry is the coordinate function `Xᵢⱼ`. -/
noncomputable def genericMatrix : Matrix ι ι (coordinateBialgebra R ι) :=
  (Matrix.mvPolynomialX ι ι R).map (coordinateBialgebraAlgEquiv R ι)

/-- An entry of the bundled generic matrix is the corresponding coordinate function. -/
@[simp]
theorem genericMatrix_apply (i j : ι) :
    genericMatrix R ι i j = coordinateBialgebraAlgEquiv R ι (MvPolynomial.X (i, j)) := by
  rw [genericMatrix, Matrix.map_apply, Matrix.mvPolynomialX_apply]

/-- The comultiplication sends the bundled generic matrix to the product of its two tensor
inclusions: `Δ X = (X ⊗ 1)(1 ⊗ X)`. -/
@[simp]
theorem map_comulAlgHom_genericMatrix :
    (genericMatrix R ι).map (Bialgebra.comulAlgHom R (coordinateBialgebra R ι)) =
      (genericMatrix R ι).map (Algebra.TensorProduct.includeLeft (R := R) (S := R)) *
        (genericMatrix R ι).map (Algebra.TensorProduct.includeRight (R := R)) := by
  ext i j
  simp [Matrix.mul_apply]

/-- The counit sends the bundled generic matrix to the identity matrix. -/
@[simp]
theorem map_counitAlgHom_genericMatrix :
    (genericMatrix R ι).map (Bialgebra.counitAlgHom R (coordinateBialgebra R ι)) = 1 := by
  ext i j
  simp [Matrix.one_apply]

section Points

variable {R ι} {A : Type w} [CommSemiring A] [Algebra R A]

/-- The matrix of a point of the matrix monoid: the image of the generic matrix. -/
noncomputable def pointToMatrix (f : WithConv (coordinateBialgebra R ι →ₐ[R] A)) :
    Matrix ι ι A :=
  (genericMatrix R ι).map f.ofConv

/-- An entry of the matrix of a point is the value of the point at the corresponding
coordinate function. -/
@[simp]
theorem pointToMatrix_apply (f : WithConv (coordinateBialgebra R ι →ₐ[R] A)) (i j : ι) :
    pointToMatrix f i j = f.ofConv (coordinateBialgebraAlgEquiv R ι (MvPolynomial.X (i, j))) := by
  rw [pointToMatrix, Matrix.map_apply, genericMatrix_apply]

/-- The point of the matrix monoid that evaluates the coordinate functions at the entries of a
matrix. -/
noncomputable def matrixToPoint (g : Matrix ι ι A) :
    WithConv (coordinateBialgebra R ι →ₐ[R] A) :=
  toConv ((MvPolynomial.aeval fun ij : ι × ι ↦ g ij.1 ij.2).comp
    (coordinateBialgebraAlgEquiv R ι).symm.toAlgHom)

/-- The point attached to a matrix evaluates a coordinate polynomial at the entries of the
matrix. -/
@[simp]
theorem matrixToPoint_apply (g : Matrix ι ι A) (p : CoordinateRing R ι) :
    (matrixToPoint (R := R) g).ofConv (coordinateBialgebraAlgEquiv R ι p) =
      MvPolynomial.aeval (fun ij : ι × ι ↦ g ij.1 ij.2) p := by
  simp [matrixToPoint]

/-- Reading the matrix of the point attached to a matrix recovers that matrix. -/
@[simp]
theorem pointToMatrix_matrixToPoint (g : Matrix ι ι A) :
    pointToMatrix (matrixToPoint (R := R) g) = g := by
  ext i j
  simp

/-- The point attached to the matrix of a point is that point. -/
@[simp]
theorem matrixToPoint_pointToMatrix (f : WithConv (coordinateBialgebra R ι →ₐ[R] A)) :
    matrixToPoint (R := R) (pointToMatrix f) = f := by
  apply WithConv.ext
  apply coordinateBialgebra_algHom_ext
  intro i j
  simp

/-- Reading points as matrices carries convolution to matrix multiplication, with the order of
the factors unchanged. -/
@[simp]
theorem pointToMatrix_mul (f g : WithConv (coordinateBialgebra R ι →ₐ[R] A)) :
    pointToMatrix (f * g) = pointToMatrix f * pointToMatrix g := by
  ext i j
  simp [AlgHom.convMul_apply, Matrix.mul_apply]

/-- The convolution unit is the identity matrix. -/
@[simp]
theorem pointToMatrix_one :
    pointToMatrix (1 : WithConv (coordinateBialgebra R ι →ₐ[R] A)) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

variable (R ι A) in
/-- **The monoid of points of the matrix monoid scheme is the monoid of matrices.** A point
`f : R[Xᵢⱼ] →ₐ[R] A` corresponds to the matrix `(f Xᵢⱼ)ᵢⱼ`, and convolution of points is matrix
multiplication in the same order. -/
noncomputable def pointsMulEquiv :
    WithConv (coordinateBialgebra R ι →ₐ[R] A) ≃* Matrix ι ι A where
  toFun := pointToMatrix
  invFun := matrixToPoint
  left_inv := matrixToPoint_pointToMatrix
  right_inv := pointToMatrix_matrixToPoint
  map_mul' := pointToMatrix_mul

/-- The forward map of `pointsMulEquiv` reads the matrix of a point. -/
@[simp]
theorem pointsMulEquiv_apply (f : WithConv (coordinateBialgebra R ι →ₐ[R] A)) :
    pointsMulEquiv R ι A f = pointToMatrix f :=
  (rfl)

/-- The inverse map of `pointsMulEquiv` evaluates the coordinates at the entries of a matrix. -/
@[simp]
theorem pointsMulEquiv_symm_apply (g : Matrix ι ι A) :
    (pointsMulEquiv R ι A).symm g = matrixToPoint g :=
  (rfl)

/-- The point attached to the identity matrix is the convolution unit. -/
@[simp]
theorem matrixToPoint_one : matrixToPoint (R := R) (ι := ι) (1 : Matrix ι ι A) = 1 :=
  (pointsMulEquiv R ι A).symm.map_one

/-- The point attached to a product of matrices is the convolution product of their points. -/
@[simp]
theorem matrixToPoint_mul (g h : Matrix ι ι A) :
    matrixToPoint (R := R) (g * h) = matrixToPoint g * matrixToPoint h :=
  (pointsMulEquiv R ι A).symm.map_mul g h

/-- The universal point, the identity of the coordinate bialgebra, has the generic matrix as its
matrix. -/
@[simp]
theorem pointToMatrix_toConv_id :
    pointToMatrix (toConv (AlgHom.id R (coordinateBialgebra R ι))) = genericMatrix R ι := by
  ext i j
  simp

/-- The matrix of a point composed with an algebra morphism of value algebras is the image of
the matrix of the point. This is the naturality of `pointsMulEquiv` in the value algebra. -/
@[simp]
theorem pointToMatrix_toConv_comp {B : Type*} [CommSemiring B] [Algebra R B] (φ : A →ₐ[R] B)
    (f : WithConv (coordinateBialgebra R ι →ₐ[R] A)) :
    pointToMatrix (toConv (φ.comp f.ofConv)) = (pointToMatrix f).map φ := by
  ext i j
  simp

/-- The point attached to the image of a matrix under an algebra morphism of value algebras is
the composite of that morphism with the point attached to the matrix. -/
theorem matrixToPoint_map {B : Type*} [CommSemiring B] [Algebra R B] (φ : A →ₐ[R] B)
    (g : Matrix ι ι A) :
    matrixToPoint (R := R) (g.map φ) = toConv (φ.comp (matrixToPoint (R := R) g).ofConv) :=
  (pointsMulEquiv R ι B).injective (by simp)

/-- The generic matrix transported along a point is the matrix of that point. -/
theorem map_genericMatrix_eq_pointToMatrix (f : coordinateBialgebra R ι →ₐ[R] A) :
    (genericMatrix R ι).map f = pointToMatrix (toConv f) :=
  (rfl)

/-- Two algebra morphisms out of the matrix-coordinate bialgebra are equal once their matrices
are. -/
theorem algHom_ext_pointToMatrix {f g : coordinateBialgebra R ι →ₐ[R] A}
    (h : pointToMatrix (toConv f) = pointToMatrix (toConv g)) : f = g :=
  coordinateBialgebra_algHom_ext R ι fun i j ↦ by
    simpa using congr($h i j)

/-- Two bialgebra isomorphisms out of the matrix-coordinate bialgebra are equal once they agree
on the generic matrix. -/
theorem bialgEquiv_ext_genericMatrix {B : Type*} [CommSemiring B] [Bialgebra R B]
    {e e' : coordinateBialgebra R ι ≃ₐc[R] B}
    (h : (genericMatrix R ι).map e = (genericMatrix R ι).map e') : e = e' := by
  have h' : (e : coordinateBialgebra R ι →ₐ[R] B) = e' :=
    algHom_ext_pointToMatrix <| by
      rw [← map_genericMatrix_eq_pointToMatrix, ← map_genericMatrix_eq_pointToMatrix]
      exact h
  exact BialgEquiv.ext fun x ↦ congr($h' x)

end Points

section FamilyPoints

variable (k κ ν R : Type*) [CommSemiring k] [CommSemiring R] [Algebra k R]

/-- The points of the affine space `Mat_ν ^ κ` with values in `R` are the families of matrices with
entries in `R`, indexed by `κ`. -/
noncomputable def familyPointsEquiv : (MvPolynomial (κ × ν × ν) k →ₐ[k] R) ≃ (κ → Matrix ν ν R) :=
  ((matrixTupleCoords κ ν ν R).trans (MvPolynomial.aevalEquiv (κ × ν × ν) k R)).symm

variable {k κ ν R}

/-- The matrices of a point have the values of the point at the coordinate functions as entries. -/
@[simp]
theorem familyPointsEquiv_apply_apply (p : MvPolynomial (κ × ν × ν) k →ₐ[k] R) (c : κ) (i j : ν) :
    familyPointsEquiv k κ ν R p c i j = p (.X (c, i, j)) := by
  rw [familyPointsEquiv, Equiv.symm_trans_apply, matrixTupleCoords_symm_apply,
    MvPolynomial.aevalEquiv_symm_apply]

/-- The point of a family of matrices evaluates the coordinate functions at the entries. -/
@[simp]
theorem familyPointsEquiv_symm_apply_X (X : κ → Matrix ν ν R) (c : κ) (i j : ν) :
    (familyPointsEquiv k κ ν R).symm X (.X (c, i, j)) = X c i j := by
  rw [← familyPointsEquiv_apply_apply, Equiv.apply_symm_apply]

/-- The identification of points with families of matrices is natural in the algebra of values. -/
theorem familyPointsEquiv_comp {R' : Type*} [CommSemiring R'] [Algebra k R'] (f : R →ₐ[k] R')
    (p : MvPolynomial (κ × ν × ν) k →ₐ[k] R) (c : κ) :
    familyPointsEquiv k κ ν R' (f.comp p) c = (familyPointsEquiv k κ ν R p c).map f :=
  Matrix.ext fun i j ↦ by simp

end FamilyPoints

end MatrixMonoid

end TauCeti

namespace BialgHom

open TauCeti.MatrixMonoid

variable {k ν : Type*} [CommRing k] [Fintype ν] [DecidableEq ν]
  {A R R' : Type*} [Semiring A] [Bialgebra k A] [CommSemiring R] [Algebra k R]
  [CommSemiring R'] [Algebra k R'] (ψ : coordinateBialgebra k ν →ₐc[k] A)

/-- For a representation `ψ` of `G = Spec A` on `k ^ ν`, the matrix by which a point of `G` with
values in `R` acts on `R ^ ν`. -/
noncomputable def pointMatrix : WithConv (A →ₐ[k] R) →* Matrix ν ν R :=
  (pointsMulEquiv k ν R).toMonoidHom.comp (mapDomain ψ)

/-- The matrix of a point has the values of the matrix coefficients at the point as entries. -/
@[simp]
theorem pointMatrix_apply (g : WithConv (A →ₐ[k] R)) (i j : ν) :
    ψ.pointMatrix g i j = g.ofConv (ψ (coordinateBialgebraAlgEquiv k ν (.X (i, j)))) := by
  simp [pointMatrix]

/-- The matrix of a point is natural in the algebra of values. -/
theorem pointMatrix_mapValue (f : R →ₐ[k] R') (g : WithConv (A →ₐ[k] R)) :
    ψ.pointMatrix (AlgHom.mapValue f g) = (ψ.pointMatrix g).map f :=
  Matrix.ext fun i j ↦ by simp

end BialgHom
