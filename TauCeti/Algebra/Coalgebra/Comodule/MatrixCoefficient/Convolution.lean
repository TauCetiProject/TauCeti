/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix.Basic
public import TauCeti.LinearAlgebra.Matrix.Triangular
import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# The matrix of the convolution action in a basis

A linear functional `f` on a coalgebra `C` acts on every `C`-comodule `M` by contracting the
coaction, `m ↦ ∑ f(m₍₁₎) m₍₀₎` (`TauCeti.Comodule.convolutionAction`). When `M` has a finite basis
`b`, the matrix of this endomorphism is obtained by applying `f` to every entry of the coefficient
matrix of `b`.

For the coordinate ring of an affine group this covers at once the action of a point (an algebra
homomorphism `f`) and the differentiated action of a tangent vector at the identity (a derivation
`f` at the counit). In particular, if the coefficient matrix is upper unitriangular and `f`
vanishes at `1`, as a tangent vector does, and as the difference of a point and the counit does,
then `f` acts by a strictly upper-triangular matrix, hence nilpotently.

## Main declarations

* `Module.Basis.toMatrix_convolutionAction`: the matrix of the action of a functional is the
  coefficient matrix with the functional applied entrywise.
* `TauCeti.Comodule.map_convMul_coefficientMatrix`: a convolution product of linear maps takes the
  coefficient matrix to the product of the matrices of values.
* `TauCeti.Comodule.convMul_apply_coefficientMatrix`: the entries of the coefficient matrix at a
  convolution product of points.
* `TauCeti.Comodule.map_convMul_id_convMul_coefficientMatrix`: `φ * id * ψ` takes the coefficient
  matrix `u` to `φ (u) * u * ψ (u)`.
* `Module.Basis.isNilpotent_convolutionAction_of_isUpperUnitriangular`: a functional vanishing
  at `1` acts nilpotently on a comodule with an upper-unitriangular coefficient matrix.
-/

public section

open Module

namespace TauCeti.Comodule

universe u v w x

section Matrix

variable {R : Type u} {C : Type v} {M : Type w} {ι : Type x}
variable [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid M] [Module R M] [Comodule R C M]
variable [Fintype ι] [DecidableEq ι]

/-- **The matrix of the convolution action.** In a finite basis `b` of a comodule, the matrix of
the action of a linear functional `f` on the coalgebra is the coefficient matrix of `b` with `f`
applied to every entry. -/
@[simp]
theorem _root_.Module.Basis.toMatrix_convolutionAction (b : Basis ι R M)
    (f : WithConv (C →ₗ[R] R)) :
    LinearMap.toMatrix b b (convolutionAction (R := R) (C := C) (M := M) f) =
      (coefficientMatrix (C := C) b).map f.ofConv := by
  ext i j
  simp [LinearMap.toMatrix_apply, coefficientMatrix_apply, LinearMap.apply_matrixCoefficient,
    coactComponent_apply]

end Matrix

section ConvMul

variable {R : Type u} {C : Type v} {M : Type w} {ι : Type x}
variable [CommSemiring R] [AddCommMonoid M] [Module R M] [Fintype ι]

/-- A convolution product of linear maps takes the coefficient matrix to the product of the two
matrices of values. -/
theorem map_convMul_coefficientMatrix [AddCommMonoid C] [Module R C] [Coalgebra R C]
    [Comodule R C M] {B : Type*} [NonUnitalNonAssocSemiring B] [Module R B]
    [SMulCommClass R B B] [IsScalarTower R B B] (b : Basis ι R M) (f g : WithConv (C →ₗ[R] B)) :
    (coefficientMatrix (C := C) b).map (f * g).ofConv =
      (coefficientMatrix (C := C) b).map f.ofConv *
        (coefficientMatrix (C := C) b).map g.ofConv := by
  ext i j
  simp [Matrix.mul_apply, (b.coefficientMatrixRepr (C := C) i j).convMul_apply f g]

/-- The entries of the coefficient matrix of a representation at a product of points: the
coefficient matrix is multiplicative. -/
theorem convMul_apply_coefficientMatrix [Semiring C] [Bialgebra R C] [Comodule R C M]
    {B : Type*} [CommSemiring B] [Algebra R B] (b : Basis ι R M) (f g : WithConv (C →ₐ[R] B))
    (i j : ι) :
    (f * g).ofConv (coefficientMatrix (C := C) b i j) =
      ∑ l, f.ofConv (coefficientMatrix (C := C) b i l) *
        g.ofConv (coefficientMatrix (C := C) b l j) := by
  rw [AlgHom.convMul_apply, comul_coefficientMatrix_eq_sum]
  simp

/-- The two-sided convolution of the identity of `C` with two functionals `φ` and `ψ` takes the
coefficient matrix `u` to `φ (u) * u * ψ (u)`. -/
theorem map_convMul_id_convMul_coefficientMatrix [Semiring C] [Algebra R C] [Coalgebra R C]
    [Comodule R C M] (b : Basis ι R M) (φ ψ : C →ₗ[R] R) :
    (coefficientMatrix (C := C) b).map (WithConv.toConv (Algebra.linearMap R C ∘ₗ φ) *
        WithConv.toConv LinearMap.id * WithConv.toConv (Algebra.linearMap R C ∘ₗ ψ)).ofConv =
      ((coefficientMatrix (C := C) b).map φ).map (algebraMap R C) * coefficientMatrix (C := C) b *
        ((coefficientMatrix (C := C) b).map ψ).map (algebraMap R C) := by
  rw [map_convMul_coefficientMatrix, map_convMul_coefficientMatrix]
  simp only [LinearMap.coe_comp, Algebra.coe_linearMap, LinearMap.id_coe, Matrix.map_id,
    Matrix.map_map]

end ConvMul

section Unitriangular

variable {R : Type u} {C : Type v} {M : Type w} {ι : Type x}
variable [CommSemiring R] [AddCommMonoid C] [Module R C] [One C] [Coalgebra R C]
variable [AddCommMonoid M] [Module R M] [Comodule R C M]
variable [Finite ι] [LinearOrder ι]

/-- **A functional vanishing at `1` acts nilpotently on a unitriangular comodule.** If the
coefficient matrix of a finite basis of a comodule is upper unitriangular, then every linear
functional `f` on the coalgebra with `f 1 = 0` acts by a strictly upper-triangular matrix in that
basis, so its action is nilpotent. -/
theorem _root_.Module.Basis.isNilpotent_convolutionAction_of_isUpperUnitriangular
    (b : Basis ι R M) (hb : (coefficientMatrix (C := C) b).IsUpperUnitriangular)
    {f : WithConv (C →ₗ[R] R)} (hf : f.ofConv 1 = 0) :
    IsNilpotent (convolutionAction (R := R) (C := C) (M := M) f) := by
  classical
  have := Fintype.ofFinite ι
  rw [← LinearMap.isNilpotent_toMatrix_iff b, b.toMatrix_convolutionAction]
  refine Matrix.isNilpotent_of_isUpperTriangular_of_diag_eq_zero
    (hb.isUpperTriangular.map f.ofConv) fun i ↦ ?_
  rw [Matrix.map_apply, hb.apply_diag, hf]

end Unitriangular

end TauCeti.Comodule
