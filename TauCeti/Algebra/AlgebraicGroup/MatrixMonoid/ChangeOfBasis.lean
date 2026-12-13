/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MatrixMonoid.Representation
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.RingTheory.TensorProduct.Free
import TauCeti.Data.Matrix.Mul
import TauCeti.RingTheory.TensorProduct.Free

/-!
# The monoid scheme `End(V)` of a free module, read in a basis

Let `V` be a free module of finite rank over a commutative ring `R`. The endomorphisms of `V`
form a monoid scheme `End(V)`, whose points with values in a commutative `R`-algebra `A` are the
`A`-linear endomorphisms of `A ⊗[R] V`. A basis `b` of `V` indexed by `ι` identifies `End(V)`
with the matrix monoid scheme `Mat_ι`, so its coordinate bialgebra is the matrix-coordinate
bialgebra `R[Xᵢⱼ]` and the point `f` corresponds to the endomorphism with matrix `(f Xᵢⱼ)` in the
base-changed basis (`TauCeti.MatrixMonoid.pointsEndMulEquiv`).

This file proves that this description does not depend on the basis. For a second basis `b'`
indexed by `κ`, with change-of-basis matrices `P = b'.toMatrix b` and `Q = b.toMatrix b'`, the
substitution `X' ↦ P X Q` of the generic matrix is an isomorphism of bialgebras
`R[X'ₐₑ] ≃ R[Xᵢⱼ]` (`TauCeti.MatrixMonoid.changeOfBasis`). It carries the matrix of an
endomorphism in the basis `b` to its matrix in the basis `b'`, so the two identifications of the
points of `End(V)` agree (`TauCeti.MatrixMonoid.pointsEndMulEquiv_changeOfBasis`). The
isomorphisms satisfy the cocycle relations: they are the identity for `b' = b` and compose like
change-of-basis matrices.

Consequently a comodule over the coordinate bialgebra of `End(V)`, a rational representation of
the monoid scheme `End(V)`, is the same in either basis. Every `A`-linear endomorphism of
`A ⊗[R] V` acts on `A ⊗[R] M` (`TauCeti.MatrixMonoid.endRepresentation`), and corestricting the
comodule along the change of basis does not change this action
(`TauCeti.MatrixMonoid.endRepresentation_corestrict_changeOfBasis`).

No hypothesis is placed on `R`, `A` or the comodule; the empty index type, for `V = 0`, is
allowed.

## Main declarations

* `TauCeti.MatrixMonoid.changeOfBasis`: the bialgebra isomorphism between the coordinate
  bialgebras of `End(V)` attached to two bases.
* `TauCeti.MatrixMonoid.pointToMatrix_toConv_comp_changeOfBasis`: on points, it conjugates
  matrices by the change-of-basis matrices.
* `TauCeti.MatrixMonoid.changeOfBasis_self`, `TauCeti.MatrixMonoid.changeOfBasis_symm` and
  `TauCeti.MatrixMonoid.changeOfBasis_trans`: the cocycle relations.
* `TauCeti.MatrixMonoid.pointsEndMulEquiv`: the points of the matrix monoid are the
  endomorphisms of `A ⊗[R] V`.
* `TauCeti.MatrixMonoid.pointsEndMulEquiv_changeOfBasis`: this identification is independent of
  the basis.
* `TauCeti.MatrixMonoid.endRepresentation` and
  `TauCeti.MatrixMonoid.endRepresentation_corestrict_changeOfBasis`: the action of `End(V)` on a
  comodule, independent of the basis.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§1.c and 4.a, the monoid scheme `End_V` and its
  representations.
* J. A. Green, *Polynomial Representations of GLₙ*, §2.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti

namespace MatrixMonoid

universe u v v' v'' w

variable {R : Type u} [CommRing R] {ι : Type v} [Fintype ι] [DecidableEq ι]
  {κ : Type v'} [Fintype κ] [DecidableEq κ]

/-! ### Substituting `P X Q` for the generic matrix -/

section Conj

/-- Two algebra morphisms out of the matrix-coordinate bialgebra are equal once their matrices
are. -/
private theorem algHom_ext_pointToMatrix {A : Type*} [CommSemiring A] [Algebra R A]
    {f g : coordinateBialgebra R κ →ₐ[R] A}
    (h : pointToMatrix (toConv f) = pointToMatrix (toConv g)) : f = g :=
  coordinateBialgebra_algHom_ext R κ fun i j ↦ by
    simpa using congr($h i j)

variable (P : Matrix κ ι R) (Q : Matrix ι κ R)

/-- The substitution `X' ↦ P X Q` of the generic matrix `X` for the generic matrix `X'`. -/
private noncomputable def conjAlgHom : coordinateBialgebra R κ →ₐ[R] coordinateBialgebra R ι :=
  (matrixToPoint (R := R)
    (P.map (algebraMap R _) * genericMatrix R ι * Q.map (algebraMap R _))).ofConv

/-- On points, `conjAlgHom P Q` sends the matrix `g` to `P g Q`. -/
private theorem pointToMatrix_toConv_comp_conjAlgHom {A : Type*} [CommSemiring A] [Algebra R A]
    (f : coordinateBialgebra R ι →ₐ[R] A) :
    pointToMatrix (toConv (f.comp (conjAlgHom P Q))) =
      P.map (algebraMap R A) * pointToMatrix (toConv f) * Q.map (algebraMap R A) := by
  rw [conjAlgHom, ← ofConv_toConv f, pointToMatrix_toConv_comp, pointToMatrix_matrixToPoint,
    Matrix.map_map_algebraMap_mul_mul_map_algebraMap, ofConv_toConv,
    map_genericMatrix_eq_pointToMatrix]

/-- `conjAlgHom P Q` sends the generic matrix `X'` to `P X Q`. -/
private theorem map_conjAlgHom_genericMatrix :
    (genericMatrix R κ).map (conjAlgHom P Q) =
      P.map (algebraMap R _) * genericMatrix R ι * Q.map (algebraMap R _) := by
  rw [map_genericMatrix_eq_pointToMatrix, conjAlgHom, toConv_ofConv, pointToMatrix_matrixToPoint]

variable {P Q}

/-- Pushing the comultiplication of the generic matrix through `φ ⊗ φ` gives the product of the
images of `X.map φ` under the two inclusions. -/
private theorem map_tensorMap_comp_comulAlgHom_genericMatrix {B : Type*} [CommSemiring B]
    [Algebra R B] (φ : coordinateBialgebra R κ →ₐ[R] B) :
    (genericMatrix R κ).map
        ((Algebra.TensorProduct.map φ φ).comp (Bialgebra.comulAlgHom R _)) =
      ((genericMatrix R κ).map φ).map (Algebra.TensorProduct.includeLeft (R := R) (S := R)) *
        ((genericMatrix R κ).map φ).map (Algebra.TensorProduct.includeRight (R := R)) := by
  rw [AlgHom.coe_comp, ← Matrix.map_map, map_comulAlgHom_genericMatrix]
  ext i j
  simp [Matrix.mul_apply, map_sum]

/-- For mutually inverse `P` and `Q`, the substitution `X' ↦ P X Q` is a bialgebra morphism. -/
private noncomputable def conjBialgHom (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    coordinateBialgebra R κ →ₐc[R] coordinateBialgebra R ι :=
  BialgHom.ofAlgHom (conjAlgHom P Q)
    (algHom_ext_pointToMatrix <| by
      rw [pointToMatrix_toConv_comp_conjAlgHom, ← map_genericMatrix_eq_pointToMatrix,
        ← map_genericMatrix_eq_pointToMatrix, map_counitAlgHom_genericMatrix,
        map_counitAlgHom_genericMatrix]
      simp [hPQ])
    (algHom_ext_pointToMatrix <| by
      -- Both sides are computed on the generic matrix `X'`: the left side is `(P X Q)_L (P X Q)_R`
      -- and the right side is `Δ (P X Q) = P (X_L X_R) Q`.
      rw [← map_genericMatrix_eq_pointToMatrix, ← map_genericMatrix_eq_pointToMatrix,
        map_tensorMap_comp_comulAlgHom_genericMatrix, AlgHom.coe_comp, ← Matrix.map_map,
        map_conjAlgHom_genericMatrix, Matrix.map_map_algebraMap_mul_mul_map_algebraMap,
        Matrix.map_map_algebraMap_mul_mul_map_algebraMap,
        Matrix.map_map_algebraMap_mul_mul_map_algebraMap, map_comulAlgHom_genericMatrix]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Q.map _) (P.map _), Matrix.map_mul_map_eq_one Q _ hQP,
        Matrix.one_mul])

/-- The substitutions `X ↦ Q X' P` and `X' ↦ P X Q` are inverse when `Q P = 1`. -/
private theorem conjAlgHom_comp_conjAlgHom (h : Q * P = 1) :
    (conjAlgHom P Q).comp (conjAlgHom Q P) = AlgHom.id R (coordinateBialgebra R ι) := by
  apply algHom_ext_pointToMatrix
  rw [pointToMatrix_toConv_comp_conjAlgHom, ← map_genericMatrix_eq_pointToMatrix,
    ← map_genericMatrix_eq_pointToMatrix, map_conjAlgHom_genericMatrix, AlgHom.coe_id,
    Matrix.map_id]
  simp only [Matrix.mul_assoc, ← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.mul_one]
  simp only [← Matrix.mul_assoc, ← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.one_mul]

/-- `conjBialgHom` has `conjAlgHom` as its underlying algebra morphism. -/
private theorem toAlgHom_conjBialgHom (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    (conjBialgHom hPQ hQP : coordinateBialgebra R κ →ₐ[R] coordinateBialgebra R ι) =
      conjAlgHom P Q :=
  (rfl)

/-- The bialgebra substitutions `X ↦ Q X' P` and `X' ↦ P X Q` are inverse when `Q P = 1`. -/
private theorem conjBialgHom_comp_conjBialgHom (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    (conjBialgHom hPQ hQP).comp (conjBialgHom hQP hPQ) =
      BialgHom.id R (coordinateBialgebra R ι) :=
  BialgHom.coe_toAlgHom_injective <| by
    rw [BialgHom.comp_toAlgHom, toAlgHom_conjBialgHom, toAlgHom_conjBialgHom,
      BialgHom.id_toAlgHom, conjAlgHom_comp_conjAlgHom hQP]

end Conj

/-! ### Change of basis -/

section ChangeOfBasis

variable {V : Type*} [AddCommMonoid V] [Module R V]

/-- **The coordinate bialgebras of `End(V)` in two bases are isomorphic.** For bases `b` and `b'`
of `V`, the substitution `X' ↦ P X Q` of the generic matrices, with `P = b'.toMatrix b` and
`Q = b.toMatrix b'`, is an isomorphism of bialgebras from the coordinates `R[X'ₐₑ]` of the
matrices in the basis `b'` to the coordinates `R[Xᵢⱼ]` of the matrices in the basis `b`. -/
noncomputable def changeOfBasis (b : Module.Basis ι R V) (b' : Module.Basis κ R V) :
    coordinateBialgebra R κ ≃ₐc[R] coordinateBialgebra R ι :=
  BialgEquiv.ofBialgHom
    (conjBialgHom (b'.toMatrix_mul_toMatrix_flip b) (b.toMatrix_mul_toMatrix_flip b'))
    (conjBialgHom (b.toMatrix_mul_toMatrix_flip b') (b'.toMatrix_mul_toMatrix_flip b))
    (conjBialgHom_comp_conjBialgHom _ _) (conjBialgHom_comp_conjBialgHom _ _)

variable (b : Module.Basis ι R V) (b' : Module.Basis κ R V)

/-- The underlying algebra morphism of `changeOfBasis b b'` is the substitution `X' ↦ P X Q`. -/
private theorem toAlgHom_changeOfBasis :
    (changeOfBasis b b' : coordinateBialgebra R κ →ₐ[R] coordinateBialgebra R ι) =
      conjAlgHom (b'.toMatrix b) (b.toMatrix b') := by
  refine AlgHom.ext fun x ↦ ?_
  rw [← toAlgHom_conjBialgHom (b'.toMatrix_mul_toMatrix_flip b) (b.toMatrix_mul_toMatrix_flip b'),
    BialgHom.coe_toAlgHom]
  simp [changeOfBasis]

/-- **The change of basis on points.** Precomposing a point with `changeOfBasis b b'` conjugates
its matrix by the change-of-basis matrices: a matrix `g` in the basis `b` becomes
`b'.toMatrix b * g * b.toMatrix b'`, the matrix in the basis `b'` of the same endomorphism. -/
@[simp]
theorem pointToMatrix_toConv_comp_changeOfBasis {A : Type w} [CommSemiring A] [Algebra R A]
    (f : coordinateBialgebra R ι →ₐ[R] A) :
    pointToMatrix (toConv (f.comp (changeOfBasis b b' : _ →ₐ[R] _))) =
      (b'.toMatrix b).map (algebraMap R A) * pointToMatrix (toConv f) *
        (b.toMatrix b').map (algebraMap R A) := by
  rw [toAlgHom_changeOfBasis, pointToMatrix_toConv_comp_conjAlgHom]

/-- `changeOfBasis b b'` sends the generic matrix of the basis `b'` to
`b'.toMatrix b * X * b.toMatrix b'`, with `X` the generic matrix of the basis `b`. -/
theorem map_changeOfBasis_genericMatrix :
    (genericMatrix R κ).map (changeOfBasis b b') =
      (b'.toMatrix b).map (algebraMap R _) * genericMatrix R ι *
        (b.toMatrix b').map (algebraMap R _) := by
  have h := pointToMatrix_toConv_comp_changeOfBasis b b' (AlgHom.id R _)
  rw [AlgHom.id_comp, pointToMatrix_toConv_id] at h
  exact (map_genericMatrix_eq_pointToMatrix _).trans h

/-- Two bialgebra isomorphisms out of the matrix-coordinate bialgebra are equal once they agree
on the generic matrix. -/
private theorem bialgEquiv_ext_genericMatrix {ν : Type*} [Fintype ν] [DecidableEq ν]
    {e e' : coordinateBialgebra R κ ≃ₐc[R] coordinateBialgebra R ν}
    (h : (genericMatrix R κ).map e = (genericMatrix R κ).map e') : e = e' := by
  have h' : (e : coordinateBialgebra R κ →ₐ[R] coordinateBialgebra R ν) = e' :=
    algHom_ext_pointToMatrix <| by
      rw [← map_genericMatrix_eq_pointToMatrix, ← map_genericMatrix_eq_pointToMatrix]
      exact h
  exact BialgEquiv.ext fun x ↦ congr($h' x)

/-- The change of basis from a basis to itself is the identity. -/
@[simp]
theorem changeOfBasis_self : changeOfBasis b b = BialgEquiv.refl R _ := by
  apply bialgEquiv_ext_genericMatrix
  rw [map_changeOfBasis_genericMatrix, Module.Basis.toMatrix_self,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, Matrix.mul_one]
  ext i j
  simp

/-- The inverse of the change of basis from `b'` to `b` is the change of basis from `b` to
`b'`. -/
@[simp]
theorem changeOfBasis_symm : (changeOfBasis b b').symm = changeOfBasis b' b :=
  BialgEquiv.ofBialgHom_symm _ _ _ _

/-- **The cocycle relation.** Changing basis from `b''` to `b'` and then from `b'` to `b` is
changing basis from `b''` to `b`. -/
@[simp]
theorem changeOfBasis_trans {ν : Type v''} [Fintype ν] [DecidableEq ν]
    (b'' : Module.Basis ν R V) :
    (changeOfBasis b' b'').trans (changeOfBasis b b') = changeOfBasis b b'' := by
  apply bialgEquiv_ext_genericMatrix
  have h : (genericMatrix R ν).map ((changeOfBasis b' b'').trans (changeOfBasis b b')) =
      ((genericMatrix R ν).map (changeOfBasis b' b'')).map (changeOfBasis b b') := by
    ext i j
    simp
  rw [h, map_changeOfBasis_genericMatrix, Matrix.map_map_algebraMap_mul_mul_map_algebraMap,
    map_changeOfBasis_genericMatrix,
    map_changeOfBasis_genericMatrix]
  simp only [Matrix.mul_assoc, ← Matrix.map_mul, Module.Basis.toMatrix_mul_toMatrix]
  simp only [← Matrix.mul_assoc, ← Matrix.map_mul, Module.Basis.toMatrix_mul_toMatrix]

end ChangeOfBasis

/-! ### The points of `End(V)` -/

section End

variable {V : Type*} [AddCommMonoid V] [Module R V]
variable (b : Module.Basis ι R V) (b' : Module.Basis κ R V)
variable (A : Type w) [CommSemiring A] [Algebra R A]

/-- **The points of `End(V)`.** Through a basis `b` of `V`, a point of the matrix monoid with
values in `A` is the `A`-linear endomorphism of `A ⊗[R] V` whose matrix in the base-changed basis
is the matrix of the point. Convolution of points is composition of endomorphisms. -/
noncomputable def pointsEndMulEquiv :
    WithConv (coordinateBialgebra R ι →ₐ[R] A) ≃* Module.End A (A ⊗[R] V) :=
  (pointsMulEquiv R ι A).trans
    (Matrix.toLinAlgEquiv (Algebra.TensorProduct.basis A b)).toMulEquiv

/-- The endomorphism attached to a point is the endomorphism with the matrix of the point in the
base-changed basis. -/
theorem pointsEndMulEquiv_apply (f : WithConv (coordinateBialgebra R ι →ₐ[R] A)) :
    pointsEndMulEquiv b A f =
      Matrix.toLinAlgEquiv (Algebra.TensorProduct.basis A b) (pointToMatrix f) := by
  simp [pointsEndMulEquiv]

/-- The endomorphism attached to a point has the matrix of the point in the base-changed
basis. -/
@[simp]
theorem toMatrix_pointsEndMulEquiv (f : WithConv (coordinateBialgebra R ι →ₐ[R] A)) :
    LinearMap.toMatrix (Algebra.TensorProduct.basis A b) (Algebra.TensorProduct.basis A b)
      (pointsEndMulEquiv b A f) = pointToMatrix f := by
  ext i j
  rw [LinearMap.toMatrix_apply, ← LinearMap.toMatrixAlgEquiv_apply, pointsEndMulEquiv_apply,
    LinearMap.toMatrixAlgEquiv_toLinAlgEquiv]

/-- The endomorphism attached to a point sends `1 ⊗ bⱼ` to `∑ᵢ f(Xᵢⱼ) • (1 ⊗ bᵢ)`. -/
theorem pointsEndMulEquiv_one_tmul (f : WithConv (coordinateBialgebra R ι →ₐ[R] A)) (j : ι) :
    pointsEndMulEquiv b A f (1 ⊗ₜ[R] b j) =
      ∑ i, pointToMatrix f i j • (1 ⊗ₜ[R] b i : A ⊗[R] V) := by
  simp [pointsEndMulEquiv_apply, ← Algebra.TensorProduct.basis_apply, Matrix.toLinAlgEquiv_self]

/-- The point attached to an endomorphism has the matrix of the endomorphism in the base-changed
basis. -/
@[simp]
theorem pointToMatrix_pointsEndMulEquiv_symm (e : Module.End A (A ⊗[R] V)) :
    pointToMatrix ((pointsEndMulEquiv b A).symm e) =
      LinearMap.toMatrix (Algebra.TensorProduct.basis A b) (Algebra.TensorProduct.basis A b) e := by
  rw [← toMatrix_pointsEndMulEquiv b A, MulEquiv.apply_symm_apply]

/-- The point attached to an endomorphism evaluates the coordinates at the entries of the matrix of
the endomorphism in the base-changed basis. -/
theorem pointsEndMulEquiv_symm_apply (e : Module.End A (A ⊗[R] V)) :
    (pointsEndMulEquiv b A).symm e = matrixToPoint (LinearMap.toMatrix
      (Algebra.TensorProduct.basis A b) (Algebra.TensorProduct.basis A b) e) := by
  rw [← pointToMatrix_pointsEndMulEquiv_symm, matrixToPoint_pointToMatrix]

/-- **The points of `End(V)` do not depend on the basis.** A point `f` in the coordinates of the
basis `b` and the point `f ∘ changeOfBasis b b'` in the coordinates of the basis `b'` give the
same endomorphism of `A ⊗[R] V`. -/
@[simp]
theorem pointsEndMulEquiv_changeOfBasis (f : WithConv (coordinateBialgebra R ι →ₐ[R] A)) :
    pointsEndMulEquiv b' A (toConv (f.ofConv.comp (changeOfBasis b b' : _ →ₐ[R] _))) =
      pointsEndMulEquiv b A f := by
  apply (LinearMap.toMatrix (Algebra.TensorProduct.basis A b')
    (Algebra.TensorProduct.basis A b')).injective
  rw [toMatrix_pointsEndMulEquiv, pointToMatrix_toConv_comp_changeOfBasis, toConv_ofConv,
    ← basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix (Algebra.TensorProduct.basis A b')
      (Algebra.TensorProduct.basis A b) (Algebra.TensorProduct.basis A b')
      (Algebra.TensorProduct.basis A b),
    toMatrix_pointsEndMulEquiv, Algebra.TensorProduct.basis_toMatrix_basis,
    Algebra.TensorProduct.basis_toMatrix_basis]

/-! ### Representations of `End(V)` -/

variable {A} (M : Type*) [AddCommMonoid M] [Module R M]
  [Comodule R (coordinateBialgebra R ι) M]

/-- **The action of `End(V)` on a comodule.** Through a basis `b` of `V`, an `A`-linear
endomorphism of `A ⊗[R] V` acts on `A ⊗[R] M` as the point of the matrix monoid with its matrix
in the base-changed basis. -/
noncomputable def endRepresentation : Representation A (Module.End A (A ⊗[R] V)) (A ⊗[R] M) :=
  (Comodule.pointsRepresentation M).comp (pointsEndMulEquiv b A).symm.toMonoidHom

/-- The endomorphism attached to a point acts on `A ⊗[R] M` as that point. -/
@[simp]
theorem endRepresentation_pointsEndMulEquiv (f : WithConv (coordinateBialgebra R ι →ₐ[R] A)) :
    endRepresentation b M (pointsEndMulEquiv b A f) = Comodule.endOfPoint M f.ofConv := by
  simp [endRepresentation, Comodule.pointsRepresentation_apply]

/-- An endomorphism acts on `A ⊗[R] M` as the point whose matrix is the matrix of the
endomorphism in the base-changed basis. -/
theorem endRepresentation_apply (e : Module.End A (A ⊗[R] V)) :
    endRepresentation b M e = matrixRepresentation M (LinearMap.toMatrix
      (Algebra.TensorProduct.basis A b) (Algebra.TensorProduct.basis A b) e) := by
  rw [matrixRepresentation_apply, ← pointsEndMulEquiv_symm_apply]
  simp [endRepresentation, Comodule.pointsRepresentation_apply]

/-- **The action of `End(V)` does not depend on the basis.** Corestricting a comodule over the
coordinates of the basis `b` to the coordinates of the basis `b'`, along `changeOfBasis b' b`,
leaves the action of every endomorphism of `A ⊗[R] V` unchanged. -/
theorem endRepresentation_corestrict_changeOfBasis (e : Module.End A (A ⊗[R] V)) :
    (letI : Comodule R (coordinateBialgebra R κ) M :=
      Comodule.Corestrict (changeOfBasis b' b).toBialgHom.toCoalgHom
     endRepresentation b' M e) = endRepresentation b M e := by
  obtain ⟨f, rfl⟩ := (pointsEndMulEquiv b A).surjective e
  conv_lhs => rw [← pointsEndMulEquiv_changeOfBasis b b']
  rw [endRepresentation_pointsEndMulEquiv, endRepresentation_pointsEndMulEquiv, ofConv_toConv,
    Comodule.endOfPoint_corestrict]
  congr 1
  refine AlgHom.ext fun x ↦ ?_
  have h := (changeOfBasis b b').apply_symm_apply x
  rw [changeOfBasis_symm] at h
  simp [h]

end End

end MatrixMonoid

end TauCeti
