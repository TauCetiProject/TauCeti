/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MatrixMonoid.Representation
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.RingTheory.TensorProduct.Free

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

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- Pushing a matrix of the form `P M Q`, with constant `P` and `Q`, along an algebra morphism
pushes the middle factor only. -/
private theorem map_conj {C B F : Type*} [CommSemiring C] [Algebra R C] [CommSemiring B]
    [Algebra R B] [FunLike F C B] [AlgHomClass F R C B] (ψ : F) (P : Matrix κ ι R)
    (Q : Matrix ι κ R) (M : Matrix ι ι C) :
    (P.map (algebraMap R C) * M * Q.map (algebraMap R C)).map ψ =
      P.map (algebraMap R B) * M.map ψ * Q.map (algebraMap R B) := by
  ext i j
  simp [Matrix.mul_apply, map_sum, AlgHomClass.commutes]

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
    map_conj, ofConv_toConv, map_genericMatrix_eq_pointToMatrix]

/-- `conjAlgHom P Q` sends the generic matrix `X'` to `P X Q`. -/
private theorem map_conjAlgHom_genericMatrix :
    (genericMatrix R κ).map (conjAlgHom P Q) =
      P.map (algebraMap R _) * genericMatrix R ι * Q.map (algebraMap R _) := by
  rw [map_genericMatrix_eq_pointToMatrix, conjAlgHom, toConv_ofConv, pointToMatrix_matrixToPoint]

variable {P Q}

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
      -- Both sides are computed on the generic matrix `X'`: the left side is `Δ X' = X'_L X'_R`
      -- pushed through `φ ⊗ φ`, the right side is `Δ (P X Q) = P (X_L X_R) Q`.
      set φ := conjAlgHom P Q
      have hL : ⇑(Algebra.TensorProduct.map φ φ) ∘
          ⇑(Algebra.TensorProduct.includeLeft (R := R) (S := R)) =
          ⇑(Algebra.TensorProduct.includeLeft (R := R) (S := R)) ∘ ⇑φ := by
        ext x; simp
      have hR : ⇑(Algebra.TensorProduct.map φ φ) ∘
          ⇑(Algebra.TensorProduct.includeRight (R := R)) =
          ⇑(Algebra.TensorProduct.includeRight (R := R)) ∘ ⇑φ := by
        ext x; simp
      have hQP' : Q.map (algebraMap R (coordinateBialgebra R ι ⊗[R] coordinateBialgebra R ι)) *
          P.map (algebraMap R (coordinateBialgebra R ι ⊗[R] coordinateBialgebra R ι)) = 1 := by
        rw [← Matrix.map_mul, hQP, Matrix.map_one _ (map_zero _) (map_one _)]
      rw [← map_genericMatrix_eq_pointToMatrix, ← map_genericMatrix_eq_pointToMatrix,
        AlgHom.coe_comp, AlgHom.coe_comp, ← Matrix.map_map, ← Matrix.map_map,
        map_comulAlgHom_genericMatrix, map_conjAlgHom_genericMatrix, map_conj,
        map_comulAlgHom_genericMatrix, ← AlgHom.mapMatrix_apply (Algebra.TensorProduct.map φ φ),
        map_mul, AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply, Matrix.map_map, Matrix.map_map,
        hL, hR, ← Matrix.map_map, ← Matrix.map_map,
        map_conjAlgHom_genericMatrix, map_conj, map_conj]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Q.map _) (P.map _), hQP', Matrix.one_mul])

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
    (BialgHom.ext fun x ↦
      congr($(conjAlgHom_comp_conjAlgHom (b.toMatrix_mul_toMatrix_flip b')) x))
    (BialgHom.ext fun x ↦
      congr($(conjAlgHom_comp_conjAlgHom (b'.toMatrix_mul_toMatrix_flip b)) x))

variable (b : Module.Basis ι R V) (b' : Module.Basis κ R V)

/-- **The change of basis on points.** Precomposing a point with `changeOfBasis b b'` conjugates
its matrix by the change-of-basis matrices: a matrix `g` in the basis `b` becomes
`b'.toMatrix b * g * b.toMatrix b'`, the matrix in the basis `b'` of the same endomorphism. -/
@[simp]
theorem pointToMatrix_toConv_comp_changeOfBasis {A : Type w} [CommSemiring A] [Algebra R A]
    (f : coordinateBialgebra R ι →ₐ[R] A) :
    pointToMatrix (toConv (f.comp (changeOfBasis b b' : _ →ₐ[R] _))) =
      (b'.toMatrix b).map (algebraMap R A) * pointToMatrix (toConv f) *
        (b.toMatrix b').map (algebraMap R A) :=
  pointToMatrix_toConv_comp_conjAlgHom _ _ f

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
  (rfl)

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
  rw [h, map_changeOfBasis_genericMatrix, map_conj, map_changeOfBasis_genericMatrix,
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

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- The matrix of the base-changed identity in two base-changed bases is the base-changed
change-of-basis matrix. -/
private theorem basis_toMatrix_basis :
    (Algebra.TensorProduct.basis A b').toMatrix (Algebra.TensorProduct.basis A b) =
      (b'.toMatrix b).map (algebraMap R A) := by
  ext i j
  simp [Module.Basis.toMatrix_apply, Algebra.TensorProduct.basis_repr_tmul]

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
    toMatrix_pointsEndMulEquiv, basis_toMatrix_basis, basis_toMatrix_basis]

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
  obtain ⟨f, rfl⟩ := (pointsEndMulEquiv b A).surjective e
  rw [endRepresentation_pointsEndMulEquiv, toMatrix_pointsEndMulEquiv,
    matrixRepresentation_pointToMatrix]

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
  ext x
  simp [← changeOfBasis_symm b b', -changeOfBasis_symm]

end End

end MatrixMonoid

end TauCeti
