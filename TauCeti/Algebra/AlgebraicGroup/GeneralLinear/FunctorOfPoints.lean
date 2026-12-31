/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.HopfAlgebra
public import TauCeti.Algebra.AlgebraicGroup.PointsFunctor
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Subalgebra

/-!
# The functor of points of the general linear group

For a commutative ring `R` and `n : ℕ`, this file identifies the convolution group of
algebra-valued points of the coordinate Hopf algebra

`R[Xᵢⱼ][det(X)⁻¹]`

with Mathlib's general linear group. A point is sent to the matrix of its values on the
localized generic entries. Conversely, an invertible matrix defines polynomial evaluation,
which extends uniquely across the determinant localization. The matrix-multiplication
comultiplication makes this equivalence multiplicative in the ordinary, rather than opposite,
order.

The equivalences are natural in the commutative value algebra. They therefore assemble into a
natural isomorphism from `HopfAlgebra.pointsFunctor` for `coordinateHopfAlgebra` to the functor
of invertible matrices. The construction includes rank zero and zero rings, without a
nontriviality or positive-rank assumption.

Along a map of value algebras `A → B`, a matrix over `B` comes from a point with values in `A`
exactly when it is the image of a matrix over `A` whose determinant is a unit of `A`. For the
valuation ring `O` of a nonarchimedean local field `E`, a diagonal matrix with entries in `O`
comes from such a point exactly when its entries are units of `O`, so `diag(ϖ, 1)` for a
uniformizer `ϖ` does not, although its entries are integral and its determinant is nonzero.

## Main declarations

* `TauCeti.GeneralLinear.pointToGeneralLinear`: the invertible matrix read from a point, with
  `TauCeti.GeneralLinear.map_genericMatrix_eq_coe_pointToGeneralLinear` identifying it with the
  transported generic matrix.
* `TauCeti.GeneralLinear.generalLinearToPoint`: the point obtained by matrix evaluation;
  `TauCeti.GeneralLinear.map_genericMatrix_generalLinearToPoint` recovers the matrix from it, and
  `TauCeti.GeneralLinear.generalLinearToPoint_one` identifies the identity point.
* `TauCeti.GeneralLinear.map_genericMatrix_eq_coe_iff`: an algebra map out of the coordinate Hopf
  algebra is evaluation at the image of the generic matrix.
* `TauCeti.GeneralLinear.pointsMulEquiv`: the group equivalence between convolution points and
  invertible matrices.
* `TauCeti.GeneralLinear.pointToGeneralLinear_mapValue` and
  `TauCeti.GeneralLinear.pointsMulEquiv_mapValue`: the point identification and the bundled
  equivalence are natural in the value algebra;
  `TauCeti.GeneralLinear.generalLinearToPoint_map_apply` is the same statement for the values of
  coordinate functions.
* `TauCeti.GeneralLinear.pointsMulEquiv_pointsFunctor_map` and
  `TauCeti.GeneralLinear.pointsFunctor_map_pointsMulEquiv_symm`: the same naturality for the maps of
  `HopfAlgebra.pointsFunctor`.
* `TauCeti.GeneralLinear.coe_inv_pointsMulEquiv_apply`: the entries of the inverse matrix of a
  point are its values on the antipodes of the generic entries.
* `TauCeti.GeneralLinear.generalLinearToPoint_apply_mem`: a point of `GLₙ` whose matrix and
  inverse determinant lie in a subalgebra takes values in that subalgebra.
* `TauCeti.GeneralLinear.range_coe_pointsMulEquiv_mapValue`: the matrices coming from points with
  values in `A` are the images of the matrices over `A` with unit determinant.
* `TauCeti.GeneralLinear.diagonal_mem_range_coe_pointsMulEquiv_mapValue_iff`: along an injective
  map, a diagonal matrix comes from a point exactly when its entries are units.
* `TauCeti.GeneralLinear.generalLinearFunctor`: the group-valued functor of invertible matrices.
* `TauCeti.GeneralLinear.pointsNatIso`: the natural isomorphism between the two functors.
* `TauCeti.GeneralLinear.toPoints`: a homomorphism to `GLₙ(A)`, read as a homomorphism to the points
  of the coordinate Hopf algebra.

## References

* J. S. Milne, *Algebraic Groups* (2017), §2.8 and §§3.2--3.6.
* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  Ex. 2.3, p. 3.
* The Stacks Project, Tags
  [022W](https://stacks.math.columbia.edu/tag/022W) and
  [00CM](https://stacks.math.columbia.edu/tag/00CM).
-/

public section

open CategoryTheory WithConv

namespace TauCeti

namespace GeneralLinear

universe u w w'

variable {R : Type u} [CommRing R] (n : ℕ)

section Pointwise

variable {A : Type w} [CommRing A] [Algebra R A]

/-- The invertible matrix obtained by evaluating a point on the generic matrix. -/
noncomputable def pointToGeneralLinear
    (f : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) :
    Matrix.GeneralLinearGroup (Fin n) A :=
  Matrix.GeneralLinearGroup.mk'' ((genericMatrix R n).map f.ofConv) <| by
    rw [← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
    exact (isUnit_det_genericMatrix R n).map f.ofConv

/-- Reading a point as an invertible matrix evaluates it on the corresponding bundled
coordinate. -/
@[simp]
theorem pointToGeneralLinear_apply
    (f : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) (i j : Fin n) :
    pointToGeneralLinear n f i j =
      f.ofConv (coordinateHopfAlgebraAlgEquiv R n
        (coordinateRingMap R n (MvPolynomial.X (i, j)))) := by
  simp [pointToGeneralLinear]

/-- **The generic matrix transported along an algebra morphism out of the coordinate Hopf algebra
is the matrix of the point that morphism is.** -/
theorem map_genericMatrix_eq_coe_pointToGeneralLinear
    (ψ : coordinateHopfAlgebra R n →ₐ[R] A) :
    (genericMatrix R n).map ψ =
      ((pointToGeneralLinear n (toConv ψ) : Matrix.GeneralLinearGroup (Fin n) A) :
        Matrix (Fin n) (Fin n) A) := by
  ext i j
  rw [Matrix.map_apply, genericMatrix_apply, pointToGeneralLinear_apply,
    WithConv.ofConv_toConv]

/-- Evaluate the polynomial coordinate ring at the entries of an invertible matrix. -/
private noncomputable def evaluationOfGeneralLinear
    (g : Matrix.GeneralLinearGroup (Fin n) A) :
    MatrixMonoid.CoordinateRing R (Fin n) →ₐ[R] A :=
  MvPolynomial.aeval fun ij : Fin n × Fin n ↦
    g.val ij.1 ij.2

private theorem evaluationOfGeneralLinear_determinant_isUnit
    (g : Matrix.GeneralLinearGroup (Fin n) A) :
    IsUnit (evaluationOfGeneralLinear (R := R) n g
      (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) R))) := by
  rw [evaluationOfGeneralLinear, AlgHom.map_det,
    Matrix.mvPolynomialX_mapMatrix_aeval]
  exact Matrix.isUnits_det_units g

/-- Extend matrix evaluation to the localization in which the determinant is inverted. -/
private noncomputable def localizedEvaluationOfGeneralLinear
    (g : Matrix.GeneralLinearGroup (Fin n) A) : CoordinateRing R n →ₐ[R] A :=
  IsLocalization.Away.liftAlgHom
    (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) R))
    (evaluationOfGeneralLinear_determinant_isUnit (R := R) n g)

private theorem localizedEvaluationOfGeneralLinear_coordinateRingMap
    (g : Matrix.GeneralLinearGroup (Fin n) A) (x : MatrixMonoid.CoordinateRing R (Fin n)) :
    localizedEvaluationOfGeneralLinear (R := R) n g (coordinateRingMap R n x) =
      evaluationOfGeneralLinear (R := R) n g x := by
  rw [coordinateRingMap_apply]
  simp [-coordinateRingMap_apply, localizedEvaluationOfGeneralLinear]

/-- The point of the bundled general linear coordinate Hopf algebra obtained by evaluating the
generic matrix at an invertible matrix. -/
noncomputable def generalLinearToPoint
    (g : Matrix.GeneralLinearGroup (Fin n) A) :
    WithConv (coordinateHopfAlgebra R n →ₐ[R] A) :=
  toConv ((localizedEvaluationOfGeneralLinear (R := R) n g).comp
    (coordinateHopfAlgebraAlgEquiv R n).symm.toAlgHom)

private theorem generalLinearToPoint_ofConv
    (g : Matrix.GeneralLinearGroup (Fin n) A) :
    (generalLinearToPoint (R := R) n g).ofConv =
      (localizedEvaluationOfGeneralLinear (R := R) n g).comp
        (coordinateHopfAlgebraAlgEquiv R n).symm.toAlgHom := by
  rw [generalLinearToPoint]

/-- Evaluation at an invertible matrix sends a polynomial in the bundled coordinate ring to its
multivariable polynomial evaluation at the matrix entries. -/
@[simp]
theorem generalLinearToPoint_coordinateRingMap
    (g : Matrix.GeneralLinearGroup (Fin n) A) (x : MatrixMonoid.CoordinateRing R (Fin n)) :
    (generalLinearToPoint (R := R) n g).ofConv
        (coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n x)) =
      MvPolynomial.aeval (fun ij : Fin n × Fin n ↦ g.val ij.1 ij.2) x := by
  simp [generalLinearToPoint_ofConv, localizedEvaluationOfGeneralLinear_coordinateRingMap,
    evaluationOfGeneralLinear]

/-- The point obtained from an invertible matrix sends a bundled generic coordinate to the
corresponding matrix entry. -/
theorem generalLinearToPoint_apply
    (g : Matrix.GeneralLinearGroup (Fin n) A) (i j : Fin n) :
    (generalLinearToPoint (R := R) n g).ofConv
        (coordinateHopfAlgebraAlgEquiv R n
          (coordinateRingMap R n (MvPolynomial.X (i, j)))) =
      g.val i j := by
  rw [generalLinearToPoint_coordinateRingMap]
  exact MvPolynomial.aeval_X _ _

/-- Evaluating the point associated to an invertible matrix recovers that matrix. -/
@[simp]
theorem pointToGeneralLinear_generalLinearToPoint
    (g : Matrix.GeneralLinearGroup (Fin n) A) :
    pointToGeneralLinear (R := R) n (generalLinearToPoint (R := R) n g) = g := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [pointToGeneralLinear_apply, generalLinearToPoint_apply]

/-- The generic matrix transported along the point attached to an invertible matrix is that
matrix. -/
@[simp]
theorem map_genericMatrix_generalLinearToPoint (g : Matrix.GeneralLinearGroup (Fin n) A) :
    (genericMatrix R n).map (generalLinearToPoint (R := R) n g).ofConv =
      (g : Matrix (Fin n) (Fin n) A) := by
  rw [map_genericMatrix_eq_coe_pointToGeneralLinear, toConv_ofConv,
    pointToGeneralLinear_generalLinearToPoint]

/-- The point attached to an invertible matrix takes the generic determinant to the determinant
of that matrix. -/
@[simp]
theorem generalLinearToPoint_det (g : Matrix.GeneralLinearGroup (Fin n) A) :
    (generalLinearToPoint (R := R) n g).ofConv (genericMatrix R n).det =
      (g : Matrix (Fin n) (Fin n) A).det := by
  rw [AlgHom.map_det, AlgHom.mapMatrix_apply, map_genericMatrix_generalLinearToPoint]

/-- Forming a point from the invertible matrix read from a point recovers the original point. -/
@[simp]
theorem generalLinearToPoint_pointToGeneralLinear
    (f : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) :
    generalLinearToPoint (R := R) n (pointToGeneralLinear n f) = f := by
  apply WithConv.ext
  apply coordinateHopfAlgebra_algHom_ext R n
  intro i j
  rw [generalLinearToPoint_apply, pointToGeneralLinear_apply]

/-- An algebra map out of the coordinate Hopf algebra sends the generic matrix to `g` exactly when
it is evaluation at `g`. -/
theorem map_genericMatrix_eq_coe_iff {φ : coordinateHopfAlgebra R n →ₐ[R] A}
    {g : Matrix.GeneralLinearGroup (Fin n) A} :
    (genericMatrix R n).map φ = (g : Matrix (Fin n) (Fin n) A) ↔
      φ = (generalLinearToPoint n g).ofConv := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_genericMatrix_generalLinearToPoint]⟩
  rw [map_genericMatrix_eq_coe_pointToGeneralLinear, Units.val_inj] at h
  rw [← h, generalLinearToPoint_pointToGeneralLinear, ofConv_toConv]

/-- Reading points as invertible matrices carries convolution to ordinary matrix
multiplication, with the tensor-factor order unchanged. -/
@[simp]
theorem pointToGeneralLinear_mul
    (f g : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) :
    pointToGeneralLinear n (f * g) = pointToGeneralLinear n f * pointToGeneralLinear n g := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  simp only [pointToGeneralLinear_apply, Matrix.GeneralLinearGroup.coe_mul,
    Matrix.mul_apply]
  rw [AlgHom.convMul_apply, coordinateHopfAlgebra_comul_X]
  simp

/-- The convolution group of points of the general linear coordinate Hopf algebra is the
ordinary general linear group. Multiplication has the same order on both sides. -/
noncomputable def pointsMulEquiv :
    WithConv (coordinateHopfAlgebra R n →ₐ[R] A) ≃*
      Matrix.GeneralLinearGroup (Fin n) A where
  toFun := pointToGeneralLinear n
  invFun := generalLinearToPoint (R := R) n
  left_inv := generalLinearToPoint_pointToGeneralLinear n
  right_inv := pointToGeneralLinear_generalLinearToPoint n
  map_mul' := pointToGeneralLinear_mul n

/-- The forward map of `pointsMulEquiv` is evaluation on the localized generic matrix. -/
@[simp]
theorem pointsMulEquiv_apply
    (f : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) :
    pointsMulEquiv n f = pointToGeneralLinear n f :=
  (rfl)

/-- The inverse map of `pointsMulEquiv` is the extension of matrix evaluation across the
determinant localization. -/
@[simp]
theorem pointsMulEquiv_symm_apply (g : Matrix.GeneralLinearGroup (Fin n) A) :
    (pointsMulEquiv (R := R) n).symm g = generalLinearToPoint (R := R) n g :=
  (rfl)

/-- The identity matrix defines the identity convolution point. -/
@[simp]
theorem generalLinearToPoint_one : generalLinearToPoint (R := R) (A := A) n 1 = 1 := by
  simpa only [pointsMulEquiv_symm_apply] using (pointsMulEquiv (R := R) (A := A) n).symm.map_one

/-- The identity convolution point is read as the identity matrix. -/
@[simp]
theorem pointToGeneralLinear_one :
    pointToGeneralLinear n (1 : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) = 1 :=
  map_one (pointsMulEquiv (R := R) (A := A) n)

/-- Reading the inverse of a point as a matrix gives the inverse matrix. -/
@[simp]
theorem pointToGeneralLinear_inv (f : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) :
    pointToGeneralLinear n f⁻¹ = (pointToGeneralLinear n f)⁻¹ :=
  map_inv (pointsMulEquiv (R := R) (A := A) n) f

/-- The point of a product of invertible matrices is the convolution product of the points. -/
@[simp]
theorem generalLinearToPoint_mul (g h : Matrix.GeneralLinearGroup (Fin n) A) :
    generalLinearToPoint (R := R) n (g * h) =
      generalLinearToPoint (R := R) n g * generalLinearToPoint (R := R) n h :=
  map_mul (pointsMulEquiv (R := R) (A := A) n).symm g h

/-- The point of an inverse matrix is the convolution inverse of the point. -/
@[simp]
theorem generalLinearToPoint_inv (g : Matrix.GeneralLinearGroup (Fin n) A) :
    generalLinearToPoint (R := R) n g⁻¹ = (generalLinearToPoint (R := R) n g)⁻¹ :=
  map_inv (pointsMulEquiv (R := R) (A := A) n).symm g

/-- The entries of the invertible matrix of a point inverse are the values of the point on the
antipodes of the generic entries. -/
theorem coe_inv_pointsMulEquiv_apply (f : WithConv (coordinateHopfAlgebra R n →ₐ[R] A))
    (i j : Fin n) :
    (↑(pointsMulEquiv n f)⁻¹ : Matrix (Fin n) (Fin n) A) i j =
      f.ofConv (HopfAlgebra.antipode R (A := coordinateHopfAlgebra R n)
        (coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (MvPolynomial.X (i, j))))) := by
  rw [← map_inv, pointsMulEquiv_apply, pointToGeneralLinear_apply, ← algHom_inv_apply]

end Pointwise

section Naturality

variable {A : Type w} {B : Type w'} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- Reading a point as an invertible matrix commutes with maps of value algebras. -/
theorem pointToGeneralLinear_mapValue (phi : A →ₐ[R] B)
    (f : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) :
    pointToGeneralLinear n
        (AlgHom.mapValue (H := coordinateHopfAlgebra R n) phi f) =
      Matrix.GeneralLinearGroup.map (phi : A →+* B) (pointToGeneralLinear n f) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  simp

/-- Reading a point as an invertible matrix commutes with post-composition by a map of value
algebras. This is `pointToGeneralLinear_mapValue` in the form `simp` reaches: `simp` rewrites
`AlgHom.mapValue phi f` to `toConv (phi.comp f.ofConv)`. -/
@[simp]
theorem pointToGeneralLinear_toConv_comp (phi : A →ₐ[R] B)
    (f : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) :
    pointToGeneralLinear n (toConv (phi.comp f.ofConv)) =
      Matrix.GeneralLinearGroup.map (phi : A →+* B) (pointToGeneralLinear n f) := by
  simpa only [AlgHom.mapValue_apply] using pointToGeneralLinear_mapValue n phi f

/-- The pointwise group equivalence is natural in the value algebra. -/
theorem pointsMulEquiv_mapValue (phi : A →ₐ[R] B)
    (f : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) :
    pointsMulEquiv n (AlgHom.mapValue (H := coordinateHopfAlgebra R n) phi f) =
      Matrix.GeneralLinearGroup.map (phi : A →+* B) (pointsMulEquiv n f) := by
  rw [pointsMulEquiv_apply, pointsMulEquiv_apply, pointToGeneralLinear_mapValue]

/-- Naturality of the inverse pointwise equivalence in the value algebra. -/
theorem mapValue_pointsMulEquiv_symm_apply (phi : A →ₐ[R] B)
    (g : Matrix.GeneralLinearGroup (Fin n) A) :
    AlgHom.mapValue (H := coordinateHopfAlgebra R n) phi
        ((pointsMulEquiv (R := R) n).symm g) =
      (pointsMulEquiv (R := R) n).symm
        (Matrix.GeneralLinearGroup.map (phi : A →+* B) g) := by
  apply (pointsMulEquiv (R := R) (A := B) n).injective
  rw [pointsMulEquiv_mapValue]
  simp

/-- Post-composing the point of an invertible matrix with a map of value algebras gives the point
of the entrywise image matrix. This is `mapValue_pointsMulEquiv_symm_apply` in the form `simp`
reaches. -/
@[simp]
theorem toConv_comp_generalLinearToPoint_ofConv (phi : A →ₐ[R] B)
    (g : Matrix.GeneralLinearGroup (Fin n) A) :
    toConv (phi.comp (generalLinearToPoint (R := R) n g).ofConv) =
      generalLinearToPoint (R := R) n
        (Matrix.GeneralLinearGroup.map (phi : A →+* B) g) := by
  simpa only [AlgHom.mapValue_apply, pointsMulEquiv_symm_apply] using
    mapValue_pointsMulEquiv_symm_apply n phi g

/-- The value of a coordinate function at the entrywise image of an invertible matrix is the image
of its value at the matrix. -/
theorem generalLinearToPoint_map_apply (phi : A →ₐ[R] B)
    (g : Matrix.GeneralLinearGroup (Fin n) A) (x : coordinateHopfAlgebra R n) :
    (generalLinearToPoint n (Matrix.GeneralLinearGroup.map (phi : A →+* B) g)).ofConv x =
      phi ((generalLinearToPoint n g).ofConv x) := by
  rw [← toConv_comp_generalLinearToPoint_ofConv, ofConv_toConv, AlgHom.comp_apply]

/-- **A point of `GLₙ` defined over a subalgebra takes its values there.** If the entries of an
invertible matrix `g` and the inverse of its determinant lie in a subalgebra `S`, then the point
of `GLₙ` attached to `g` sends every coordinate function into `S`: the matrix comes from an
invertible matrix over `S`, and its point is the point of that matrix followed by the inclusion
of `S`. -/
theorem generalLinearToPoint_apply_mem (S : Subalgebra R A)
    {g : Matrix.GeneralLinearGroup (Fin n) A} (hg : ∀ i j, g.val i j ∈ S)
    (hdet : (↑(Matrix.GeneralLinearGroup.det g)⁻¹ : A) ∈ S) (f : coordinateHopfAlgebra R n) :
    (generalLinearToPoint (R := R) n g).ofConv f ∈ S := by
  obtain ⟨h, rfl⟩ :=
    (Matrix.GeneralLinearGroup.mem_range_map_val_iff_inv_det_mem S g).mpr ⟨hg, hdet⟩
  rw [← toConv_comp_generalLinearToPoint_ofConv]
  exact ((generalLinearToPoint (R := R) n h).ofConv f).property

/-- The matrices over `B` that come from points of `GL_n` with values in `A`, along a map
`phi : A → B`, are the images of the matrices over `A` whose determinant is a unit of `A`. For the
valuation ring `O` of a local field `E` and `phi : O → E`, these are the matrices with integral
entries whose determinant is a unit of `O`. -/
theorem range_coe_pointsMulEquiv_mapValue (phi : A →ₐ[R] B) :
    Set.range (fun f : WithConv (coordinateHopfAlgebra R n →ₐ[R] A) ↦
        (pointsMulEquiv n (AlgHom.mapValue phi f) : Matrix (Fin n) (Fin n) B)) =
      {M | ∃ N : Matrix (Fin n) (Fin n) A, IsUnit N.det ∧ N.map phi = M} := by
  ext M
  simp only [pointsMulEquiv_mapValue, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨pointsMulEquiv n f, Matrix.isUnits_det_units _, rfl⟩
  · rintro ⟨N, hN, rfl⟩
    obtain ⟨u, rfl⟩ := (Matrix.isUnit_iff_isUnit_det N).2 hN
    exact ⟨(pointsMulEquiv n).symm u, by simp [Matrix.GeneralLinearGroup.map]⟩

/-- Along an injective map `phi : A → B`, the diagonal matrix with entries `phi (d i)` comes from a
point of `GL_n` with values in `A` exactly when every `d i` is a unit of `A`. For the valuation
ring `O` of a local field and a uniformizer `ϖ`, the matrix `diag(ϖ, 1)` has integral entries and
nonzero determinant, but does not come from a point of `GL_2` over `O`. -/
theorem diagonal_mem_range_coe_pointsMulEquiv_mapValue_iff {phi : A →ₐ[R] B}
    (hphi : Function.Injective phi) (d : Fin n → A) :
    Matrix.diagonal (fun i ↦ phi (d i)) ∈ Set.range
        (fun f : WithConv (coordinateHopfAlgebra R n →ₐ[R] A) ↦
          (pointsMulEquiv n (AlgHom.mapValue phi f) : Matrix (Fin n) (Fin n) B)) ↔
      ∀ i, IsUnit (d i) := by
  rw [range_coe_pointsMulEquiv_mapValue, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨N, hN, hNd⟩
    have : N = Matrix.diagonal d := by
      ext i j
      apply hphi
      simpa [Matrix.diagonal_apply, apply_ite phi] using congrFun (congrFun hNd i) j
    simpa [this] using hN
  · intro hd
    exact ⟨Matrix.diagonal d, by simpa using hd, by simp [Matrix.diagonal_map]⟩

end Naturality

section Functor

/-- The equivalence of points and invertible matrices is natural for the maps of the functor of
points. -/
theorem pointsMulEquiv_pointsFunctor_map {A B : CommAlgCat.{w} R} (phi : A ⟶ B)
    (f : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) :
    pointsMulEquiv n ((HopfAlgebra.pointsFunctor (H := coordinateHopfAlgebra R n)).map phi f) =
      Matrix.GeneralLinearGroup.map (phi.hom : A →+* B) (pointsMulEquiv n f) := by
  rw [HopfAlgebra.pointsFunctor_map_eq_mapValue, pointsMulEquiv_mapValue]

/-- The inverse equivalence is natural for the maps of the functor of points. -/
theorem pointsFunctor_map_pointsMulEquiv_symm {A B : CommAlgCat.{w} R} (phi : A ⟶ B)
    (g : Matrix.GeneralLinearGroup (Fin n) A) :
    (HopfAlgebra.pointsFunctor (H := coordinateHopfAlgebra R n)).map phi
        ((pointsMulEquiv n).symm g) =
      (pointsMulEquiv n).symm (Matrix.GeneralLinearGroup.map (phi.hom : A →+* B) g) := by
  rw [HopfAlgebra.pointsFunctor_map_eq_mapValue, mapValue_pointsMulEquiv_symm_apply]

/-- The group-valued functor sending a commutative `R`-algebra to its general linear group, before
the universe lift used by `generalLinearFunctor`. -/
private abbrev generalLinearFunctorUnlifted :
    CommAlgCat.{w} R ⥤ GrpCat.{w} where
  obj A := GrpCat.of (Matrix.GeneralLinearGroup (Fin n) (A : Type w))
  map phi := GrpCat.ofHom (Matrix.GeneralLinearGroup.map phi.hom.toRingHom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The group-valued functor sending a commutative `R`-algebra to its general linear group and
a value-algebra morphism to entrywise application. Its values are universe-lifted so that its
codomain agrees with the generic Hopf-algebra points functor. -/
def generalLinearFunctor :
    CommAlgCat.{w} R ⥤ GrpCat.{max u w} :=
  generalLinearFunctorUnlifted (R := R) n ⋙ GrpCat.uliftFunctor.{u, w}

/-- The object part of `generalLinearFunctor` is the universe lift of the ordinary general
linear group. -/
theorem generalLinearFunctor_obj (A : CommAlgCat.{w} R) :
    (generalLinearFunctor (R := R) n).obj A =
      GrpCat.of (ULift.{u, w} (Matrix.GeneralLinearGroup (Fin n) A)) :=
  (rfl)

/-- The morphism part of `generalLinearFunctor` applies the value-algebra map entrywise. The
equality transports along `generalLinearFunctor_obj` because the functor's implementation is
opaque. -/
theorem generalLinearFunctor_map {A B : CommAlgCat.{w} R} (phi : A ⟶ B) :
    (generalLinearFunctor (R := R) n).map phi =
      eqToHom (generalLinearFunctor_obj (R := R) n A) ≫
        GrpCat.ofHom
          (MulEquiv.ulift.symm.toMonoidHom.comp
            ((Matrix.GeneralLinearGroup.map phi.hom.toRingHom).comp
              MulEquiv.ulift.toMonoidHom)) ≫
        eqToHom (generalLinearFunctor_obj (R := R) n B).symm :=
  (rfl)

/-- Entrywise computation of the value-algebra map on the general linear functor. -/
-- Not `@[simp]`: `simp` never matches the `eqToHom` applied to an element; use `rw`.
theorem generalLinearFunctor_map_apply_apply {A B : CommAlgCat.{w} R} (phi : A ⟶ B)
    (g : ULift.{u, w} (Matrix.GeneralLinearGroup (Fin n) A)) (i j : Fin n) :
    (eqToHom (generalLinearFunctor_obj (R := R) n B)
      ((generalLinearFunctor (R := R) n).map phi
        (eqToHom (generalLinearFunctor_obj (R := R) n A).symm g))).down i j =
      phi.hom (g.down.val i j) :=
  (rfl)

/-- The convolution-points functor of the general linear coordinate Hopf algebra is naturally
isomorphic to the ordinary general linear group functor. -/
noncomputable def pointsNatIso :
    HopfAlgebra.pointsFunctor (R := R) (H := coordinateHopfAlgebra R n) ≅
      generalLinearFunctor (R := R) n :=
  NatIso.ofComponents
    (fun A ↦ ((pointsMulEquiv (R := R) (A := A) n).trans
      MulEquiv.ulift.symm).toGrpIso)
    (by
      intro A B phi
      ext f
      apply ULift.ext
      exact pointsMulEquiv_mapValue n phi.hom f)

/-- After transport along `generalLinearFunctor_obj`, the forward component of `pointsNatIso` is
the pointwise general-linear equivalence. -/
-- Not `@[simp]`: `simp` never matches the `eqToHom` applied to an element; use `rw`.
theorem pointsNatIso_hom_app_apply (A : CommAlgCat.{w} R)
    (f : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n) A) :
    (eqToHom (generalLinearFunctor_obj (R := R) n A)
      ((pointsNatIso (R := R) n).hom.app A f)).down = pointsMulEquiv n f :=
  (rfl)

/-- After transport back along `generalLinearFunctor_obj`, the inverse component of `pointsNatIso`
is evaluation at an invertible matrix. -/
-- Not `@[simp]`: `simp` never matches the `eqToHom` applied to an element; use `rw`.
theorem pointsNatIso_inv_app_apply (A : CommAlgCat.{w} R)
    (g : ULift.{u, w} (Matrix.GeneralLinearGroup (Fin n) A)) :
    (pointsNatIso (R := R) n).inv.app A
        (eqToHom (generalLinearFunctor_obj (R := R) n A).symm g) =
      (pointsMulEquiv (R := R) n).symm g.down :=
  (rfl)

end Functor

section ToPoints

open scoped MatrixGroups

variable {n : ℕ} {Γ : Type*} [Monoid Γ] {A B : Type w} [CommRing A] [Algebra R A] [CommRing B]
  [Algebra R B]

variable (R) in
/-- A homomorphism to `GL_n(A)`, read as a homomorphism to the `A`-points of the coordinate Hopf
algebra over `R`. -/
noncomputable def toPoints (ρ : Γ →* GL (Fin n) A) :
    Γ →* (HopfAlgebra.pointsFunctor (R := R) (H := coordinateHopfAlgebra R n)).obj (.of R A) :=
  (pointsMulEquiv n).symm.toMonoidHom.comp ρ

/-- The value of `toPoints R ρ` at `γ` is the point of the matrix `ρ γ`. -/
@[simp]
theorem toPoints_apply (ρ : Γ →* GL (Fin n) A) (γ : Γ) :
    toPoints R ρ γ = (pointsMulEquiv n).symm (ρ γ) :=
  (rfl)

/-- `toPoints` is natural in the monoid. -/
theorem toPoints_comp {Δ : Type*} [Monoid Δ] (ρ : Γ →* GL (Fin n) A) (g : Δ →* Γ) :
    toPoints R (ρ.comp g) = (toPoints R ρ).comp g :=
  MonoidHom.ext fun δ ↦ (toPoints_apply (ρ.comp g) δ).trans (toPoints_apply ρ (g δ)).symm

/-- `toPoints` commutes with the conjugation by a point of `GL_n(A)`. -/
theorem toPoints_conj_comp (g : GL (Fin n) A) (ρ : Γ →* GL (Fin n) A) :
    toPoints R ((MulAut.conj g : GL (Fin n) A →* GL (Fin n) A).comp ρ) =
      (MulAut.conj (toPoints R (.id _) g)).toMonoidHom.comp (toPoints R ρ) := by
  let T := toPoints R (.id (GL (Fin n) A))
  have hT (τ : Γ →* GL (Fin n) A) (γ : Γ) : toPoints R τ γ = T (τ γ) := by
    rw [toPoints_apply, toPoints_apply, MonoidHom.id_apply]
  have h (x : GL (Fin n) A) : T (g * x * g⁻¹) = T g * T x * (T g)⁻¹ := by
    rw [map_mul, map_mul, map_inv]
  refine MonoidHom.ext fun γ ↦ ?_
  rw [hT, MonoidHom.comp_apply, MonoidHom.coe_ofClass, MulAut.conj_apply, h, ← hT]
  exact (MulAut.conj_apply _ _).symm

/-- `toPoints` is natural in the coefficient algebra. -/
theorem toPoints_map_comp (f : A →ₐ[R] B) (ρ : Γ →* GL (Fin n) A) :
    toPoints R ((Matrix.GeneralLinearGroup.map (f : A →+* B)).comp ρ) =
      ((HopfAlgebra.pointsFunctor (H := coordinateHopfAlgebra R n)).map
        (CommAlgCat.ofHom f)).hom.comp (toPoints R ρ) := by
  refine MonoidHom.ext fun γ ↦ ?_
  rw [toPoints_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, toPoints_apply]
  exact (pointsFunctor_map_pointsMulEquiv_symm n (CommAlgCat.ofHom f) (ρ γ)).symm

end ToPoints

end GeneralLinear

end TauCeti
