/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.InnerConjugation
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Equalizer
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Equalizer

/-!
# Conjugation of `GLₙ` by a constant matrix, in coordinates

An invertible matrix `P` over the base ring `R` is an `R`-valued point of `GLₙ`, so inner
conjugation by it is an automorphism of the affine group scheme `GLₙ` over `R`, and hence an
automorphism of the coordinate Hopf algebra `O(GLₙ/R)`. This file names that coordinate
automorphism and records what it does on algebra-valued points: precomposing a point with it
conjugates the corresponding invertible matrix by the image of `P`,

```text
g ↦ P g P⁻¹.
```

This is the form in which a comparison of two closed subgroup schemes of `GLₙ` related by a
change of basis is stated: a Hopf ideal is carried to another one exactly when the coordinate
automorphism carries it there, and on points that is conjugation by the change-of-basis matrix.

## Main declarations

* `TauCeti.GeneralLinear.conjCoordinateIso`: the coordinate Hopf-algebra automorphism of `GLₙ`
  induced by conjugation by a constant invertible matrix.

## Main results

* `TauCeti.GeneralLinear.conjCoordinateIso_hom_toAlgHom`: the coordinate automorphism is the
  point-conjugation algebra map at the point of `P`.
* `TauCeti.GeneralLinear.comapOfSurjective_conjCoordinateIso_eq_conjugate`: pulling a Hopf ideal
  back along the coordinate automorphism is conjugating it by the point of `P`.
* `TauCeti.GeneralLinear.conjCoordinateIso_eq_innerConjugationIso`: the coordinate automorphism
  is inner conjugation by the rational point of `P`.
* `TauCeti.GeneralLinear.pointsMulEquiv_extendPoint_symm`: the point of `P`, extended to an algebra,
  has the base-changed matrix.
* `TauCeti.GeneralLinear.pointsMulEquiv_mapPointsFunctor_conjCoordinateIso` and
  `TauCeti.GeneralLinear.pointsMulEquiv_toConv_comp_conjCoordinateIso`: on algebra-valued points
  the coordinate automorphism is conjugation by the base-changed matrix.
* `TauCeti.GeneralLinear.pointsMulEquiv_toConv_comp_pointConjugationAlgHom`: on algebra-valued
  points, `HopfAlgebra.pointConjugationAlgHom` at the point of `P` is likewise conjugation by the
  base-changed matrix.
* `TauCeti.GeneralLinear.map_genericMatrix_comp_pointConjugationAlgHom` and
  `TauCeti.GeneralLinear.map_genericMatrix_comp_conjCoordinateIso`: the same two statements for
  the image of the generic matrix.
* `TauCeti.GeneralLinear.conjCoordinateIso_inv`: conjugation by the inverse matrix is the inverse
  coordinate automorphism.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§3.5 and 10.20.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.GeneralLinear

universe u v

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The coordinate Hopf-algebra automorphism of `GLₙ` over `R` induced by conjugation by a
constant invertible matrix `P`. -/
noncomputable def conjCoordinateIso (P : Matrix.GeneralLinearGroup (Fin n) R) :
    coordinateHopfAlgebra R n ≅ coordinateHopfAlgebra R n :=
  (coordinateHopfAlgebra R n).innerConjugationIso
    ((pointsMulEquiv (R := R) (A := R) n).symm P)

/-- The coordinate algebra map of conjugation by `P` is the point-conjugation algebra map at the
`R`-valued point of `P`. -/
@[simp]
theorem conjCoordinateIso_hom_toAlgHom (P : Matrix.GeneralLinearGroup (Fin n) R) :
    (conjCoordinateIso P).hom.hom.toAlgHom =
      HopfAlgebra.pointConjugationAlgHom ((pointsMulEquiv (R := R) (A := R) n).symm P) := by
  rw [conjCoordinateIso, _root_.CommHopfAlgCat.innerConjugationIso_hom_toAlgHom]

/-- **Pulling back along conjugation by `P` is conjugating by the point of `P`.** The inverse
image of a Hopf ideal of `O(GLₙ)` under the coordinate automorphism of conjugation by `P` is its
conjugate `TauCeti.HopfIdeal.conjugate` by the `R`-valued point of `P`. -/
theorem comapOfSurjective_conjCoordinateIso_eq_conjugate (P : Matrix.GeneralLinearGroup (Fin n) R)
    (I : HopfIdeal R (coordinateHopfAlgebra R n)) :
    I.comapOfSurjective (conjCoordinateIso P).hom.hom
        (ConcreteCategory.bijective_of_isIso (conjCoordinateIso P).hom).2 =
      I.conjugate ((pointsMulEquiv (R := R) (A := R) n).symm P) := by
  ext x
  rw [HopfIdeal.mem_conjugate, HopfIdeal.mem_comapOfSurjective,
    ← conjCoordinateIso_hom_toAlgHom, BialgHom.coe_toAlgHom]

/-- The coordinate automorphism of conjugation by `P` is inner conjugation by the `R`-valued
point of `GLₙ` given by `P`. -/
theorem conjCoordinateIso_eq_innerConjugationIso (P : Matrix.GeneralLinearGroup (Fin n) R) :
    conjCoordinateIso P =
      (coordinateHopfAlgebra R n).innerConjugationIso
        ((pointsMulEquiv (R := R) (A := R) n).symm P) := by
  rw [conjCoordinateIso]

/-- The `R`-valued point underlying a constant matrix, extended to an `R`-algebra `A`, is the
image of that matrix over `A`. -/
theorem pointsMulEquiv_extendPoint_symm (P : Matrix.GeneralLinearGroup (Fin n) R)
    (A : CommAlgCat.{v} R) :
    pointsMulEquiv n
        (HopfAlgebra.extendPoint (coordinateHopfAlgebra R n) A
          ((pointsMulEquiv (R := R) (A := R) n).symm P)) =
      Matrix.GeneralLinearGroup.map (algebraMap R A) P := by
  rw [← HopfAlgebra.mapValue_extendPoint _ (A := CommAlgCat.of R R) (Algebra.ofId R A),
    HopfAlgebra.extendPoint_self, pointsMulEquiv_mapValue, MulEquiv.apply_symm_apply,
    Algebra.toRingHom_ofId]

/-- **On algebra-valued points, the coordinate automorphism of conjugation by `P` is conjugation
by the image of `P`.** -/
theorem pointsMulEquiv_mapPointsFunctor_conjCoordinateIso
    (P : Matrix.GeneralLinearGroup (Fin n) R) (A : CommAlgCat.{v} R)
    (f : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n) A) :
    pointsMulEquiv n
        ((CommHopfAlgCat.Hom.mapPointsFunctor (conjCoordinateIso P).hom).app A f) =
      Matrix.GeneralLinearGroup.map (algebraMap R A) P * pointsMulEquiv n f *
        (Matrix.GeneralLinearGroup.map (algebraMap R A) P)⁻¹ := by
  rw [conjCoordinateIso, _root_.CommHopfAlgCat.mapPointsFunctor_innerConjugationIso_hom,
    HopfAlgebra.innerConjugationPointNatIso_hom_app_apply, map_mul, map_mul, map_inv,
    pointsMulEquiv_extendPoint_symm]

/-- **Precomposing a point with the coordinate automorphism of conjugation by `P` conjugates its
matrix by the image of `P`**, over a value ring in any universe. -/
theorem pointsMulEquiv_toConv_comp_conjCoordinateIso
    (P : Matrix.GeneralLinearGroup (Fin n) R) (A : Type v) [CommRing A] [Algebra R A]
    (f : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) :
    pointsMulEquiv n
        (toConv (f.ofConv.comp
          ((conjCoordinateIso P).hom.hom : coordinateHopfAlgebra R n →ₐ[R]
            coordinateHopfAlgebra R n))) =
      Matrix.GeneralLinearGroup.map (algebraMap R A) P * pointsMulEquiv n f *
        (Matrix.GeneralLinearGroup.map (algebraMap R A) P)⁻¹ := by
  simpa only [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] using
    pointsMulEquiv_mapPointsFunctor_conjCoordinateIso P (CommAlgCat.of R A) f

/-- **Precomposing a point with `HopfAlgebra.pointConjugationAlgHom` at the point of `P`
conjugates its matrix by the image of `P`**, over a value ring in any universe. -/
theorem pointsMulEquiv_toConv_comp_pointConjugationAlgHom
    (P : Matrix.GeneralLinearGroup (Fin n) R) (A : Type v) [CommRing A] [Algebra R A]
    (f : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) :
    pointsMulEquiv n
        (toConv (f.ofConv.comp (HopfAlgebra.pointConjugationAlgHom
          ((pointsMulEquiv (R := R) (A := R) n).symm P)))) =
      Matrix.GeneralLinearGroup.map (algebraMap R A) P * pointsMulEquiv n f *
        (Matrix.GeneralLinearGroup.map (algebraMap R A) P)⁻¹ := by
  rw [HopfAlgebra.comp_pointConjugationAlgHom, map_mul, map_mul, map_inv,
    pointsMulEquiv_mapValue, MulEquiv.apply_symm_apply, Algebra.toRingHom_ofId]

/-- **Point conjugation on the generic matrix.** An algebra map `φ` out of `O(GLₙ)`, precomposed
with `HopfAlgebra.pointConjugationAlgHom` at the point of `P`, sends the generic matrix to the
conjugate by the image of `P` of its image under `φ`. -/
theorem map_genericMatrix_comp_pointConjugationAlgHom
    (P : Matrix.GeneralLinearGroup (Fin n) R) {A : Type v} [CommRing A] [Algebra R A]
    (φ : coordinateHopfAlgebra R n →ₐ[R] A) :
    (genericMatrix R n).map (φ.comp (HopfAlgebra.pointConjugationAlgHom
        ((pointsMulEquiv (R := R) (A := R) n).symm P))) =
      (Matrix.GeneralLinearGroup.map (algebraMap R A) P).val * (genericMatrix R n).map φ *
        (Matrix.GeneralLinearGroup.map (algebraMap R A) P)⁻¹.val := by
  have h := congrArg Units.val (pointsMulEquiv_toConv_comp_pointConjugationAlgHom P A (toConv φ))
  rwa [pointsMulEquiv_apply, pointsMulEquiv_apply, Units.val_mul, Units.val_mul,
    ← map_genericMatrix_eq_coe_pointToGeneralLinear,
    ← map_genericMatrix_eq_coe_pointToGeneralLinear] at h

/-- **Conjugation by `P` on the generic matrix.** An algebra map `φ` out of `O(GLₙ)`, precomposed
with the coordinate automorphism of conjugation by `P`, sends the generic matrix to the conjugate
by the image of `P` of its image under `φ`. -/
theorem map_genericMatrix_comp_conjCoordinateIso
    (P : Matrix.GeneralLinearGroup (Fin n) R) {A : Type v} [CommRing A] [Algebra R A]
    (φ : coordinateHopfAlgebra R n →ₐ[R] A) :
    (genericMatrix R n).map (φ.comp ((conjCoordinateIso P).hom.hom :
        coordinateHopfAlgebra R n →ₐ[R] coordinateHopfAlgebra R n)) =
      (Matrix.GeneralLinearGroup.map (algebraMap R A) P).val * (genericMatrix R n).map φ *
        (Matrix.GeneralLinearGroup.map (algebraMap R A) P)⁻¹.val := by
  rw [← map_genericMatrix_comp_pointConjugationAlgHom, ← conjCoordinateIso_hom_toAlgHom]

/-- Conjugation by the inverse matrix is the inverse coordinate automorphism. -/
@[simp]
theorem conjCoordinateIso_inv (P : Matrix.GeneralLinearGroup (Fin n) R) :
    conjCoordinateIso P⁻¹ = (conjCoordinateIso P).symm := by
  rw [conjCoordinateIso, conjCoordinateIso, map_inv,
    _root_.CommHopfAlgCat.innerConjugationIso_inv_point]

-- Not `@[simp]`: `mem_hopfIdealPointsSubgroup_iff` already simplifies the left-hand side.
/-- A matrix `M : GLₙ(A)` lies in the subgroup cut out by the equalizer Hopf ideal of conjugation
by `P : GLₙ(R)` and the identity iff the base change of `P` centralizes `M`. -/
theorem mem_hopfIdealPointsSubgroup_equalizer_conjCoordinateIso_iff
    (P : Matrix.GeneralLinearGroup (Fin n) R) (A : Type v) [CommRing A] [Algebra R A]
    (M : Matrix.GeneralLinearGroup (Fin n) A) :
    M ∈ hopfIdealPointsSubgroup n (CommHopfAlgCat.equalizerHopfIdeal (conjCoordinateIso P).hom
          (CategoryStruct.id (coordinateHopfAlgebra R n))) A ↔
      Matrix.GeneralLinearGroup.map (algebraMap R A) P * M *
          (Matrix.GeneralLinearGroup.map (algebraMap R A) P)⁻¹ = M := by
  rw [mem_hopfIdealPointsSubgroup_iff,
    ← CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ (CommAlgCat.of R A),
    CommHopfAlgCat.mem_quotientPointsSubgroup_equalizerHopfIdeal_iff,
    ← (pointsMulEquiv (R := R) n).injective.eq_iff, BialgHom.mapDomain_apply,
    BialgHom.mapDomain_apply, pointsMulEquiv_toConv_comp_conjCoordinateIso,
    _root_.CommHopfAlgCat.hom_id, AlgHom.comp_id, WithConv.toConv_ofConv, MulEquiv.apply_symm_apply]

end TauCeti.GeneralLinear
