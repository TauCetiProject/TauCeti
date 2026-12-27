/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.OneParameter
public import TauCeti.Algebra.Lie.Pi.Basic
public import TauCeti.RingTheory.Nilpotent.Exp.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.Factor
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Unipotent.Exponential
import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Naturality
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.IteratedTensorProduct

/-!
# Finite products of general linear groups

Let `n i`, for `i : ι`, be a finite family of natural numbers and `R` a commutative ring. The
coordinate Hopf algebra of the affine group `∏ᵢ GLₙᵢ` is the tensor product of the coordinate Hopf
algebras of the factors. This file identifies its `R`-points with tuples of invertible matrices and
its Lie algebra with tuples of matrices. Conjugation and the exponential of a tuple of nilpotent
matrices are computed componentwise.

The coordinate algebra of `∏ᵢ GLₙᵢ` is also presented as a localized polynomial ring, by
`TauCeti.GeneralLinear.Product.CoordinateRing`. The tensor product is used here because it carries
the Hopf algebra structure.

## Main definitions

* `TauCeti.GeneralLinear.coordinateHopfAlgebraPi`: the coordinate Hopf algebra of `∏ᵢ GLₙᵢ`.
* `TauCeti.GeneralLinear.matrixTuplePoint`: the point of `∏ᵢ GLₙᵢ` given by invertible matrices.
* `TauCeti.GeneralLinear.matrixTupleTangent`: the tangent vector at the identity given by matrices.

## Main results

* `TauCeti.GeneralLinear.adDerivation_matrixTupleTangent`: conjugation is componentwise.
* `TauCeti.GeneralLinear.exists_iterate_leftInvariantDerivation_matrixTupleTangent_eq_zero`: the
  invariant vector field of a tuple of nilpotent matrices is locally nilpotent.
* `TauCeti.GeneralLinear.expPointAt_matrixTupleTangent`: the exponential is componentwise.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 10 and 14.
-/

public section

noncomputable section

namespace TauCeti.GeneralLinear

open _root_.CommHopfAlgCat WithConv

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type u} [CommRing R] {ι : Type*} [Finite ι] {n : ι → ℕ}

variable (R n) in
/-- The coordinate Hopf algebra of the product `∏ᵢ GLₙᵢ` of a finite family of general linear
groups: the tensor product of the coordinate Hopf algebras of the factors. -/
abbrev coordinateHopfAlgebraPi : CommHopfAlgCat.{u} R :=
  iteratedTensorProduct.{u, u} R fun i ↦ coordinateHopfAlgebra R (n i)

variable (R n) in
/-- The coordinate map of the projection `∏ᵢ GLₙᵢ → GLₙᵢ` to the factor `i`. -/
abbrev includeGLFactor (i : ι) : coordinateHopfAlgebra R (n i) ⟶ coordinateHopfAlgebraPi R n :=
  includeFactor.{u, u} R (fun i ↦ coordinateHopfAlgebra R (n i)) i

/-! ### Tuples of invertible matrices as points -/

/-- The point of `∏ᵢ GLₙᵢ` given by a tuple of invertible matrices. -/
def matrixTuplePoint :
    (∀ i, Matrix.GeneralLinearGroup (Fin (n i)) R) ≃*
      WithConv (coordinateHopfAlgebraPi R n →ₐ[R] R) :=
  (MulEquiv.piCongrRight fun i ↦ (pointsMulEquiv (R := R) (A := R) (n i)).symm).trans
    (iteratedTensorProductPointsMulEquiv.{u, u, u} R (CommAlgCat.of R R)
      fun i ↦ coordinateHopfAlgebra R (n i)).symm

/-- The image of the point of a tuple in the factor `GLₙᵢ` is the point of the matrix at `i`. -/
@[simp↓]
theorem mapDomain_includeFactor_matrixTuplePoint
    (g : ∀ i, Matrix.GeneralLinearGroup (Fin (n i)) R) (i : ι) :
    BialgHom.mapDomain (includeGLFactor R n i).hom
      (matrixTuplePoint g) = generalLinearToPoint (n i) (g i) :=
  (mapDomain_iteratedTensorProductPointsMulEquiv_symm R (CommAlgCat.of R R) _ _ i).trans
    (pointsMulEquiv_symm_apply _ _)

/-- A point of `∏ᵢ GLₙᵢ` is the point of a tuple `g` as soon as its image in each factor is the
point of `g i`. -/
theorem eq_matrixTuplePoint {p : WithConv (coordinateHopfAlgebraPi R n →ₐ[R] R)}
    {g : ∀ i, Matrix.GeneralLinearGroup (Fin (n i)) R}
    (h : ∀ i, BialgHom.mapDomain (includeGLFactor R n i).hom p =
      generalLinearToPoint (n i) (g i)) : p = matrixTuplePoint g := by
  refine WithConv.ofConv_injective (iteratedTensorProduct_algHom_ext fun i x ↦ ?_)
  have hx := congrArg (fun p ↦ p.ofConv x)
    ((h i).trans (mapDomain_includeFactor_matrixTuplePoint g i).symm)
  rwa [BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply] at hx

/-- The matrix at `i` of a point of `∏ᵢ GLₙᵢ` is the matrix of its image in the factor `GLₙᵢ`. -/
@[simp]
theorem matrixTuplePoint_symm_apply (p : WithConv (coordinateHopfAlgebraPi R n →ₐ[R] R)) (i : ι) :
    matrixTuplePoint.symm p i =
      pointToGeneralLinear (n i) (BialgHom.mapDomain (includeGLFactor R n i).hom p) := by
  obtain ⟨g, rfl⟩ := matrixTuplePoint.surjective p
  rw [MulEquiv.symm_apply_apply, mapDomain_includeFactor_matrixTuplePoint,
    pointToGeneralLinear_generalLinearToPoint]

/-! ### Tuples of matrices as tangent vectors -/

/-- The tangent vector to `∏ᵢ GLₙᵢ` at the identity given by a tuple of matrices, as an isomorphism
of Lie algebras. -/
def matrixTupleTangent :
    (∀ i, Matrix (Fin (n i)) (Fin (n i)) R) ≃ₗ⁅R⁆
      Derivation R (coordinateHopfAlgebraPi R n)
        (Bialgebra.CounitAlgebra R (coordinateHopfAlgebraPi R n) R) :=
  LieEquiv.trans
    { LinearEquiv.piCongrRight fun i ↦
        (tangentLieEquivMatrix (R := R) (B := R) (n i)).symm.toLinearEquiv with
      map_lie' := funext fun i ↦
        LieEquiv.map_lie (tangentLieEquivMatrix (R := R) (B := R) (n i)).symm _ _ }
    (derivationPiLieEquiv.{u, u} R (fun i ↦ coordinateHopfAlgebra R (n i)) R).symm

/-- The image of the tangent vector of a tuple in the Lie algebra of the factor `GLₙᵢ` is the
tangent vector of the matrix at `i`. -/
@[simp]
theorem derivationComp_includeFactor_matrixTupleTangent
    (X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R) (i : ι) :
    derivationComp (includeGLFactor R n i).hom
      (matrixTupleTangent X) = (tangentLieEquivMatrix (R := R) (B := R) (n i)).symm (X i) :=
  derivationComp_includeFactor_derivationPiLieEquiv_symm R _ R _ i

/-- The components of the tangent vector of a tuple have the given matrices. -/
theorem tangentMatrix_derivationComp_includeFactor_matrixTupleTangent
    (X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R) (i : ι) :
    tangentMatrix (n i) (derivationComp
      (includeGLFactor R n i).hom (matrixTupleTangent X)) =
        X i := by
  rw [derivationComp_includeFactor_matrixTupleTangent, ← tangentLieEquivMatrix_apply,
    LieEquiv.apply_symm_apply]

/-- A tangent vector to `∏ᵢ GLₙᵢ` is the one of a tuple `X` as soon as its components have the
matrices `X i`. -/
theorem eq_matrixTupleTangent
    {d : Derivation R (coordinateHopfAlgebraPi R n)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebraPi R n) R)}
    {X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R}
    (h : ∀ i, tangentMatrix (n i) (derivationComp
      (includeGLFactor R n i).hom d) = X i) :
    d = matrixTupleTangent X :=
  derivation_ext_of_includeFactor fun i ↦ by
    rw [derivationComp_includeFactor_matrixTupleTangent, ← h i, ← tangentLieEquivMatrix_apply,
      LieEquiv.symm_apply_apply]

/-- The matrix at `i` of a tangent vector to `∏ᵢ GLₙᵢ` is the matrix of its image in the Lie algebra
of the factor `GLₙᵢ`. -/
@[simp]
theorem matrixTupleTangent_symm_apply
    (d : Derivation R (coordinateHopfAlgebraPi R n)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebraPi R n) R)) (i : ι) :
    matrixTupleTangent.symm d i =
      tangentMatrix (n i) (derivationComp (includeGLFactor R n i).hom d) := by
  rw [← tangentMatrix_derivationComp_includeFactor_matrixTupleTangent (matrixTupleTangent.symm d) i,
    LieEquiv.apply_symm_apply]

/-- Conjugation by the point of a tuple `g` is componentwise conjugation by the matrices `g i`. -/
theorem adDerivation_matrixTupleTangent (g : ∀ i, Matrix.GeneralLinearGroup (Fin (n i)) R)
    (X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R) :
    Derivation.adDerivation R ((Bialgebra.CounitAlgebra.pointsMulEquiv R
        (coordinateHopfAlgebraPi R n) R).symm (matrixTuplePoint g)) (matrixTupleTangent X) =
      matrixTupleTangent fun i ↦ (g i : Matrix (Fin (n i)) (Fin (n i)) R) * X i *
        (((g i)⁻¹ : Matrix.GeneralLinearGroup (Fin (n i)) R) :
          Matrix (Fin (n i)) (Fin (n i)) R) := by
  refine eq_matrixTupleTangent fun i ↦ ?_
  have hg : counitPointsMulEquiv (n i) (BialgHom.mapDomain
      (A := Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R (n i)) R)
      (includeGLFactor R n i).hom
      ((Bialgebra.CounitAlgebra.pointsMulEquiv R (coordinateHopfAlgebraPi R n) R).symm
        (matrixTuplePoint g))) = g i := by
    ext j k
    rw [counitPointsMulEquiv_eq_pointsMulEquiv,
      ← Bialgebra.CounitAlgebra.pointsMulEquiv_eq_mapValue,
      Bialgebra.CounitAlgebra.pointsMulEquiv_mapDomain, MulEquiv.apply_symm_apply,
      mapDomain_includeFactor_matrixTuplePoint, ← pointsMulEquiv_symm_apply,
      MulEquiv.apply_symm_apply]
  rw [derivationComp_adDerivation, tangentMatrix_adDerivation, hg,
    tangentMatrix_derivationComp_includeFactor_matrixTupleTangent]

/-- The invariant vector field of a tuple of nilpotent matrices is locally nilpotent. -/
theorem exists_iterate_leftInvariantDerivation_matrixTupleTangent_eq_zero
    {X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R} (hX : ∀ i, IsNilpotent (X i))
    (x : coordinateHopfAlgebraPi R n) :
    ∃ m, (Bialgebra.leftInvariantDerivation (matrixTupleTangent X))^[m] x = 0 :=
  exists_iterate_leftInvariantDerivation_eq_zero_iff_forall.2 (fun i ↦
    exists_iterate_leftInvariantDerivation_eq_zero (n i) _ (by
      rw [tangentMatrix_derivationComp_includeFactor_matrixTupleTangent]
      exact hX i)) x

/-- **The exponential of a tuple of nilpotent matrices is componentwise.** -/
theorem expPointAt_matrixTupleTangent [Algebra ℚ R] [Algebra ℚ (coordinateHopfAlgebraPi R n)]
    {X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R} (hX : ∀ i, IsNilpotent (X i)) (t : R) :
    Bialgebra.expPointAt (matrixTupleTangent X)
        (exists_iterate_leftInvariantDerivation_matrixTupleTangent_eq_zero hX) t =
      matrixTuplePoint fun i ↦ expSMulHom R (hX i) (Multiplicative.ofAdd t) := by
  refine eq_matrixTuplePoint fun i ↦ ?_
  let : Algebra ℚ (coordinateHopfAlgebra R (n i)) := Algebra.compHom _ (algebraMap ℚ R)
  have hXi := tangentMatrix_derivationComp_includeFactor_matrixTupleTangent X i
  have hN : IsNilpotent (tangentMatrix (n i) (derivationComp
      (includeGLFactor R n i).hom (matrixTupleTangent X))) :=
    hXi ▸ hX i
  rw [BialgHom.mapDomain_expPointAt _ _ _
    (exists_iterate_leftInvariantDerivation_eq_zero (n i) _ hN)]
  apply (pointsMulEquiv (R := R) (n i)).injective
  rw [pointsMulEquiv_expPointAt (n i) _ _ hN t, ← pointsMulEquiv_symm_apply,
    MulEquiv.apply_symm_apply]
  refine Units.ext ?_
  rw [coe_expSMulHom, coe_expSMulHom, Algebra.algebraMap_self, RingHom.mapMatrix_id,
    RingHom.id_apply, hXi]

end TauCeti.GeneralLinear
