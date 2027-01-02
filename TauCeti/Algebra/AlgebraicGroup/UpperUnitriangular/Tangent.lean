/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Tangent
public import TauCeti.Algebra.AlgebraicGroup.UpperUnitriangular.Scheme
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.DualNumber

/-!
# The tangent space of the upper-unitriangular group

The coordinate ring of the upper-unitriangular group `U_m` is the polynomial ring on the entries
strictly above the diagonal, and the identity is the origin of these coordinates. A tangent
vector at the identity, with values in a commutative algebra `A`, is therefore determined by its
values on the coordinates, and every family of values occurs: the tangent space is the space of
strictly upper-triangular matrices with entries in `A`, here indexed by the pairs `i < j`.

A tangent vector acts on a polynomial through the homogeneous component of degree one of the
polynomial, evaluated at the coordinates of the vector. This is the formula that turns the
tangent space of a closed subscheme through the identity into the common zero locus of the linear
parts of its equations.

## Main declarations

* `TauCeti.UpperUnitriangular.tangentCoordinates`: the values of a tangent vector on the
  coordinates of `U_m`.
* `TauCeti.UpperUnitriangular.algEquivSelf_apply_eq_aeval_tangentCoordinates`: a tangent vector
  sends a polynomial to the value of its linear part at the coordinates of the vector.
* `TauCeti.UpperUnitriangular.tangentCoordinatesEquiv`: the tangent space of `U_m` is the space of
  families indexed by the pairs `i < j`.
* `TauCeti.UpperUnitriangular.tangentMatrix_derivationComp_coordinateMap`: the differential of
  the inclusion `Uₙ → GLₙ` sends a tangent vector to the strictly upper-triangular matrix of its
  coordinates.
* `TauCeti.UpperUnitriangular.leftInvariantDerivation_X`: the left-invariant vector field of a
  tangent vector is right multiplication of the generic matrix by the matrix of its coordinates.
* `TauCeti.UpperUnitriangular.instModuleProjectiveCotangentSpaceCoordinateHopfAlgebra`: the
  cotangent space of `U_m` at the identity is projective.

## References

* J. S. Milne, *Algebraic Groups* (2017), §10.b.
-/

public section

namespace TauCeti.UpperUnitriangular

open _root_.TrivSqZeroExt WithConv

universe u v w

variable (R : Type u) [CommRing R] (m : Type v) [Fintype m] [LinearOrder m]
variable {A : Type w} [CommRing A] [Algebra R A]

/-- The coordinates of a tangent vector to `U_m` at the identity: its values on the polynomial
coordinates, one for each pair `i < j`. -/
noncomputable def tangentCoordinates :
    Derivation R (coordinateHopfAlgebra R m)
        (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R m) A) →ₗ[A] Index m → A where
  toFun d ij := Bialgebra.CounitAlgebra.algEquivSelf R (coordinateHopfAlgebra R m) A
    (d (coordinateHopfAlgebraAlgEquiv R m (MvPolynomial.X ij)))
  map_add' d e := by
    ext ij
    exact map_add (Bialgebra.CounitAlgebra.algEquivSelf R (coordinateHopfAlgebra R m) A) _ _
  map_smul' b d := by
    ext ij
    exact algEquivSelf_derivation_smul_apply b d _

variable {R m} in
/-- A coordinate of a tangent vector to `U_m` is its value on the corresponding polynomial
coordinate. -/
theorem tangentCoordinates_apply
    (d : Derivation R (coordinateHopfAlgebra R m)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R m) A)) (ij : Index m) :
    tangentCoordinates R m d ij =
      Bialgebra.CounitAlgebra.algEquivSelf R (coordinateHopfAlgebra R m) A
        (d (coordinateHopfAlgebraAlgEquiv R m (MvPolynomial.X ij))) :=
  (rfl)

variable {R m} in
/-- **A tangent vector to `U_m` at the identity sees only the linear part of a polynomial**: its
value on a polynomial in the coordinates is the value of the homogeneous component of degree one
at the coordinates of the tangent vector. -/
theorem algEquivSelf_apply_eq_aeval_tangentCoordinates
    (d : Derivation R (coordinateHopfAlgebra R m)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R m) A)) (f : CoordinateRing R m) :
    Bialgebra.CounitAlgebra.algEquivSelf R (coordinateHopfAlgebra R m) A
        (d (coordinateHopfAlgebraAlgEquiv R m f)) =
      MvPolynomial.aeval (tangentCoordinates R m d) (MvPolynomial.homogeneousComponent 1 f) := by
  -- The dual-number point of `d` is evaluation at the infinitesimal point of its coordinates.
  have hpoint : ((derivationMulEquivTangentKer R (coordinateHopfAlgebra R m) A
        (.ofAdd d)).val.ofConv.comp (coordinateHopfAlgebraAlgEquiv R m).toAlgHom) =
      MvPolynomial.aeval fun ij ↦
        inr (d (coordinateHopfAlgebraAlgEquiv R m (MvPolynomial.X ij))) := by
    refine MvPolynomial.algHom_ext fun ij ↦ TrivSqZeroExt.ext ?_ ?_
    · rw [MvPolynomial.aeval_X, fst_inr, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
        derivationMulEquivTangentKer_apply_fst, Bialgebra.CounitAlgebra.algebraMap_apply,
        coordinateHopfAlgebra_counit_X]
      exact map_zero _
    · rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, derivationMulEquivTangentKer_apply_snd,
        toAdd_ofAdd, MvPolynomial.aeval_X, snd_inr]
  have hsnd := congrArg (fun ψ ↦ snd (ψ f)) hpoint
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, derivationMulEquivTangentKer_apply_snd,
    toAdd_ofAdd, MvPolynomial.aeval_inr, snd_add, snd_inl, snd_inr, zero_add] at hsnd
  rw [hsnd]
  exact MvPolynomial.comp_aeval_apply _
    (Bialgebra.CounitAlgebra.algEquivSelf R (coordinateHopfAlgebra R m) A).toAlgHom _

private theorem tangentCoordinates_bijective :
    Function.Bijective (tangentCoordinates R m (A := A)) := by
  refine ⟨fun d e hde ↦ Derivation.ext fun x ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨f, rfl⟩ := (coordinateHopfAlgebraAlgEquiv R m).surjective x
    apply (Bialgebra.CounitAlgebra.algEquivSelf R (coordinateHopfAlgebra R m) A).injective
    rw [algEquivSelf_apply_eq_aeval_tangentCoordinates,
      algEquivSelf_apply_eq_aeval_tangentCoordinates, hde]
  · -- The tangent vector is the infinitesimal part of the dual-number point `ε x`.
    let ψ : WithConv (coordinateHopfAlgebra R m →ₐ[R]
        DualNumber (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R m) A)) :=
      toConv ((MvPolynomial.aeval fun ij ↦ inr
        ((Bialgebra.CounitAlgebra.algEquivSelf R (coordinateHopfAlgebra R m) A).symm
          (x ij))).comp (coordinateHopfAlgebraAlgEquiv R m).symm.toAlgHom)
    have hψ : ψ ∈ tangentKer R (coordinateHopfAlgebra R m) A := by
      rw [mem_tangentKer_iff]
      apply coordinateHopfAlgebra_algHom_ext R m
      intro ij
      rw [AlgHom.comp_apply, ofConv_toConv, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
        AlgEquiv.symm_apply_apply, MvPolynomial.aeval_X, fstHom_apply, fst_inr,
        IsScalarTower.coe_toAlgHom', Bialgebra.CounitAlgebra.algebraMap_apply,
        coordinateHopfAlgebra_counit_X]
      exact (map_zero _).symm
    refine ⟨((derivationMulEquivTangentKer R (coordinateHopfAlgebra R m) A).symm
      ⟨ψ, hψ⟩).toAdd, funext fun ij ↦ ?_⟩
    rw [tangentCoordinates_apply, derivationMulEquivTangentKer_symm_apply, ofConv_toConv,
      AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.symm_apply_apply,
      MvPolynomial.aeval_X, snd_inr, AlgEquiv.apply_symm_apply]

/-- The tangent space of `U_m` at the identity, with values in a commutative algebra `A`, is the
space of families of elements of `A` indexed by the pairs `i < j`: the strictly upper-triangular
matrices. -/
noncomputable def tangentCoordinatesEquiv :
    Derivation R (coordinateHopfAlgebra R m)
        (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R m) A) ≃ₗ[A] (Index m → A) :=
  LinearEquiv.ofBijective (tangentCoordinates R m) (tangentCoordinates_bijective R m)

variable {R m} in
/-- The forward map of `tangentCoordinatesEquiv` reads off the coordinates of a tangent vector. -/
@[simp]
theorem tangentCoordinatesEquiv_apply
    (d : Derivation R (coordinateHopfAlgebra R m)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R m) A)) :
    tangentCoordinatesEquiv R m d = tangentCoordinates R m d := by
  rw [tangentCoordinatesEquiv, LinearEquiv.ofBijective_apply]

/-- The coordinates of the tangent vector to `U_m` with prescribed coordinates. -/
@[simp]
theorem tangentCoordinates_tangentCoordinatesEquiv_symm (x : Index m → A) :
    tangentCoordinates R m ((tangentCoordinatesEquiv R m).symm x) = x := by
  rw [← tangentCoordinatesEquiv_apply, LinearEquiv.apply_symm_apply]

variable {R m} in
/-- The value of a tangent vector to `U_m` on an entry of the generic matrix is its coordinate
above the diagonal, and zero elsewhere. -/
theorem algEquivSelf_apply_genericMatrix
    (d : Derivation R (coordinateHopfAlgebra R m)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R m) A)) (i j : m) :
    Bialgebra.CounitAlgebra.algEquivSelf R (coordinateHopfAlgebra R m) A
        (d (coordinateHopfAlgebraAlgEquiv R m (genericMatrix R m i j))) =
      if h : i < j then tangentCoordinates R m d ⟨(i, j), h⟩ else 0 := by
  split_ifs with h
  · rw [genericMatrix_apply_of_lt R m h, tangentCoordinates_apply]
  · rcases (not_lt.mp h).eq_or_lt with rfl | hji
    · rw [genericMatrix_apply_diag, map_one, Derivation.map_one_eq_zero, map_zero]
    · rw [genericMatrix_apply_eq_zero_of_gt R m hji, map_zero, map_zero, map_zero]

variable {R m} in
/-- **The left-invariant vector field of a tangent vector to `U_m` is right multiplication by its
matrix** on the generic matrix `x`: `D x_ij = ∑_{k < j} x_ik d_kj`, where `d_kj` are the coordinates
of the tangent vector. -/
theorem leftInvariantDerivation_X
    (d : Derivation R (coordinateHopfAlgebra R m)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R m) R)) (ij : Index m) :
    Bialgebra.leftInvariantDerivation d
        (coordinateHopfAlgebraAlgEquiv R m (MvPolynomial.X ij)) =
      ∑ k, (if h : k < ij.val.2 then tangentCoordinates R m d ⟨(k, ij.val.2), h⟩ else 0) •
        coordinateHopfAlgebraAlgEquiv R m (genericMatrix R m ij.val.1 k) := by
  simp only [Bialgebra.leftInvariantDerivation_apply, coordinateHopfAlgebra_comul_X, map_sum,
    LinearMap.tensorComponent_tmul, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    Derivation.coeFn_coe, algEquivSelf_apply_genericMatrix]

/-- The cotangent space of `U_m` at the identity is projective, because its coordinate ring is a
polynomial ring. -/
instance instModuleProjectiveCotangentSpaceCoordinateHopfAlgebra :
    Module.Projective R (Bialgebra.CotangentSpace R (coordinateHopfAlgebra R m)) :=
  have : Algebra.FormallySmooth R (coordinateHopfAlgebra R m) :=
    .of_equiv (coordinateHopfAlgebraAlgEquiv R m)
  inferInstance

/-- **The differential of the inclusion `Uₙ → GLₙ` sends a tangent vector to the strictly
upper-triangular matrix of its coordinates.** -/
theorem tangentMatrix_derivationComp_coordinateMap (n : ℕ)
    (d : Derivation R (coordinateHopfAlgebra R (Fin n))
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R (Fin n)) A)) (i j : Fin n) :
    GeneralLinear.tangentMatrix n (derivationComp (B := A) (coordinateMap R n).hom d) i j =
      if h : i < j then tangentCoordinates R (Fin n) d ⟨(i, j), h⟩ else 0 := by
  rw [GeneralLinear.tangentMatrix_apply, algEquivSelf_derivationComp_apply, BialgHom.coe_toAlgHom,
    coordinateMap_genericMatrix_apply, algEquivSelf_apply_genericMatrix]

variable {R} in
/-- The differential of the inclusion `Uₙ → GLₙ` sends the tangent vector whose coordinates are
the entries of a strictly upper-triangular matrix to that matrix. -/
theorem tangentMatrix_derivationComp_coordinateMap_tangentCoordinatesEquiv_symm
    {n : ℕ} {M : Matrix (Fin n) (Fin n) A} (hM : M.IsUpperTriangular) (hdiag : ∀ i, M i i = 0) :
    GeneralLinear.tangentMatrix n (derivationComp (B := A) (coordinateMap R n).hom
      ((tangentCoordinatesEquiv R (Fin n)).symm fun ij ↦ M ij.val.1 ij.val.2)) = M := by
  ext i j
  rw [tangentMatrix_derivationComp_coordinateMap, tangentCoordinates_tangentCoordinatesEquiv_symm]
  split_ifs with h
  · rfl
  · rcases (not_lt.mp h).eq_or_lt with rfl | hji
    · exact (hdiag j).symm
    · exact (hM hji).symm

end TauCeti.UpperUnitriangular
