/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.InverseTranspose
import TauCeti.Algebra.HopfAlgebra.Antipode

/-!
# The transpose anti-involution of the general linear group scheme

Transposition `τ(g) = gᵀ` is an anti-automorphism of `GLₙ(A)` for every commutative algebra `A`
over the base ring `R`, natural in `A`, so it is an anti-automorphism of the affine group scheme
`GLₙ` over `R`. This file names its coordinate map, an `R`-algebra automorphism of `O(GLₙ)`, and
proves the properties that make `τ` the anti-involution of `GLₙ` attached to its standard pinning:

* `τ` reverses multiplication and squares to the identity;
* `τ` fixes the diagonal torus pointwise;
* `τ` exchanges the root subgroups of opposite roots, compatibly with their parameters:
  `τ(xᵢⱼ(a)) = xⱼᵢ(a)`.

The group automorphism `σ(g) = τ(g)⁻¹` is inverse transpose,
`TauCeti.GeneralLinear.inverseTransposeCoordinateIso`, and the coordinate map of `τ` is defined as
the coordinate map of `σ` composed with the antipode.

## Main declarations

* `TauCeti.GeneralLinear.transposeCoordinateAlgEquiv`: the coordinate algebra automorphism of
  `g ↦ gᵀ`.

## Main results

* `TauCeti.GeneralLinear.pointsMulEquiv_toConv_comp_transposeCoordinateAlgEquiv`: precomposing a
  point with it transposes the corresponding invertible matrix.
* `TauCeti.GeneralLinear.transposeCoordinateAlgEquiv_X`: it exchanges the generic entries `Xᵢⱼ`
  and `Xⱼᵢ`.
* `TauCeti.GeneralLinear.toConv_mul_comp_transposeCoordinateAlgEquiv`: transposition reverses
  the multiplication of points.
* `TauCeti.GeneralLinear.transposeCoordinateAlgEquiv_symm`: transposition is an involution.
* `TauCeti.GeneralLinear.diagonalTorusCoordinateMap_transposeCoordinateAlgEquiv`,
  `TauCeti.GeneralLinear.toConv_diagonalPoint_comp_transposeCoordinateAlgEquiv`: transposition
  fixes the diagonal torus, in coordinates and on points.
* `TauCeti.GeneralLinear.toConv_rootSubgroupPoints_comp_transposeCoordinateAlgEquiv`:
  transposition carries `xᵢⱼ(a)` to `xⱼᵢ(a)`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part II, §1.16, where
  the anti-automorphism `τ` of a split reductive group is introduced; for `GLₙ` with its standard
  pinning it is the transpose.
-/

public section

open CategoryTheory WithConv
open scoped Matrix

namespace TauCeti.GeneralLinear

universe u v

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The coordinate map of `g ↦ gᵀ` as an algebra morphism: the antipode followed by the
coordinate map of inverse transpose. -/
private noncomputable def transposeCoordinateAlgHom :
    coordinateHopfAlgebra R n →ₐ[R] coordinateHopfAlgebra R n :=
  ((inverseTransposeCoordinateIso R n).hom.hom :
      coordinateHopfAlgebra R n →ₐ[R] coordinateHopfAlgebra R n).comp
    (HopfAlgebra.antipodeAlgHom R (coordinateHopfAlgebra R n))

/-- Precomposing a point with `transposeCoordinateAlgHom` gives the inverse of its precomposition
with the coordinate map of inverse transpose. -/
private theorem toConv_comp_transposeCoordinateAlgHom_eq_inv {A : Type v} [CommSemiring A]
    [Algebra R A] (f : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) :
    toConv (f.ofConv.comp (transposeCoordinateAlgHom R n)) =
      (toConv (f.ofConv.comp ((inverseTransposeCoordinateIso R n).hom.hom :
        coordinateHopfAlgebra R n →ₐ[R] coordinateHopfAlgebra R n)))⁻¹ := by
  refine WithConv.ofConv_injective (AlgHom.ext fun a ↦ ?_)
  simp [transposeCoordinateAlgHom]

/-- Precomposing a point with `transposeCoordinateAlgHom` transposes its matrix. -/
private theorem pointsMulEquiv_toConv_comp_transposeCoordinateAlgHom (A : Type v) [CommRing A]
    [Algebra R A] (f : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) :
    pointsMulEquiv n (toConv (f.ofConv.comp (transposeCoordinateAlgHom R n))) =
      (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n) (pointsMulEquiv n f)).unop := by
  rw [toConv_comp_transposeCoordinateAlgHom_eq_inv, map_inv,
    pointsMulEquiv_toConv_comp_inverseTransposeCoordinateIso,
    Matrix.GeneralLinearGroup.unop_transposeMulEquiv_eq_inverseTranspose_inv, map_inv]

/-- `transposeCoordinateAlgHom` transposes the generic matrix. -/
private theorem map_transposeCoordinateAlgHom_genericMatrix :
    (genericMatrix R n).map (transposeCoordinateAlgHom R n) = (genericMatrix R n)ᵀ := by
  -- Evaluate the formula on points at the universal point, whose matrix is the generic matrix.
  have h := congrArg Units.val (pointsMulEquiv_toConv_comp_transposeCoordinateAlgHom R n _
    (toConv (AlgHom.id R (coordinateHopfAlgebra R n))))
  simpa [← map_genericMatrix_eq_coe_pointToGeneralLinear] using h

/-- `transposeCoordinateAlgHom` is an involution. -/
private theorem transposeCoordinateAlgHom_comp_self :
    (transposeCoordinateAlgHom R n).comp (transposeCoordinateAlgHom R n) =
      AlgHom.id R (coordinateHopfAlgebra R n) := by
  refine coordinateHopfAlgebra_algHom_ext R n fun i j ↦ ?_
  have h (i j : Fin n) : transposeCoordinateAlgHom R n (genericMatrix R n i j) =
      genericMatrix R n j i :=
    congrFun (congrFun (map_transposeCoordinateAlgHom_genericMatrix R n) i) j
  rw [AlgHom.comp_apply, ← genericMatrix_apply, h, h, AlgHom.id_apply]

/-- **Transposition on `GLₙ`, in coordinates.** The algebra automorphism of the coordinate Hopf
algebra of `GLₙ` over `R` corresponding to the anti-automorphism `g ↦ gᵀ` of the group scheme. It
is the antipode followed by the coordinate map of inverse transpose,
see `TauCeti.GeneralLinear.transposeCoordinateAlgEquiv_apply`. It is an algebra automorphism, and
on points it reverses multiplication,
see `TauCeti.GeneralLinear.toConv_mul_comp_transposeCoordinateAlgEquiv`. -/
noncomputable def transposeCoordinateAlgEquiv :
    coordinateHopfAlgebra R n ≃ₐ[R] coordinateHopfAlgebra R n :=
  AlgEquiv.ofAlgHom (transposeCoordinateAlgHom R n) (transposeCoordinateAlgHom R n)
    (transposeCoordinateAlgHom_comp_self R n) (transposeCoordinateAlgHom_comp_self R n)

variable {R n}

/-- The underlying algebra morphism of the coordinate map of transposition. -/
private theorem toAlgHom_transposeCoordinateAlgEquiv :
    (transposeCoordinateAlgEquiv R n : coordinateHopfAlgebra R n →ₐ[R] _) =
      transposeCoordinateAlgHom R n :=
  AlgEquiv.toAlgHom_ofAlgHom _ _ _ _

/-- The coordinate map of transposition is the antipode followed by the coordinate map of
inverse transpose: on points, `gᵀ` is the inverse of the inverse transpose of `g`. -/
theorem transposeCoordinateAlgEquiv_apply (a : coordinateHopfAlgebra R n) :
    transposeCoordinateAlgEquiv R n a =
      (inverseTransposeCoordinateIso R n).hom.hom (HopfAlgebra.antipode R a) :=
  (rfl)

/-- The coordinate map of transposition is the coordinate map of inverse transpose followed by
the antipode: on points, `gᵀ` is the inverse transpose of `g⁻¹`. -/
theorem antipode_inverseTransposeCoordinateIso_hom_apply (a : coordinateHopfAlgebra R n) :
    HopfAlgebra.antipode R ((inverseTransposeCoordinateIso R n).hom.hom a) =
      transposeCoordinateAlgEquiv R n a := by
  rw [transposeCoordinateAlgEquiv_apply, BialgHomClass.map_antipode]

/-- **Precomposing a point of `GLₙ` with the coordinate map of transposition transposes its
matrix**, over a value algebra in any universe. -/
theorem pointsMulEquiv_toConv_comp_transposeCoordinateAlgEquiv (A : Type v) [CommRing A]
    [Algebra R A] (f : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) :
    pointsMulEquiv n (toConv (f.ofConv.comp
        (transposeCoordinateAlgEquiv R n : coordinateHopfAlgebra R n →ₐ[R] _))) =
      (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n) (pointsMulEquiv n f)).unop := by
  rw [toAlgHom_transposeCoordinateAlgEquiv]
  exact pointsMulEquiv_toConv_comp_transposeCoordinateAlgHom R n A f

/-- **Transposition is inverse transpose followed by inversion.** Precomposing a point `g` with
the coordinate map of transposition gives the inverse of the point obtained by precomposing `g`
with the coordinate map of inverse transpose. -/
theorem toConv_comp_transposeCoordinateAlgEquiv_eq_inv {A : Type v} [CommSemiring A]
    [Algebra R A] (f : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) :
    toConv (f.ofConv.comp
        (transposeCoordinateAlgEquiv R n : coordinateHopfAlgebra R n →ₐ[R] _)) =
      (toConv (f.ofConv.comp ((inverseTransposeCoordinateIso R n).hom.hom :
        coordinateHopfAlgebra R n →ₐ[R] coordinateHopfAlgebra R n)))⁻¹ := by
  rw [toAlgHom_transposeCoordinateAlgEquiv]
  exact toConv_comp_transposeCoordinateAlgHom_eq_inv R n f

/-- **Transposition reverses multiplication.** Precomposition with the coordinate map of
transposition is an anti-homomorphism of the groups of points of `GLₙ`. -/
theorem toConv_mul_comp_transposeCoordinateAlgEquiv {A : Type v} [CommRing A] [Algebra R A]
    (f g : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) :
    toConv ((f * g).ofConv.comp
        (transposeCoordinateAlgEquiv R n : coordinateHopfAlgebra R n →ₐ[R] _)) =
      toConv (g.ofConv.comp
          (transposeCoordinateAlgEquiv R n : coordinateHopfAlgebra R n →ₐ[R] _)) *
        toConv (f.ofConv.comp
          (transposeCoordinateAlgEquiv R n : coordinateHopfAlgebra R n →ₐ[R] _)) := by
  apply (pointsMulEquiv (R := R) (A := A) n).injective
  simp only [map_mul, pointsMulEquiv_toConv_comp_transposeCoordinateAlgEquiv, MulOpposite.unop_mul]

variable (R n) in
/-- The coordinate map of transposition transposes the generic matrix. -/
@[simp]
theorem map_transposeCoordinateAlgEquiv_genericMatrix :
    (genericMatrix R n).map (transposeCoordinateAlgEquiv R n) = (genericMatrix R n)ᵀ := by
  rw [← map_transposeCoordinateAlgHom_genericMatrix, ← toAlgHom_transposeCoordinateAlgEquiv,
    AlgEquiv.coe_toAlgHom]

/-- The coordinate map of transposition exchanges the generic entries `Xᵢⱼ` and `Xⱼᵢ`. -/
@[simp]
theorem transposeCoordinateAlgEquiv_X (i j : Fin n) :
    transposeCoordinateAlgEquiv R n
        (coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (MvPolynomial.X (i, j)))) =
      coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (MvPolynomial.X (j, i))) := by
  rw [← genericMatrix_apply, ← genericMatrix_apply]
  exact congrFun (congrFun (map_transposeCoordinateAlgEquiv_genericMatrix R n) i) j

variable (R n) in
/-- **Transposition is an involution of `GLₙ`**, in coordinates. -/
@[simp]
theorem transposeCoordinateAlgEquiv_symm :
    (transposeCoordinateAlgEquiv R n).symm = transposeCoordinateAlgEquiv R n :=
  (rfl)

/-- The coordinate map of transposition is an involution. -/
@[simp]
theorem transposeCoordinateAlgEquiv_apply_apply (a : coordinateHopfAlgebra R n) :
    transposeCoordinateAlgEquiv R n (transposeCoordinateAlgEquiv R n a) = a :=
  (transposeCoordinateAlgEquiv R n).symm_apply_apply a

/-- The antipode after the coordinate map of transposition is the coordinate map of inverse
transpose: on points, the transpose of `g⁻¹` is the inverse transpose of `g`. -/
theorem antipode_transposeCoordinateAlgEquiv (a : coordinateHopfAlgebra R n) :
    HopfAlgebra.antipode R (transposeCoordinateAlgEquiv R n a) =
      (inverseTransposeCoordinateIso R n).hom.hom a := by
  rw [← antipode_inverseTransposeCoordinateIso_hom_apply, TauCeti.HopfAlgebra.antipode_antipode]

/-- The coordinate map of transposition after the antipode is the coordinate map of inverse
transpose: on points, the inverse of `gᵀ` is the inverse transpose of `g`. In particular
transposition commutes with inversion,
see `TauCeti.GeneralLinear.antipode_transposeCoordinateAlgEquiv`. -/
theorem transposeCoordinateAlgEquiv_antipode (a : coordinateHopfAlgebra R n) :
    transposeCoordinateAlgEquiv R n (HopfAlgebra.antipode R a) =
      (inverseTransposeCoordinateIso R n).hom.hom a := by
  rw [transposeCoordinateAlgEquiv_apply, TauCeti.HopfAlgebra.antipode_antipode]

/-- **Transposition fixes the diagonal torus.** The coordinate map of the diagonal torus of `GLₙ`
is unchanged by precomposition with the coordinate map of transposition. -/
@[simp]
theorem diagonalTorusCoordinateMap_transposeCoordinateAlgEquiv (a : coordinateHopfAlgebra R n) :
    (diagonalTorusCoordinateMap (R := R) (N := n)).hom (transposeCoordinateAlgEquiv R n a) =
      (diagonalTorusCoordinateMap (R := R) (N := n)).hom a := by
  refine DFunLike.congr_fun (coordinateHopfAlgebra_algHom_ext R n
    (f := ((diagonalTorusCoordinateMap (R := R) (N := n)).hom : coordinateHopfAlgebra R n →ₐ[R]
        MonoidAlgebra R (Multiplicative (ULift.{u} (Fin n) →₀ ℤ))).comp
      (transposeCoordinateAlgEquiv R n : coordinateHopfAlgebra R n →ₐ[R] _))
    (g := ((diagonalTorusCoordinateMap (R := R) (N := n)).hom : coordinateHopfAlgebra R n →ₐ[R]
        MonoidAlgebra R (Multiplicative (ULift.{u} (Fin n) →₀ ℤ))))
    fun i j ↦ ?_) a
  rw [AlgHom.comp_apply, BialgHom.coe_toAlgHom, AlgEquiv.toAlgHom_apply,
    transposeCoordinateAlgEquiv_X, diagonalTorusCoordinateMap_X, diagonalTorusCoordinateMap_X]
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · simp only [hij, hij.symm, ite_false]

/-- **Transposition fixes the points of the diagonal torus**: the transpose of an invertible
diagonal matrix is itself. -/
theorem toConv_diagonalPoint_comp_transposeCoordinateAlgEquiv {A : Type v} [CommRing A]
    [Algebra R A] (t : Fin n → Aˣ) :
    toConv ((diagonalPoint (R := R) t).ofConv.comp
        (transposeCoordinateAlgEquiv R n : coordinateHopfAlgebra R n →ₐ[R] _)) =
      diagonalPoint t := by
  apply (pointsMulEquiv (R := R) (A := A) n).injective
  rw [pointsMulEquiv_toConv_comp_transposeCoordinateAlgEquiv, pointsMulEquiv_diagonalPoint,
    Matrix.GeneralLinearGroup.unop_transposeMulEquiv_eq_inverseTranspose_inv, ← map_inv,
    inverseTranspose_diagGL]
  simp only [Pi.inv_apply, inv_inv]

/-- **Transposition exchanges opposite root subgroups.** It carries the elementary matrix
`xᵢⱼ(a)` to `xⱼᵢ(a)`, with the same parameter `a`. -/
theorem toConv_rootSubgroupPoints_comp_transposeCoordinateAlgEquiv {A : Type v} [CommRing A]
    [Algebra R A] {i j : Fin n} (hij : i ≠ j)
    (f : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    toConv ((rootSubgroupPoints hij f).ofConv.comp
        (transposeCoordinateAlgEquiv R n : coordinateHopfAlgebra R n →ₐ[R] _)) =
      rootSubgroupPoints hij.symm f := by
  apply (pointsMulEquiv (R := R) (A := A) n).injective
  rw [pointsMulEquiv_toConv_comp_transposeCoordinateAlgEquiv, pointsMulEquiv_rootSubgroupPoints,
    pointsMulEquiv_rootSubgroupPoints,
    Matrix.GeneralLinearGroup.unop_transposeMulEquiv_eq_inverseTranspose_inv,
    transvectionUnit_inv, inverseTranspose_transvectionUnit, neg_neg]

end TauCeti.GeneralLinear
