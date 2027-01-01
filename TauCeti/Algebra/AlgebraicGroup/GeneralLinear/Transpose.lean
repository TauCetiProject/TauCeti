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
* `TauCeti.GeneralLinear.rootSubgroupCoordinateMap_transposeCoordinateAlgEquiv`,
  `TauCeti.GeneralLinear.toConv_rootSubgroupPoints_comp_transposeCoordinateAlgEquiv`:
  transposition carries `xᵢⱼ(a)` to `xⱼᵢ(a)`, in coordinates and on points.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part II, §1.16, where
  the anti-automorphism `τ` of a split reductive group is introduced; for `GLₙ` with its standard
  pinning it is the transpose.
-/

public section

open CategoryTheory WithConv
open scoped Matrix TensorProduct

namespace TauCeti.GeneralLinear

universe u v

variable (R : Type u) [CommRing R] (n : ℕ)

/-- **Transposition on `GLₙ`, in coordinates.** The algebra automorphism of the coordinate Hopf
algebra of `GLₙ` over `R` corresponding to the anti-automorphism `g ↦ gᵀ` of the group scheme. It
is the antipode followed by the coordinate map of inverse transpose,
see `TauCeti.GeneralLinear.transposeCoordinateAlgEquiv_apply`. It is an algebra automorphism, and
on points it reverses multiplication,
see `TauCeti.GeneralLinear.toConv_mul_comp_transposeCoordinateAlgEquiv`. -/
noncomputable def transposeCoordinateAlgEquiv :
    coordinateHopfAlgebra R n ≃ₐ[R] coordinateHopfAlgebra R n :=
  (HopfAlgebra.antipodeAlgEquiv (R := R) (A := coordinateHopfAlgebra R n)).trans
    (_root_.CommHopfAlgCat.ofIso (inverseTransposeCoordinateIso R n)).toAlgEquiv

variable {R n}

/-- The coordinate map of transposition is the antipode followed by the coordinate map of
inverse transpose: on points, `gᵀ` is the inverse of the inverse transpose of `g`. -/
theorem transposeCoordinateAlgEquiv_apply (a : coordinateHopfAlgebra R n) :
    transposeCoordinateAlgEquiv R n a =
      (inverseTransposeCoordinateIso R n).hom.hom (HopfAlgebra.antipode R a) := by
  rw [transposeCoordinateAlgEquiv, AlgEquiv.trans_apply, HopfAlgebra.antipodeAlgEquiv_apply]
  exact _root_.CommHopfAlgCat.ofIso_apply _ _

/-- The coordinate map of transposition is the coordinate map of inverse transpose followed by
the antipode: on points, `gᵀ` is the inverse transpose of `g⁻¹`. -/
theorem antipode_inverseTransposeCoordinateIso_hom_apply (a : coordinateHopfAlgebra R n) :
    HopfAlgebra.antipode R ((inverseTransposeCoordinateIso R n).hom.hom a) =
      transposeCoordinateAlgEquiv R n a := by
  rw [transposeCoordinateAlgEquiv_apply, BialgHomClass.map_antipode]

/-- **Transposition is inverse transpose followed by inversion.** Precomposing a point `g` with
the coordinate map of transposition gives the inverse of the point obtained by precomposing `g`
with the coordinate map of inverse transpose. -/
theorem toConv_comp_transposeCoordinateAlgEquiv_eq_inv {A : Type v} [CommSemiring A]
    [Algebra R A] (f : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) :
    toConv (f.ofConv.comp
        (transposeCoordinateAlgEquiv R n : coordinateHopfAlgebra R n →ₐ[R] _)) =
      (toConv (f.ofConv.comp ((inverseTransposeCoordinateIso R n).hom.hom :
        coordinateHopfAlgebra R n →ₐ[R] coordinateHopfAlgebra R n)))⁻¹ := by
  refine WithConv.ofConv_injective (AlgHom.ext fun a ↦ ?_)
  simp [transposeCoordinateAlgEquiv_apply]

/-- **Precomposing a point of `GLₙ` with the coordinate map of transposition transposes its
matrix**, over a value algebra in any universe. -/
theorem pointsMulEquiv_toConv_comp_transposeCoordinateAlgEquiv (A : Type v) [CommRing A]
    [Algebra R A] (f : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) :
    pointsMulEquiv n (toConv (f.ofConv.comp
        (transposeCoordinateAlgEquiv R n : coordinateHopfAlgebra R n →ₐ[R] _))) =
      (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n) (pointsMulEquiv n f)).unop := by
  rw [toConv_comp_transposeCoordinateAlgEquiv_eq_inv, map_inv,
    pointsMulEquiv_toConv_comp_inverseTransposeCoordinateIso,
    Matrix.GeneralLinearGroup.unop_transposeMulEquiv_eq_inverseTranspose_inv, map_inv]

/-- **Transposition reverses multiplication.** Precomposition with the coordinate map of
transposition is an anti-homomorphism of the groups of points of `GLₙ`. -/
theorem toConv_mul_comp_transposeCoordinateAlgEquiv {A : Type v} [CommSemiring A] [Algebra R A]
    (f g : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) :
    toConv ((f * g).ofConv.comp
        (transposeCoordinateAlgEquiv R n : coordinateHopfAlgebra R n →ₐ[R] _)) =
      toConv (g.ofConv.comp
          (transposeCoordinateAlgEquiv R n : coordinateHopfAlgebra R n →ₐ[R] _)) *
        toConv (f.ofConv.comp
          (transposeCoordinateAlgEquiv R n : coordinateHopfAlgebra R n →ₐ[R] _)) := by
  simp only [toConv_comp_transposeCoordinateAlgEquiv_eq_inv, ← mul_inv_rev,
    AlgHom.convMul_comp_bialgHom_distrib, toConv_ofConv]

variable (R n) in
/-- The coordinate map of transposition transposes the generic matrix. -/
@[simp]
theorem map_transposeCoordinateAlgEquiv_genericMatrix :
    (genericMatrix R n).map (transposeCoordinateAlgEquiv R n) = (genericMatrix R n)ᵀ := by
  -- Evaluate the formula on points at the universal point, whose matrix is the generic matrix.
  have h := congrArg Units.val (pointsMulEquiv_toConv_comp_transposeCoordinateAlgEquiv _
    (toConv (AlgHom.id R (coordinateHopfAlgebra R n))))
  simpa [← map_genericMatrix_eq_coe_pointToGeneralLinear] using h

/-- The coordinate map of transposition exchanges the generic entries `Xᵢⱼ` and `Xⱼᵢ`. -/
@[simp]
theorem transposeCoordinateAlgEquiv_X (i j : Fin n) :
    transposeCoordinateAlgEquiv R n
        (coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (MvPolynomial.X (i, j)))) =
      coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (MvPolynomial.X (j, i))) := by
  rw [← genericMatrix_apply, ← genericMatrix_apply]
  exact congrFun (congrFun (map_transposeCoordinateAlgEquiv_genericMatrix R n) i) j

/-- Extending coefficients in a general linear coordinate function commutes with transposition. -/
@[simp]
theorem coordinateHopfAlgebraBaseChangeBialgEquiv_one_tmul_transposeCoordinateAlgEquiv
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] (n : ℕ)
    (F : coordinateHopfAlgebra R n) :
    coordinateHopfAlgebraBaseChangeBialgEquiv R S n
        (1 ⊗ₜ[R] transposeCoordinateAlgEquiv R n F) =
      transposeCoordinateAlgEquiv S n
        (coordinateHopfAlgebraBaseChangeBialgEquiv R S n (1 ⊗ₜ[R] F)) := by
  let e := coordinateHopfAlgebraBaseChangeBialgEquiv R S n
  have h : e.toAlgEquiv.toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id S S) (transposeCoordinateAlgEquiv R n).toAlgHom) =
      (transposeCoordinateAlgEquiv S n).toAlgHom.comp e.toAlgEquiv.toAlgHom := by
    apply coordinateHopfAlgebra_baseChange_algHom_ext R S n
    intro i j
    simp only [e, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      AlgEquiv.coe_toAlgHom, BialgEquiv.coe_toAlgEquiv, transposeCoordinateAlgEquiv_X]
    rw [coordinateHopfAlgebraBaseChangeBialgEquiv_one_tmul_X R S n j i,
      coordinateHopfAlgebraBaseChangeBialgEquiv_one_tmul_X R S n i j,
      transposeCoordinateAlgEquiv_X]
  simpa only [e, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    AlgEquiv.coe_toAlgHom, BialgEquiv.coe_toAlgEquiv] using
    DFunLike.congr_fun h ((1 : S) ⊗ₜ[R] F)

/-- The coordinate map of transposition is an involution. -/
@[simp]
theorem transposeCoordinateAlgEquiv_apply_apply (a : coordinateHopfAlgebra R n) :
    transposeCoordinateAlgEquiv R n (transposeCoordinateAlgEquiv R n a) = a := by
  rw [transposeCoordinateAlgEquiv_apply, transposeCoordinateAlgEquiv_apply,
    BialgHomClass.map_antipode, inverseTransposeCoordinateIso_hom_hom_apply_apply,
    TauCeti.HopfAlgebra.antipode_antipode]

/-- The coordinate map of transposition preserves the counit: the transpose of the identity
matrix is the identity matrix. -/
@[simp]
theorem counit_transposeCoordinateAlgEquiv (a : coordinateHopfAlgebra R n) :
    Coalgebra.counit (R := R) (transposeCoordinateAlgEquiv R n a) =
      Coalgebra.counit (R := R) a := by
  rw [transposeCoordinateAlgEquiv_apply, CoalgHomClass.counit_comp_apply,
    HopfAlgebra.counit_antipode]

variable (R n) in
/-- **Transposition is an involution of `GLₙ`**, in coordinates. -/
@[simp]
theorem transposeCoordinateAlgEquiv_symm :
    (transposeCoordinateAlgEquiv R n).symm = transposeCoordinateAlgEquiv R n :=
  AlgEquiv.ext fun a ↦
    (AlgEquiv.symm_apply_eq _).mpr (transposeCoordinateAlgEquiv_apply_apply a).symm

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

/-- **Transposition fixes the diagonal torus**, as an equality of algebra maps. The coordinate map
of the diagonal torus of `GLₙ` is unchanged by precomposition with the coordinate map of
transposition. -/
theorem diagonalTorusCoordinateMap_comp_transposeCoordinateAlgEquiv :
    (diagonalTorusCoordinateMap (R := R) (N := n)).hom.toAlgHom.comp
        (transposeCoordinateAlgEquiv R n : coordinateHopfAlgebra R n →ₐ[R] _) =
      (diagonalTorusCoordinateMap (R := R) (N := n)).hom.toAlgHom :=
  coordinateHopfAlgebra_algHom_ext R n fun i j ↦ by
    rw [AlgHom.comp_apply, BialgHom.coe_toAlgHom, AlgEquiv.toAlgHom_apply,
      transposeCoordinateAlgEquiv_X, diagonalTorusCoordinateMap_X, diagonalTorusCoordinateMap_X]
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · simp only [hij, hij.symm, ite_false]

/-- **Transposition fixes the diagonal torus.** The coordinate map of the diagonal torus of `GLₙ`
is unchanged by precomposition with the coordinate map of transposition. -/
@[simp]
theorem diagonalTorusCoordinateMap_transposeCoordinateAlgEquiv (a : coordinateHopfAlgebra R n) :
    (diagonalTorusCoordinateMap (R := R) (N := n)).hom (transposeCoordinateAlgEquiv R n a) =
      (diagonalTorusCoordinateMap (R := R) (N := n)).hom a :=
  DFunLike.congr_fun diagonalTorusCoordinateMap_comp_transposeCoordinateAlgEquiv a

/-- **Transposition fixes the points of the diagonal torus**: the transpose of an invertible
diagonal matrix is itself. -/
@[simp]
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

/-- **Transposition exchanges opposite root subgroups**, as an equality of algebra maps. The
coordinate map of the root subgroup `xᵢⱼ` precomposed with the coordinate map of transposition is
the coordinate map of the opposite root subgroup `xⱼᵢ`. -/
theorem rootSubgroupCoordinateMap_comp_transposeCoordinateAlgEquiv {i j : Fin n} (hij : i ≠ j) :
    (rootSubgroupCoordinateMap (R := R) hij).hom.toAlgHom.comp
        (transposeCoordinateAlgEquiv R n : coordinateHopfAlgebra R n →ₐ[R] _) =
      (rootSubgroupCoordinateMap (R := R) hij.symm).hom.toAlgHom :=
  coordinateHopfAlgebra_algHom_ext R n fun k l ↦ by
    rw [AlgHom.comp_apply, BialgHom.coe_toAlgHom, AlgEquiv.toAlgHom_apply,
      transposeCoordinateAlgEquiv_X, rootSubgroupCoordinateMap_apply_X, BialgHom.coe_toAlgHom,
      rootSubgroupCoordinateMap_apply_X]
    simp only [Matrix.one_apply, Matrix.single_apply, eq_comm, and_comm]

/-- **Transposition exchanges opposite root subgroups**, in coordinates. The coordinate map of
the root subgroup `xᵢⱼ` precomposed with the coordinate map of transposition is the coordinate
map of the opposite root subgroup `xⱼᵢ`, with the same parameter. -/
@[simp]
theorem rootSubgroupCoordinateMap_transposeCoordinateAlgEquiv {i j : Fin n} (hij : i ≠ j)
    (a : coordinateHopfAlgebra R n) :
    (rootSubgroupCoordinateMap (R := R) hij).hom (transposeCoordinateAlgEquiv R n a) =
      (rootSubgroupCoordinateMap (R := R) hij.symm).hom a :=
  DFunLike.congr_fun (rootSubgroupCoordinateMap_comp_transposeCoordinateAlgEquiv hij) a

/-- **Transposition exchanges opposite root subgroups.** It carries the elementary matrix
`xᵢⱼ(a)` to `xⱼᵢ(a)`, with the same parameter `a`. -/
@[simp]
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

/-- The point `a ∘ τ` obtained by precomposing a point `a` of `GLₙ` with transposition has the
transposed matrix. -/
@[simp]
theorem pointToGeneralLinear_toConv_comp_transposeCoordinateAlgEquiv {A : Type v} [CommRing A]
    [Algebra R A] (a : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) :
    (pointToGeneralLinear n (toConv (a.ofConv.comp
        (transposeCoordinateAlgEquiv R n : coordinateHopfAlgebra R n →ₐ[R] _)))).val =
      (pointToGeneralLinear n a).valᵀ := by
  simpa only [pointsMulEquiv_apply, Matrix.GeneralLinearGroup.coe_unop_transposeMulEquiv]
    using congrArg Units.val (pointsMulEquiv_toConv_comp_transposeCoordinateAlgEquiv A a)

/-- **Transposition fixes the powers of the determinant.** The coordinate map of transposition
fixes `det ^ k` for every integer `k`: `det(gᵀ) = det(g)`. -/
@[simp]
theorem transposeCoordinateAlgEquiv_determinantGroupLike_zpow (k : ℤ) :
    transposeCoordinateAlgEquiv R n
        ((determinantGroupLike R n ^ k : GroupLike R (coordinateHopfAlgebra R n)) :
          coordinateHopfAlgebra R n) =
      ((determinantGroupLike R n ^ k : GroupLike R (coordinateHopfAlgebra R n)) :
        coordinateHopfAlgebra R n) := by
  -- Read the powers in the group of units, where transposition fixes the determinant.
  have h : Units.map (transposeCoordinateAlgEquiv R n : coordinateHopfAlgebra R n →* _)
      (GroupLike.toUnits R (determinantGroupLike R n)) =
        GroupLike.toUnits R (determinantGroupLike R n) := by
    refine Units.ext ?_
    rw [Units.coe_map, GroupLike.val_toUnits_apply, MonoidHom.coe_ofClass, ← det_genericMatrix,
      AlgEquiv.map_det, AlgEquiv.mapMatrix_apply, map_transposeCoordinateAlgEquiv_genericMatrix,
      Matrix.det_transpose]
  rw [← GroupLike.val_toUnits_apply R, map_zpow, ← MonoidHom.coe_ofClass, ← Units.coe_map,
    map_zpow, h]

end TauCeti.GeneralLinear
