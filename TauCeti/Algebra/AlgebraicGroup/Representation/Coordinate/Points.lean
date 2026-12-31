/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Points
public import TauCeti.Algebra.AlgebraicGroup.Representation.Coordinate
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Points
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.PointAction
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis

/-!
# The matrix of the action of a point

A representation `M` of an affine group, free of finite rank with basis `c`, is a homomorphism to
`GLₘ`. On points over the base ring it sends `g` to the matrix of the action of `g` in the basis.
In a basis of weight vectors for a cocharacter `l`, it sends the value of `l` at a unit `u` to the
diagonal matrix of the powers of `u`.

## Main results

* `TauCeti.Comodule.mapDomain_coordinateBialgHom`: the image of a point in `GLₘ`.
* `TauCeti.Comodule.pointsMulEquiv_mapDomain_coordinateBialgHom_mulVec` and
  `TauCeti.Comodule.pointsMulEquiv_mapDomain_coordinateBialgHom_mulVec_equivFun`: the matrix of the
  image of a point acts on coordinate vectors as the point acts on the representation.
* `TauCeti.Comodule.pointsMulEquiv_mapDomain_coordinateBialgHom_pointsHom`: the image of the value
  of a cocharacter.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 4.
-/

public section

open TauCeti.GeneralLinear WithConv
open scoped Matrix TensorProduct

namespace TauCeti.Comodule

variable {R H M : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [AddCommMonoid M] [Module R M]
  [Comodule R H M] {m : ℕ}

/-- **The image of a point in `GLₘ`** under a representation with a basis is the matrix of the
action of the point. -/
theorem mapDomain_coordinateBialgHom (c : Module.Basis (Fin m) R M) (g : WithConv (H →ₐ[R] R)) :
    BialgHom.mapDomain (coordinateBialgHom (H := H) c) g =
      generalLinearToPoint m (Units.map (LinearMap.toMatrixAlgEquiv c : Module.End R M →* _)
        ((basePointsRepresentation (H := H) M).toHomUnits g)) := by
  apply (pointsMulEquiv (R := R) m).injective
  ext i j
  rw [BialgHom.mapDomain_apply, AlgHom.pointsMulEquiv_comp_coordinateBialgHom,
    ← pointsMulEquiv_symm_apply (R := R) m, MulEquiv.apply_symm_apply, Matrix.map_apply,
    coefficientMatrix_apply, LinearMap.coe_unitsMap_toMatrixAlgEquiv, LinearMap.toMatrix_apply,
    MonoidHom.coe_toHomUnits]
  exact apply_matrixCoefficient g (c.coord i) (c j)

/-- The matrix of the image of an `A`-valued point `g` in `GLₘ` acts on the coordinate vector of `v`
as `g` acts on `1 ⊗ v` in `A ⊗ M`. -/
theorem pointsMulEquiv_mapDomain_coordinateBialgHom_mulVec {A : Type*} [CommRing A] [Algebra R A]
    (c : Module.Basis (Fin m) R M) (g : WithConv (H →ₐ[R] A)) (v : M) :
    (pointsMulEquiv m (BialgHom.mapDomain (coordinateBialgHom (H := H) c) g)).val *ᵥ
        (algebraMap R A ∘ c.equivFun v) =
      (c.baseChange A).equivFun (endOfPoint M g.ofConv (1 ⊗ₜ[R] v)) := by
  have hv : algebraMap R A ∘ c.equivFun v = (c.baseChange A).equivFun (1 ⊗ₜ[R] v) := by
    ext i
    simp [Algebra.smul_def]
  rw [BialgHom.mapDomain_apply, AlgHom.pointsMulEquiv_comp_coordinateBialgHom,
    ← toMatrix_endOfPoint c, hv]
  exact LinearMap.toMatrix_mulVec_repr (c.baseChange A) (c.baseChange A) (endOfPoint M g.ofConv) _

/-- The matrix of the image of a point `g` over the base ring in `GLₘ` acts on the coordinate vector
of `v` as `g` acts on `v`. -/
theorem pointsMulEquiv_mapDomain_coordinateBialgHom_mulVec_equivFun
    (c : Module.Basis (Fin m) R M) (g : WithConv (H →ₐ[R] R)) (v : M) :
    (pointsMulEquiv m (BialgHom.mapDomain (coordinateBialgHom (H := H) c) g)).val *ᵥ c.equivFun v =
      c.equivFun (basePointsRepresentation (H := H) M g v) := by
  rw [mapDomain_coordinateBialgHom, ← pointsMulEquiv_symm_apply, MulEquiv.apply_symm_apply]
  exact LinearMap.toMatrix_mulVec_repr c c _ v

/-- **Cocharacters are diagonal in a basis of weight vectors.** If the basis vector `c i` has weight
`wt i` for the cocharacter `l`, then the matrix of the value of `l` at a unit `u` of an `R`-algebra
is the diagonal matrix with entries `u ^ wt i`. -/
theorem pointsMulEquiv_mapDomain_coordinateBialgHom_pointsHom {A : Type*} [CommRing A] [Algebra R A]
    (c : Module.Basis (Fin m) R M) (l : H →ₐc[R] LaurentPolynomial R) {wt : Fin m → ℤ}
    (hc : ∀ i, c i ∈ l.cocharacterWeightSpace M (wt i)) (u : Aˣ) :
    pointsMulEquiv m
        (BialgHom.mapDomain (coordinateBialgHom (H := H) c) (Cocharacter.pointsHom A l u)) =
      Matrix.GeneralLinearGroup.diagonal fun i ↦ u ^ wt i := by
  ext i j
  rw [BialgHom.mapDomain_apply, AlgHom.pointsMulEquiv_comp_coordinateBialgHom,
    ← toMatrix_endOfPoint c, LinearMap.toMatrix_apply, Module.Basis.baseChange_apply,
    l.endOfPoint_pointsHom_tmul_of_mem_cocharacterWeightSpace u 1 (hc j),
    Matrix.GeneralLinearGroup.coe_diagonal_apply]
  obtain rfl | hij := eq_or_ne i j <;> simp [*]

end TauCeti.Comodule
