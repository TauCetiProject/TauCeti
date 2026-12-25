/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FreeModule.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.Coordinate
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.PointAction

/-!
# The point action through the coordinate morphism

Let `M` be a comodule over a commutative Hopf algebra `H`, with a basis `b` indexed by `Fin n`. Its
coordinate morphism `O(GLₙ) → H` (`TauCeti.Comodule.coordinateBialgHom`) is the representation of
the affine group `G` represented by `H` on `M`, read in the basis `b`. This file checks that it
represents the action of points: a point `x ∈ G(A)` acts on `A ⊗[R] M` exactly as its image in
`GLₙ(A)` acts through the basis `b.baseChange A`
(`TauCeti.Comodule.pointsMulEquivOfBasis_mapDomain_coordinateBialgHom`).

Every automorphism of `A ⊗[R] M` is the action of a point of `GLₙ` through `b`, so this turns
statements about all automorphisms of `A ⊗[R] M` into statements about points of `GLₙ`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 4(a), especially Remark 4.1.
-/

public section

open WithConv

namespace TauCeti.Comodule

variable {R : Type*} {H : Type*} {M : Type*} {n : ℕ}
variable [CommRing R] [CommRing H] [HopfAlgebra R H] [AddCommGroup M] [Module R M]
  [Comodule R H M]

/-- **Points act through the coordinate morphism.** For a comodule `M` with a basis `b` indexed by
`Fin n`, a point `x` acts on `A ⊗[R] M` by the automorphism that the point
`x ∘ coordinateBialgHom b` of `GLₙ` defines through the basis `b.baseChange A`. -/
theorem pointsMulEquivOfBasis_mapDomain_coordinateBialgHom (b : Module.Basis (Fin n) R M)
    {A : Type*} [CommRing A] [Algebra R A] (x : WithConv (H →ₐ[R] A)) :
    GeneralLinear.pointsMulEquivOfBasis b A
        (BialgHom.mapDomain (coordinateBialgHom (H := H) b) x) = pointsAction M x := by
  apply LinearEquiv.toLinearMap_injective
  apply (LinearMap.toMatrix (b.baseChange A) (b.baseChange A)).injective
  rw [pointsAction_toLinearMap, toMatrix_endOfPoint,
    ← AlgHom.pointsMulEquiv_comp_coordinateBialgHom, GeneralLinear.pointsMulEquivOfBasis_apply,
    BialgHom.mapDomain_apply]
  have h (g : Matrix.GeneralLinearGroup (Fin n) A) :
      ((b.baseChange A).matrixLinearEquiv g).toLinearMap =
        Matrix.toLin (b.baseChange A) (b.baseChange A) g :=
    LinearMap.ext fun _ ↦ Module.Basis.matrixLinearEquiv_apply _ _ _
  rw [h, LinearMap.toMatrix_toLin]

end TauCeti.Comodule
