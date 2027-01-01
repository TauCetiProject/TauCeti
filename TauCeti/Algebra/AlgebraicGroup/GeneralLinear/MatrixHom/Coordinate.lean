/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.MatrixHom
public import TauCeti.Algebra.AlgebraicGroup.Representation.Coordinate
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.VectorStabilizer
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import TauCeti.Algebra.AlgebraicGroup.Representation.Coordinate.Points
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.PointAction
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# The matrices of a representation of `GLₙ` in a basis

Let `M` be a representation of `GLₙ` over a commutative ring `R` with a basis `b` indexed by
`Fin m`. In this basis it is a homomorphism `GLₙ → GLₘ`, which on invertible matrices over a
commutative `R`-algebra `A` is `TauCeti.GeneralLinear.matrixHom` of
`TauCeti.Comodule.coordinateBialgHom b`. This file states that its values are the matrices of the
action on `A ⊗ M`, and describes the stabilizer of a vector, and when its orbit is closed, by these
matrices.

## Main results

* `TauCeti.GeneralLinear.val_matrixHom_coordinateBialgHom`: the value at `g` in `GLₙ(A)` is the
  matrix of the action of `g` on `A ⊗ M`.
* `TauCeti.GeneralLinear.matrixHom_coordinateBialgHom_mulVec`: the matrix of `g` in `GLₙ(A)`
  acts on the coordinate vector of `v` as `g` acts on `1 ⊗ v`.
* `TauCeti.GeneralLinear.matrixHom_coordinateBialgHom_mulVec_equivFun`: the same for `g` in
  `GLₙ(R)`, acting on `M`.
* `TauCeti.GeneralLinear.isClosed_range_matrixHom_coordinateBialgHom_mulVec_iff`: over a topological
  ring `A`, the orbit of `v` is closed in `A ⊗ M` exactly when it is closed in coordinates.
* `TauCeti.GeneralLinear.mem_hopfIdealPointsSubgroup_stabilizerHopfIdeal_iff_matrixHom_mulVec`: over
  a field, `g` lies in the stabilizer of `v` exactly when its matrix fixes the coordinate vector
  of `v`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 4.
-/

public section

open Matrix WithConv
open scoped TensorProduct

namespace TauCeti.GeneralLinear

variable {m n : ℕ}

section CommRing

variable {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
  [Comodule R (coordinateHopfAlgebra R n) M]

/-- **The matrix of the action.** The value at `g` in `GLₙ(A)` of the homomorphism to `GLₘ` given by
the basis `b` is the matrix of the action of `g` on `A ⊗ M` in the base change of `b`. -/
theorem val_matrixHom_coordinateBialgHom {A : Type*} [CommRing A] [Algebra R A]
    (b : Module.Basis (Fin m) R M) (g : GL (Fin n) A) :
    (matrixHom (Comodule.coordinateBialgHom (H := coordinateHopfAlgebra R n) b) A g).val =
      LinearMap.toMatrix (b.baseChange A) (b.baseChange A)
        (Comodule.endOfPoint M ((pointsMulEquiv (R := R) n).symm g).ofConv) := by
  rw [matrixHom_apply, BialgHom.mapDomain_apply, AlgHom.pointsMulEquiv_comp_coordinateBialgHom,
    ← Comodule.toMatrix_endOfPoint b]

/-- The matrix of an element `g` of `GLₙ(A)` in the basis `b` acts on the coordinate vector of `v`
as `g` acts on `1 ⊗ v` in `A ⊗ M`. -/
theorem matrixHom_coordinateBialgHom_mulVec {A : Type*} [CommRing A] [Algebra R A]
    (b : Module.Basis (Fin m) R M) (g : GL (Fin n) A) (v : M) :
    (matrixHom (Comodule.coordinateBialgHom (H := coordinateHopfAlgebra R n) b) A g).val *ᵥ
        (algebraMap R A ∘ b.equivFun v) =
      (b.baseChange A).equivFun
        (Comodule.endOfPoint M ((pointsMulEquiv (R := R) n).symm g).ofConv (1 ⊗ₜ[R] v)) := by
  have hv : (b.baseChange A).equivFun (1 ⊗ₜ[R] v) = algebraMap R A ∘ b.equivFun v :=
    funext (b.baseChange_equivFun_one_tmul v)
  rw [val_matrixHom_coordinateBialgHom, ← hv, Module.Basis.equivFun_apply,
    Module.Basis.equivFun_apply, LinearMap.toMatrix_mulVec_repr]

/-- The matrix of an element `g` of `GLₙ(R)` in the basis `b` acts on the coordinate vector of `v`
as `g` acts on `v`. -/
theorem matrixHom_coordinateBialgHom_mulVec_equivFun (b : Module.Basis (Fin m) R M)
    (g : GL (Fin n) R) (v : M) :
    (matrixHom (Comodule.coordinateBialgHom (H := coordinateHopfAlgebra R n) b) R g).val *ᵥ
        b.equivFun v =
      b.equivFun (Comodule.basePointsRepresentation (H := coordinateHopfAlgebra R n) M
        ((pointsMulEquiv n).symm g) v) := by
  rw [matrixHom_apply, Comodule.mapDomain_coordinateBialgHom, ← pointsMulEquiv_symm_apply,
    MulEquiv.apply_symm_apply, LinearMap.coe_unitsMap_toMatrixAlgEquiv,
    MonoidHom.coe_toHomUnits, Module.Basis.equivFun_apply, Module.Basis.equivFun_apply,
    LinearMap.toMatrix_mulVec_repr]

/-- **Closed orbits in coordinates.** Over a topological `R`-algebra `A` the orbit of the coordinate
vector of `v` under the matrices of the action of `GLₙ(A)` in the basis `b` is closed exactly when
the orbit of `v` is closed in `A ⊗ M`, for the module topology. -/
theorem isClosed_range_matrixHom_coordinateBialgHom_mulVec_iff {A : Type*} [CommRing A]
    [Algebra R A] [TopologicalSpace A] [IsTopologicalRing A] [TopologicalSpace (A ⊗[R] M)]
    [IsModuleTopology A (A ⊗[R] M)] (b : Module.Basis (Fin m) R M) (v : M) :
    IsClosed (Set.range fun g : GL (Fin n) A ↦
      (matrixHom (Comodule.coordinateBialgHom (H := coordinateHopfAlgebra R n) b) A g).val *ᵥ
        (algebraMap R A ∘ b.equivFun v)) ↔
      IsClosed (Set.range fun g : coordinateHopfAlgebra R n →ₐ[R] A ↦
        Comodule.endOfPoint M g (1 ⊗ₜ[R] v)) := by
  let e := (b.baseChange A).equivFun.toContinuousLinearEquivOfIsModuleTopology
  have he (x : A ⊗[R] M) : e.toHomeomorph x = (b.baseChange A).equivFun x := by
    rw [ContinuousLinearEquiv.coe_toHomeomorph,
      LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology]
  rw [← e.toHomeomorph.isClosed_image, ← Set.range_comp]
  congr! 1
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨g, rfl⟩
    exact ⟨((pointsMulEquiv n).symm g).ofConv,
      (he _).trans (matrixHom_coordinateBialgHom_mulVec b g v).symm⟩
  · rintro _ ⟨g, rfl⟩
    refine ⟨pointsMulEquiv n (toConv g), (matrixHom_coordinateBialgHom_mulVec b _ v).trans ?_⟩
    rw [MulEquiv.symm_apply_apply, Function.comp_apply, he]

end CommRing

section Field

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  [Comodule k (coordinateHopfAlgebra k n) V]

/-- **The stabilizer of a vector in coordinates.** An element `g` of `GLₙ(A)` lies in the stabilizer
of `v` exactly when its matrix in the basis `b` fixes the coordinate vector of `v`. -/
theorem mem_hopfIdealPointsSubgroup_stabilizerHopfIdeal_iff_matrixHom_mulVec
    {A : Type*} [CommRing A] [Algebra k A] (b : Module.Basis (Fin m) k V) (g : GL (Fin n) A)
    (v : V) :
    g ∈ hopfIdealPointsSubgroup n
        (Comodule.stabilizerHopfIdeal k (coordinateHopfAlgebra k n) v) A ↔
      (matrixHom (Comodule.coordinateBialgHom (H := coordinateHopfAlgebra k n) b) A g).val *ᵥ
        (algebraMap k A ∘ b.equivFun v) = algebraMap k A ∘ b.equivFun v := by
  obtain ⟨x, rfl⟩ := (pointsMulEquiv (R := k) n).surjective g
  have hv : (b.baseChange A).equivFun (1 ⊗ₜ[k] v) = algebraMap k A ∘ b.equivFun v :=
    funext (b.baseChange_equivFun_one_tmul v)
  rw [matrixHom_coordinateBialgHom_mulVec, ← hv,
    (b.baseChange A).equivFun.injective.eq_iff, MulEquiv.symm_apply_apply,
    pointsMulEquiv_mem_hopfIdealPointsSubgroup_iff]
  exact Comodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff_endOfPoint v x

end Field

end TauCeti.GeneralLinear
