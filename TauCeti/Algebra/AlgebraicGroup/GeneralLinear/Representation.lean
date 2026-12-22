/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Representation.Coordinate
public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
public import TauCeti.Algebra.Coalgebra.Comodule.Dual
public import TauCeti.Algebra.Coalgebra.Comodule.Product
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct
public import TauCeti.RingTheory.Nilpotent.Exp.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Conjugation.Semisimple
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Unipotent.Exponential
import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Dual
import TauCeti.Algebra.AlgebraicGroup.Representation.Kernel
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Hom
import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.TensorProduct
import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Representation
import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation.Equivariance
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis

/-!
# Algebraic representations of `GLₙ` on invertible matrices and on matrices

An algebraic representation `ρ` of `GLₙ` over a commutative ring `R` is a comodule `M` over the
coordinate Hopf algebra of `GLₙ`. This file reads it on matrices: an invertible matrix `g` acts on
`M` by `ρ(g)`, and an arbitrary matrix `X` acts by the differential `dρ(X)`. The two actions satisfy

* `ρ(g) dρ(X) ρ(g)⁻¹ = dρ(g X g⁻¹)`;
* `dρ(X)` is nilpotent when `X` is nilpotent and `M` is finitely generated, with no hypothesis on
  the characteristic;
* `ρ(exp(tX)) = exp(t dρ(X))` over a `ℚ`-algebra, when `X` and `dρ(X)` are nilpotent;
* over a perfect field, `ρ(g)` is semisimple when `g` is.

## Main definitions

* `TauCeti.GeneralLinear.matrixAction`: the action `g ↦ ρ(g)` of invertible matrices.
* `TauCeti.GeneralLinear.matrixDifferential`: the action `X ↦ dρ(X)` of matrices.

## Main results

* `TauCeti.GeneralLinear.matrixAction_mul_matrixDifferential_mul`: compatibility with conjugation.
* `TauCeti.GeneralLinear.matrixAction_mul_matrixDifferential_of_mul_eq`: intertwining relations.
* `TauCeti.GeneralLinear.isNilpotent_matrixDifferential`: `dρ` preserves nilpotence.
* `TauCeti.GeneralLinear.matrixAction_expSMulHom`: `ρ(exp(tX)) = exp(t dρ(X))`.
* `TauCeti.GeneralLinear.isSemisimple_matrixAction`: `ρ` preserves semisimplicity.
* `TauCeti.GeneralLinear.matrixAction_corestrict`, `.matrixDifferential_corestrict`: the actions of
  a composite `GLₙ → GLₘ → GL(M')`.
* `TauCeti.GeneralLinear.matrixAction_prod`, `.matrixAction_tensor`, `.matrixAction_dual` and the
  corresponding statements for `matrixDifferential`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 10 and 14.
* J. E. Humphreys, *Linear Algebraic Groups* (1975), §15.3.
-/

public section

noncomputable section

namespace TauCeti.GeneralLinear

open Comodule WithConv

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] {n : ℕ}

section Action

variable (M : Type*) [AddCommGroup M] [Module R M] [Comodule R (coordinateHopfAlgebra R n) M]

/-- The action `g ↦ ρ(g)` of invertible matrices on an algebraic representation of `GLₙ`. -/
def matrixAction : Matrix.GeneralLinearGroup (Fin n) R →* Module.End R M :=
  (basePointsRepresentation (H := coordinateHopfAlgebra R n) M).comp
    (pointsMulEquiv (R := R) (A := R) n).symm.toMonoidHom

/-- An invertible matrix acts as the point of `GLₙ` that it names. -/
theorem matrixAction_apply (g : Matrix.GeneralLinearGroup (Fin n) R) :
    matrixAction M g =
      basePointsRepresentation (H := coordinateHopfAlgebra R n) M (generalLinearToPoint n g) := by
  rw [matrixAction, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, pointsMulEquiv_symm_apply]

/-- The differential `X ↦ dρ(X)` of an algebraic representation of `GLₙ`, as a homomorphism of Lie
algebras from matrices to endomorphisms. -/
def matrixDifferential : Matrix (Fin n) (Fin n) R →ₗ⁅R⁆ Module.End R M :=
  (differential (R := R) (H := coordinateHopfAlgebra R n) (M := M)).comp
    (tangentLieEquivMatrix (R := R) (B := R) n).symm.toLieHom

/-- A matrix acts as the tangent vector to `GLₙ` at the identity that it names. -/
theorem matrixDifferential_apply (X : Matrix (Fin n) (Fin n) R) :
    matrixDifferential M X = differential (R := R) (H := coordinateHopfAlgebra R n) (M := M)
      ((tangentLieEquivMatrix (R := R) (B := R) n).symm X) :=
  (rfl)

/-- The differential on the matrix of a tangent vector is the differentiated comodule. -/
theorem matrixDifferential_tangentMatrix
    (d : Derivation R (coordinateHopfAlgebra R n)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n) R)) :
    matrixDifferential M (tangentMatrix n d) =
      differential (R := R) (H := coordinateHopfAlgebra R n) (M := M) d := by
  rw [matrixDifferential_apply, ← tangentLieEquivMatrix_apply, LieEquiv.symm_apply_apply]

/-- **The differential is equivariant for conjugation**: `ρ(g) dρ(X) ρ(g)⁻¹ = dρ(g X g⁻¹)`. -/
theorem matrixAction_mul_matrixDifferential_mul (g : Matrix.GeneralLinearGroup (Fin n) R)
    (X : Matrix (Fin n) (Fin n) R) :
    matrixAction M g * matrixDifferential M X * matrixAction M g⁻¹ =
      matrixDifferential M ((g : Matrix (Fin n) (Fin n) R) * X *
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R)) := by
  obtain ⟨d, rfl⟩ := tangentMatrix_surjective (R := R) (B := R) n X
  have hg : counitPointsMulEquiv n ((Bialgebra.CounitAlgebra.pointsMulEquiv R
      (coordinateHopfAlgebra R n) R).symm (generalLinearToPoint n g)) = g := by
    ext i j
    rw [counitPointsMulEquiv_eq_pointsMulEquiv,
      ← Bialgebra.CounitAlgebra.pointsMulEquiv_eq_mapValue,
      MulEquiv.apply_symm_apply, ← pointsMulEquiv_symm_apply, MulEquiv.apply_symm_apply]
  rw [matrixAction_apply, matrixAction_apply, matrixDifferential_tangentMatrix,
    generalLinearToPoint_inv,
    basePointsRepresentation_mul_differential_mul, ← matrixDifferential_tangentMatrix,
    tangentMatrix_adDerivation, hg]

/-- **An intertwining relation passes to a representation**: if `g X = Y g`, then
`ρ(g) dρ(X) = dρ(Y) ρ(g)`. -/
theorem matrixAction_mul_matrixDifferential_of_mul_eq {g : Matrix.GeneralLinearGroup (Fin n) R}
    {X Y : Matrix (Fin n) (Fin n) R} (h : (g : Matrix (Fin n) (Fin n) R) * X = Y * g) :
    matrixAction M g * matrixDifferential M X = matrixDifferential M Y * matrixAction M g := by
  have key := matrixAction_mul_matrixDifferential_mul M g X
  rw [h, Units.mul_inv_cancel_right] at key
  rw [← key, mul_assoc _ _ (matrixAction M g), ← map_mul, inv_mul_cancel, map_one, mul_one]

/-- **The differential of a finitely generated algebraic representation preserves nilpotence**, with
no hypothesis on the characteristic. -/
theorem isNilpotent_matrixDifferential [Module.Finite R M] {X : Matrix (Fin n) (Fin n) R}
    (hX : IsNilpotent X) : IsNilpotent (matrixDifferential M X) := by
  obtain ⟨d, rfl⟩ := tangentMatrix_surjective (R := R) (B := R) n X
  rw [matrixDifferential_tangentMatrix]
  exact
    isNilpotent_differential_of_finite_of_forall_exists_iterate_leftInvariantDerivation_eq_zero
      (exists_iterate_leftInvariantDerivation_eq_zero n d hX)

/-- **An algebraic representation carries exponentials to exponentials**:
`ρ(exp(tX)) = exp(t dρ(X))` over a `ℚ`-algebra, for a nilpotent matrix `X` such that `dρ(X)` is
nilpotent. The second condition is automatic when `ρ` is finitely generated, by
`isNilpotent_matrixDifferential`. -/
theorem matrixAction_expSMulHom [Algebra ℚ R] [Module ℚ M] {X : Matrix (Fin n) (Fin n) R}
    (hX : IsNilpotent X) (hdX : IsNilpotent (matrixDifferential M X)) (t : R) :
    matrixAction M (expSMulHom R hX (Multiplicative.ofAdd t)) =
      IsNilpotent.exp (t • matrixDifferential M X) := by
  -- `basePointsRepresentation_expPointAt_of_isNilpotent` needs rational scalars on the coordinate
  -- algebra, which inherits them from `R`.
  let : Algebra ℚ (coordinateHopfAlgebra R n) := Algebra.compHom _ (algebraMap ℚ R)
  obtain ⟨d, rfl⟩ := tangentMatrix_surjective (R := R) (B := R) n X
  have hd := exists_iterate_leftInvariantDerivation_eq_zero n d hX
  rw [matrixDifferential_tangentMatrix] at hdX ⊢
  rw [← basePointsRepresentation_expPointAt_of_isNilpotent d hd hdX t, matrixAction_apply]
  congr 1
  apply (pointsMulEquiv (R := R) n).injective
  rw [pointsMulEquiv_expPointAt n d hd hX t, ← pointsMulEquiv_symm_apply,
    MulEquiv.apply_symm_apply]
  refine Units.ext ?_
  rw [coe_expSMulHom, coe_expSMulHom, Algebra.algebraMap_self, RingHom.mapMatrix_id,
    RingHom.id_apply]

end Action

section Hom

variable {M M' : Type*} [AddCommGroup M] [Module R M] [Comodule R (coordinateHopfAlgebra R n) M]
  [AddCommGroup M'] [Module R M'] [Comodule R (coordinateHopfAlgebra R n) M']

/-- Morphisms of representations intertwine the actions of invertible matrices. -/
@[simp]
theorem _root_.TauCeti.Comodule.Hom.map_matrixAction
    (f : Hom R (coordinateHopfAlgebra R n) M M') (g : Matrix.GeneralLinearGroup (Fin n) R) (m : M) :
    f (matrixAction M g m) = matrixAction M' g (f m) := by
  rw [matrixAction_apply, matrixAction_apply, f.map_basePointsRepresentation]

/-- Morphisms of representations intertwine the differentials. -/
@[simp↓]
theorem _root_.TauCeti.Comodule.Hom.map_matrixDifferential
    (f : Hom R (coordinateHopfAlgebra R n) M M') (X : Matrix (Fin n) (Fin n) R) (m : M) :
    f (matrixDifferential M X m) = matrixDifferential M' X (f m) := by
  rw [matrixDifferential_apply, matrixDifferential_apply, f.map_differential]

end Hom

/-! ### Direct sums, tensor products and duals -/

section Operations

open scoped TensorProduct

variable {M M' : Type*} [AddCommGroup M] [Module R M] [Comodule R (coordinateHopfAlgebra R n) M]
  [AddCommGroup M'] [Module R M'] [Comodule R (coordinateHopfAlgebra R n) M']

/-- An invertible matrix acts componentwise on a direct sum. -/
theorem matrixAction_prod (g : Matrix.GeneralLinearGroup (Fin n) R) :
    letI : Comodule R (coordinateHopfAlgebra R n) (M × M') := Comodule.Prod
    matrixAction (M × M') g = (matrixAction M g).prodMap (matrixAction M' g) := by
  let _ : Comodule R (coordinateHopfAlgebra R n) (M × M') := Comodule.Prod
  rw [matrixAction_apply, matrixAction_apply, matrixAction_apply, basePointsRepresentation_prod]

/-- A matrix acts componentwise on a direct sum. -/
theorem matrixDifferential_prod (X : Matrix (Fin n) (Fin n) R) :
    letI : Comodule R (coordinateHopfAlgebra R n) (M × M') := Comodule.Prod
    matrixDifferential (M × M') X =
      (matrixDifferential M X).prodMap (matrixDifferential M' X) := by
  let _ : Comodule R (coordinateHopfAlgebra R n) (M × M') := Comodule.Prod
  refine LinearMap.ext fun x ↦ ?_
  rw [matrixDifferential_apply, matrixDifferential_apply, matrixDifferential_apply,
    differential_prod, LinearMap.prodMap_apply]

/-- An invertible matrix acts diagonally on a tensor product. -/
theorem matrixAction_tensor (g : Matrix.GeneralLinearGroup (Fin n) R) :
    letI : Comodule R (coordinateHopfAlgebra R n) (M ⊗[R] M') := tensor _ _ _ _
    matrixAction (M ⊗[R] M') g = TensorProduct.map (matrixAction M g) (matrixAction M' g) := by
  let _ : Comodule R (coordinateHopfAlgebra R n) (M ⊗[R] M') := tensor _ _ _ _
  refine TensorProduct.ext' fun x y ↦ ?_
  rw [matrixAction_apply, basePointsRepresentation_tensor_tmul, TensorProduct.map_tmul,
    matrixAction_apply, matrixAction_apply]

/-- A matrix `X` acts on a tensor product by `dρ(X) ⊗ 1 + 1 ⊗ dρ'(X)`. -/
theorem matrixDifferential_tensor (X : Matrix (Fin n) (Fin n) R) :
    letI : Comodule R (coordinateHopfAlgebra R n) (M ⊗[R] M') := tensor _ _ _ _
    matrixDifferential (M ⊗[R] M') X =
      (matrixDifferential M X).rTensor M' + (matrixDifferential M' X).lTensor M := by
  let _ : Comodule R (coordinateHopfAlgebra R n) (M ⊗[R] M') := tensor _ _ _ _
  rw [matrixDifferential_apply, matrixDifferential_apply, matrixDifferential_apply,
    differential_tensor]

variable [Module.Finite R M] [Module.Projective R M]

/-- An invertible matrix acts on the dual by the transpose of the action of its inverse. -/
theorem matrixAction_dual (g : Matrix.GeneralLinearGroup (Fin n) R) :
    letI : Comodule R (coordinateHopfAlgebra R n) (Module.Dual R M) := dual _ _ _
    matrixAction (Module.Dual R M) g = (matrixAction M g⁻¹).dualMap := by
  let _ : Comodule R (coordinateHopfAlgebra R n) (Module.Dual R M) := dual _ _ _
  refine LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ ?_
  rw [matrixAction_apply, basePointsRepresentation_dual_apply, LinearMap.dualMap_apply,
    matrixAction_apply, generalLinearToPoint_inv]

/-- A matrix acts on the dual by the negative of its transposed action. -/
theorem matrixDifferential_dual (X : Matrix (Fin n) (Fin n) R) :
    letI : Comodule R (coordinateHopfAlgebra R n) (Module.Dual R M) := dual _ _ _
    matrixDifferential (Module.Dual R M) X = -(matrixDifferential M X).dualMap := by
  let _ : Comodule R (coordinateHopfAlgebra R n) (Module.Dual R M) := dual _ _ _
  refine LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ ?_
  rw [matrixDifferential_apply, matrixDifferential_apply, differential_dual_apply,
    LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.dualMap_apply]

end Operations

section Standard

attribute [local instance] standardComodule

/-- On the standard representation an invertible matrix acts by multiplication. -/
@[simp]
theorem matrixAction_standardComodule (g : Matrix.GeneralLinearGroup (Fin n) R) :
    matrixAction (Fin n → R) g =
      (g : Matrix (Fin n) (Fin n) R).mulVecLin := by
  refine LinearMap.ext fun v ↦ ?_
  rw [matrixAction_apply, basePointsRepresentation_eq_mulVec,
    pointToGeneralLinear_generalLinearToPoint, Matrix.mulVecLin_apply]

/-- On the standard representation a matrix acts by multiplication. -/
@[simp]
theorem matrixDifferential_standardComodule (X : Matrix (Fin n) (Fin n) R) :
    matrixDifferential (Fin n → R) X = X.mulVecLin := by
  obtain ⟨d, rfl⟩ := tangentMatrix_surjective (R := R) (B := R) n X
  refine LinearMap.ext fun v ↦ ?_
  rw [matrixDifferential_tangentMatrix, differential_apply, standardComodule_coact,
    LinearMap.tensorComponent_def, ← LinearMap.comp_apply, LinearMap.comp_assoc,
    rid_lTensor_comp_standardCoact, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
  congr 1
  ext i j
  rw [tangentMatrix_apply, Matrix.of_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    Derivation.coeFn_coe]

end Standard

section Composition

variable {M M' : Type*} [AddCommGroup M] [Module R M] [Comodule R (coordinateHopfAlgebra R n) M]
  {m : ℕ} (c : Module.Basis (Fin m) R M) [AddCommGroup M'] [Module R M']
  [Comodule R (coordinateHopfAlgebra R m) M']

/-- The composite of `ρ : GLₙ → GL(M) ≅ GLₘ`, for a basis `c` of `M`, with an algebraic
representation of `GLₘ` acts on invertible matrices by the composite of the actions. -/
theorem matrixAction_corestrict (g : Matrix.GeneralLinearGroup (Fin n) R) :
    letI : Comodule R (coordinateHopfAlgebra R n) M' :=
      Corestrict (coordinateBialgHom (H := coordinateHopfAlgebra R n) c).toCoalgHom
    matrixAction (n := n) M' g =
      matrixAction (n := m) M' (Units.map (LinearMap.toMatrixAlgEquiv c : Module.End R M →* _)
        ((matrixAction M).toHomUnits g)) := by
  let _ : Comodule R (coordinateHopfAlgebra R n) M' :=
    Corestrict (coordinateBialgHom (H := coordinateHopfAlgebra R n) c).toCoalgHom
  rw [matrixAction_apply, matrixAction_apply, basePointsRepresentation_corestrict]
  congr 1
  apply (pointsMulEquiv (R := R) m).injective
  ext i j
  rw [BialgHom.mapDomain_apply, AlgHom.pointsMulEquiv_comp_coordinateBialgHom,
    ← pointsMulEquiv_symm_apply (R := R) m, MulEquiv.apply_symm_apply, Matrix.map_apply,
    coefficientMatrix_apply, LinearMap.coe_unitsMap_toMatrixAlgEquiv, LinearMap.toMatrix_apply,
    MonoidHom.coe_toHomUnits, matrixAction_apply]
  exact apply_matrixCoefficient (generalLinearToPoint n g) (c.coord i) (c j)

/-- The composite of `ρ : GLₙ → GL(M) ≅ GLₘ`, for a basis `c` of `M`, with an algebraic
representation of `GLₘ` has the composite of the differentials as its differential. -/
theorem matrixDifferential_corestrict (X : Matrix (Fin n) (Fin n) R) :
    letI : Comodule R (coordinateHopfAlgebra R n) M' :=
      Corestrict (coordinateBialgHom (H := coordinateHopfAlgebra R n) c).toCoalgHom
    matrixDifferential (n := n) M' X =
      matrixDifferential (n := m) M' (LinearMap.toMatrix c c (matrixDifferential M X)) := by
  let _ : Comodule R (coordinateHopfAlgebra R n) M' :=
    Corestrict (coordinateBialgHom (H := coordinateHopfAlgebra R n) c).toCoalgHom
  obtain ⟨d, rfl⟩ := tangentMatrix_surjective (R := R) (B := R) n X
  refine LinearMap.ext fun v ↦ ?_
  rw [matrixDifferential_tangentMatrix, matrixDifferential_tangentMatrix,
    ← Derivation.tangentMatrix_comp_coordinateBialgHom, matrixDifferential_tangentMatrix]
  exact differential_corestrict M' (coordinateBialgHom (H := coordinateHopfAlgebra R n) c) d v

end Composition

section Semisimple

/-- **An algebraic representation carries semisimple matrices to semisimple operators**, over a
perfect field. -/
theorem isSemisimple_matrixAction {k : Type*} (M : Type*) [Field k] [PerfectField k]
    [AddCommGroup M] [Module k M] [Comodule k (coordinateHopfAlgebra k n) M]
    {g : Matrix.GeneralLinearGroup (Fin n) k}
    (hg : Module.End.IsSemisimple (Matrix.toLin' (g : Matrix (Fin n) (Fin n) k))) :
    (matrixAction M g).IsSemisimple := by
  rw [matrixAction_apply]
  refine HopfAlgebra.IsSemisimplePoint.isSemisimple_basePointsRepresentation
    (isSemisimplePoint_iff_isSemisimple_toLin'.2 ?_)
  rwa [pointToGeneralLinear_generalLinearToPoint]

end Semisimple

end TauCeti.GeneralLinear
