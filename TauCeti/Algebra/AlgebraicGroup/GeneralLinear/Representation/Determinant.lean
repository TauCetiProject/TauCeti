/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Determinant.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Representation
public import TauCeti.Algebra.Coalgebra.Comodule.Trivial
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Hom

/-!
# The determinant representation of `GLₙ` on matrices

`GLₙ` acts on a line through the determinant: this is the comodule of the group-like element
`TauCeti.GeneralLinear.determinantGroupLike`. An invertible matrix `g` acts by `det g`, and the
differential of the action is the trace. The statements hold for the action by the determinant on
any module.

## Main definitions

* `TauCeti.GeneralLinear.determinantComodule`: the action of `GLₙ` on a module by the determinant.

## Main results

* `TauCeti.GeneralLinear.matrixAction_determinantComodule`: `g` acts by `det g`.
* `TauCeti.GeneralLinear.matrixDifferential_determinantComodule`: `X` acts by `trace X`.
-/

public section

open scoped TensorProduct

namespace TauCeti.GeneralLinear

open Comodule

variable (R : Type*) [CommRing R] (n : ℕ) (M : Type*) [AddCommGroup M] [Module R M]

/-- The representation of `GLₙ` on a module `M` in which `g` acts by the scalar `det g`. -/
@[implicit_reducible]
noncomputable def determinantComodule : Comodule R (coordinateHopfAlgebra R n) M :=
  Comodule.groupLike (determinantGroupLike R n)

attribute [local instance] determinantComodule

/-- The coaction of the determinant representation is `m ↦ m ⊗ det`. -/
theorem determinantComodule_coact (m : M) :
    coact (R := R) (C := coordinateHopfAlgebra R n) m =
      m ⊗ₜ[R] (determinantGroupLike R n : coordinateHopfAlgebra R n) :=
  groupLike_coact_apply _ m

/-- **An invertible matrix acts on the determinant representation by its determinant.** -/
@[simp]
theorem matrixAction_determinantComodule (g : Matrix.GeneralLinearGroup (Fin n) R) :
    matrixAction (n := n) M g = (g : Matrix (Fin n) (Fin n) R).det • 1 := by
  refine LinearMap.ext fun m ↦ ?_
  rw [matrixAction_apply, basePointsRepresentation_apply_of_mem_weightSpace
    (c := determinantGroupLike R n) _
    (GroupLike.mem_weightSpace.2 (determinantComodule_coact R n M m)), ← det_genericMatrix,
    generalLinearToPoint_det, LinearMap.smul_apply, one_apply_eq_self]

/-- **A matrix acts on the determinant representation by its trace.** -/
@[simp]
theorem matrixDifferential_determinantComodule (X : Matrix (Fin n) (Fin n) R) :
    matrixDifferential (n := n) M X = X.trace • 1 := by
  obtain ⟨d, rfl⟩ := tangentMatrix_surjective (R := R) (B := R) n X
  have ht : (tangentMatrix n d).trace = Bialgebra.CounitAlgebra.algEquivSelf R
      (coordinateHopfAlgebra R n) R (d (determinantGroupLike R n : coordinateHopfAlgebra R n)) :=
    (trace_tangentMatrix n d).trans (Bialgebra.CounitAlgebra.algEquivSelf_apply R _ R _).symm
  refine LinearMap.ext fun m ↦ ?_
  rw [matrixDifferential_tangentMatrix, differential_apply, determinantComodule_coact,
    LinearMap.tensorComponent_tmul, ht, LinearMap.smul_apply, one_apply_eq_self,
    LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, Derivation.coeFn_coe]

end TauCeti.GeneralLinear
