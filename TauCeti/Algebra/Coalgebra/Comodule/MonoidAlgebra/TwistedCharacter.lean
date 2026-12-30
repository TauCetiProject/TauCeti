/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.TwistedCharacter
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Convolution
import TauCeti.LinearAlgebra.Matrix.DetDescent
import TauCeti.LinearAlgebra.Trace.BaseChange
import TauCeti.LinearAlgebra.Trace.Basic

/-!
# Twisted characters of comodules over a monoid algebra

Let `X` be a commutative monoid and let `M` be a comodule over `k[X]`, that is an `X`-graded
`k`-module. For a commutative group `X` this is a representation of the diagonalizable group `D(X)`.
The coefficient at `x` of the twisted character of an endomorphism `F` of `M` is the trace of
`p_x ∘ F`, where `p_x` is the projection to the weight space of `x`.

## Main results

* `Module.End.coeff_twistedCharacter`: the coefficients of the twisted character.
-/

public section

open Module TensorProduct

namespace TauCeti.Comodule

variable {k X M : Type*} [CommSemiring k] [CommMonoid X] [AddCommMonoid M] [Module k M]
  [Comodule k (MonoidAlgebra k X) M]

/-- For a comodule over `k[X]`, the coefficient of the twisted character of `F` at `x` is the
trace of `F` followed by the projection to the weight space of `x`. -/
@[simp]
theorem _root_.Module.End.coeff_twistedCharacter (F : End k M) (x : X) :
    (twistedCharacter k (MonoidAlgebra k X) M F).coeff x =
      LinearMap.trace k M (weightProj k X M x ∘ₗ F) := by
  classical
  by_cases hfree : Module.Free k M
  swap
  · -- Both traces vanish: a basis of `k[X] ⊗ M` gives a basis of `M` by the counit.
    have h : ¬ Module.Free (MonoidAlgebra k X) (MonoidAlgebra k X ⊗[k] M) := fun _ ↦ hfree <| by
      let ε := Bialgebra.counitAlgHom k (MonoidAlgebra k X)
      let _ : Algebra (MonoidAlgebra k X) k := ε.toRingHom.toAlgebra
      have : IsScalarTower k (MonoidAlgebra k X) k := .of_algebraMap_eq fun r ↦ (ε.commutes r).symm
      exact .of_equiv ((AlgebraTensorModule.cancelBaseChange k (MonoidAlgebra k X) k k M).trans
        (TensorProduct.lid k M))
    rw [twistedCharacter_eq_zero_of_not_free h, TauCeti.LinearMap.trace_eq_zero_of_not_exists_basis
      fun ⟨_, ⟨b⟩⟩ ↦ hfree (.of_basis b)]
    simp
  by_cases hfin : Module.Finite k M
  swap
  · rw [F.twistedCharacter_apply, LinearMap.trace_tensorProduct_eq_zero_of_not_finite _ hfin,
      TauCeti.LinearMap.trace_eq_zero_of_not_finite hfin]
    simp
  let b := Free.chooseBasis k M
  have hb : LinearMap.toMatrix b b (weightProj k X M x) =
      (coefficientMatrix (C := MonoidAlgebra k X) b).map (monoidCoeff k X x) := by
    rw [← WithConv.ofConv_toConv (monoidCoeff k X x), ← b.toMatrix_convolutionAction]
    refine congrArg _ (LinearMap.ext fun m ↦ ?_)
    rw [convolutionAction_apply, WithConv.ofConv_toConv, weightProj_apply]
  rw [b.twistedCharacter_eq_trace_coefficientMatrix_mul, LinearMap.trace_eq_matrix_trace k b,
    LinearMap.toMatrix_comp b b b, hb, ← monoidCoeff_apply, AddMonoidHom.map_trace,
    Matrix.map_mul_algebraMap]

end TauCeti.Comodule
