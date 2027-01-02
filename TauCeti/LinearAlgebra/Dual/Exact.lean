/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.RingTheory.Finiteness.Defs
import TauCeti.LinearAlgebra.Dual.BaseChange
import TauCeti.LinearAlgebra.Exact

/-!
# Exactness of dual sequences on a fibre

Let `M → N → P` be maps of finite projective modules over a commutative ring `R`. If they are exact
after extension of scalars to a field `K`, then so are the dual maps `P^* → N^* → M^*`: the
extension of scalars of the dual is the dual of the extension of scalars.

## Main results

* `Function.Exact.lTensor_dualMap`: exactness after extension of scalars to a field passes to the
  dual maps.
-/

public section

open TensorProduct

/-- **Exactness of the dual complex on a fibre.** Let `M --f--> N --g--> P` be maps of finite
projective `R`-modules which become exact after extension of scalars to a field `K`. Then so do the
dual maps `P^* → N^* → M^*`. -/
theorem Function.Exact.lTensor_dualMap {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] [AddCommGroup N] [Module R N] [Module.Finite R N]
    [Module.Projective R N] [AddCommGroup P] [Module R P] [Module.Finite R P]
    [Module.Projective R P] {f : M →ₗ[R] N} {g : N →ₗ[R] P} {K : Type*} [Field K] [Algebra R K]
    (h : Function.Exact (f.lTensor K) (g.lTensor K)) :
    Function.Exact (g.dualMap.lTensor K) (f.dualMap.lTensor K) := by
  rw [← LinearMap.baseChange_eq_lTensor, ← LinearMap.baseChange_eq_lTensor] at h ⊢
  exact (Function.Exact.iff_of_ladder_linearEquiv
    (e₁ := TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := R) (A := K) (M := P))
    (e₂ := TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := R) (A := K) (M := N))
    (e₃ := TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := R) (A := K) (M := M))
    (by simpa using (g.baseChangeEvaluation_comp_baseChange_dualMap (A := K)).symm)
    (by simpa using (f.baseChangeEvaluation_comp_baseChange_dualMap (A := K)).symm)).1 h.dualMap
