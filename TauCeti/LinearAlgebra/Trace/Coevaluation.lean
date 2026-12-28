/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Coevaluation
public import TauCeti.LinearAlgebra.Trace.Projective

import TauCeti.LinearAlgebra.Trace.Basic

/-!
# The trace as a closed loop of coevaluation and contraction

For a finite-dimensional vector space `V` over a field `K`, Mathlib's `coevaluation K V` sends
`1` to the canonical tensor `∑ i, bᵢ ⊗ bᵢ*` of `V ⊗ V*`, and `contractLeft K V` contracts
`V* ⊗ V` to `K`. Inserting an endomorphism `f` on the `V` factor, swapping the two factors and
contracting gives `∑ i, bᵢ* (f bᵢ)`, which is the trace of `f`.

This is the linear-algebra content of the statement that in the rigid symmetric category of
finite-dimensional vector spaces the categorical trace of `f` is its linear trace.

## Main results

* `LinearMap.trace_eq_contractLeft_comm_rTensor_coevaluation`: the trace of `f` is the
  contraction of the swapped image of the coevaluation under `f ⊗ id`.
* `LinearMap.projectiveTrace_eq_apply_comm_rTensor_of_zigzag`: the same closed-loop formula
  for the projective trace, for any tensor `t : M ⊗ N` and pairing `e : N ⊗ M → R` satisfying the
  zigzag equation.
* `LinearMap.projectiveTrace_eq_contractLeft_comm_rTensor_coevaluationTensor`: the case of the
  canonical tensor `TauCeti.coevaluationTensor` of a finite projective module.
* `LinearMap.trace_eq_apply_comm_rTensor_of_zigzag`: its free-module form for Mathlib's trace,
  and `LinearMap.finrank_eq_apply_comm_of_zigzag`, its value `finrank R M` on the identity.
-/

public section

open Module TensorProduct TauCeti

namespace LinearMap

section Zigzag

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]
  {t : M ⊗[R] N} {e : N ⊗[R] M →ₗ[R] R}

/-- The projective trace of an endomorphism `f` of `M` is the closed loop of any solution of the
zigzag equation: if `t : M ⊗ N` and `e : N ⊗ M →ₗ[R] R` satisfy
`(M ◁ e) ∘ α ∘ (t ⊗ -) = ρ⁻¹`, so that `x ↦ ∑ e (yᵢ ⊗ x) • xᵢ` is the identity for
`t = ∑ xᵢ ⊗ yᵢ`, then the trace of `f` is `e` applied to the swap of `(f ⊗ id) t`. Such an `M` is
automatically finite (`Module.Finite.of_zigzag`) and projective (`Module.Projective.of_zigzag`). -/
theorem projectiveTrace_eq_apply_comm_rTensor_of_zigzag [Module.Finite R M]
    [Module.Projective R M] (f : M →ₗ[R] M)
    (h : ∀ x, TensorProduct.rid R M (e.lTensor M (TensorProduct.assoc R M N M (t ⊗ₜ x))) = x) :
    projectiveTrace R M f = e (TensorProduct.comm R M N (f.rTensor N t)) := by
  rw [← projectiveTrace_comp_dualTensorHom_comm_lTensor,
    dualTensorHom_comm_lTensor_eq_id_of_zigzag h, comp_id]

/-- The trace of an endomorphism `f` of a free module `M` is the closed loop of any solution
`(t, e)` of the zigzag equation: `e` applied to the swap of `(f ⊗ id) t`. Such an `M` is
automatically finitely generated (`Module.Finite.of_zigzag`). -/
theorem trace_eq_apply_comm_rTensor_of_zigzag [Module.Free R M] (f : M →ₗ[R] M)
    (h : ∀ x, TensorProduct.rid R M (e.lTensor M (TensorProduct.assoc R M N M (t ⊗ₜ x))) = x) :
    trace R M f = e (TensorProduct.comm R M N (f.rTensor N t)) := by
  have := Module.Finite.of_zigzag h
  rw [← projectiveTrace_eq_trace, projectiveTrace_eq_apply_comm_rTensor_of_zigzag f h]

/-- The rank of a free module `M` is the closed loop of any solution `(t, e)` of the zigzag
equation: `e` applied to the swap of `t`. -/
theorem finrank_eq_apply_comm_of_zigzag [Module.Free R M] (e : N ⊗[R] M →ₗ[R] R) (t : M ⊗[R] N)
    (h : ∀ x, TensorProduct.rid R M (e.lTensor M (TensorProduct.assoc R M N M (t ⊗ₜ x))) = x) :
    (finrank R M : R) = e (TensorProduct.comm R M N t) := by
  rw [← trace_id_eq_finrank, trace_eq_apply_comm_rTensor_of_zigzag _ h, LinearMap.rTensor_id,
    LinearMap.id_apply]

end Zigzag

/-- The projective trace of an endomorphism `f` of a finite projective module `M` is the contraction
of the canonical tensor of `M ⊗ M*` after applying `f` to its `M` factor and swapping the two
factors. -/
theorem projectiveTrace_eq_contractLeft_comm_rTensor_coevaluationTensor (R M : Type*)
    [CommSemiring R] [AddCommMonoid M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    (f : M →ₗ[R] M) :
    projectiveTrace R M f = contractLeft R M
      (TensorProduct.comm R M (Dual R M) (f.rTensor (Dual R M) (coevaluationTensor R M))) := by
  refine projectiveTrace_eq_apply_comm_rTensor_of_zigzag f fun x ↦ ?_
  have h := LinearMap.congr_fun (contractLeft_assoc_coevaluationTensor' R M) (1 ⊗ₜ x)
  simp only [comp_apply, rTensor_tmul, toSpanSingleton_apply, LinearEquiv.coe_toLinearMap,
    lid_tmul, one_smul] at h
  rw [h, LinearEquiv.apply_symm_apply]

variable (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The trace of an endomorphism `f` of a finite-dimensional vector space is the contraction of
the canonical tensor `coevaluation K V 1` after applying `f` to its `V` factor and swapping the
two factors. -/
theorem trace_eq_contractLeft_comm_rTensor_coevaluation (f : V →ₗ[K] V) :
    trace K V f = contractLeft K V
      (TensorProduct.comm K V (Dual K V) (f.rTensor (Dual K V) (coevaluation K V 1))) := by
  rw [← projectiveTrace_eq_trace, projectiveTrace_eq_contractLeft_comm_rTensor_coevaluationTensor,
    coevaluation_apply_one_eq_coevaluationTensor]

end LinearMap
