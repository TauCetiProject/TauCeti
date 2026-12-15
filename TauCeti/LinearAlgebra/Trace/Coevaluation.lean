/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Coevaluation
public import TauCeti.LinearAlgebra.Trace.Projective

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
* `Module.Finite.of_zigzag`: a module with a solution of the zigzag equation is finitely
  generated.
* `LinearMap.trace_eq_apply_comm_rTensor_of_zigzag`: the same closed-loop formula for any
  tensor `t : M ⊗ N` and pairing `e : N ⊗ M → R` satisfying the zigzag equation, and
  `LinearMap.finrank_eq_apply_comm_of_zigzag`, its value `finrank R M` on the identity.
-/

public section

open Module TensorProduct

namespace LinearMap

variable (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The trace of an endomorphism `f` of a finite-dimensional vector space is the contraction of
the canonical tensor `coevaluation K V 1` after applying `f` to its `V` factor and swapping the
two factors. -/
theorem trace_eq_contractLeft_comm_rTensor_coevaluation (f : V →ₗ[K] V) :
    trace K V f = contractLeft K V
      (TensorProduct.comm K V (Dual K V) (f.rTensor (Dual K V) (coevaluation K V 1))) := by
  classical
  rw [coevaluation_apply_one, trace_eq_matrix_trace K (Basis.ofVectorSpace K V), Matrix.trace]
  simp [toMatrix_apply, map_sum]

section Zigzag

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]
  {t : M ⊗[R] N} {e : N ⊗[R] M →ₗ[R] R}

/-- The trace of an endomorphism `f` of a free module `M` is the closed loop of any solution of
the zigzag equation: if `t : M ⊗ N` and `e : N ⊗ M →ₗ[R] R` satisfy
`(M ◁ e) ∘ α ∘ (t ⊗ -) = ρ⁻¹`, so that `x ↦ ∑ e (yᵢ ⊗ x) • xᵢ` is the identity for
`t = ∑ xᵢ ⊗ yᵢ`, then the trace of `f` is `e` applied to the swap of `(f ⊗ id) t`. Such an `M` is
automatically finitely generated (`Module.Finite.of_zigzag`). -/
theorem trace_eq_apply_comm_rTensor_of_zigzag [Module.Free R M] (f : M →ₗ[R] M)
    (h : ∀ x, TensorProduct.rid R M (e.lTensor M (TensorProduct.assoc R M N M (t ⊗ₜ x))) = x) :
    trace R M f = e (TensorProduct.comm R M N (f.rTensor N t)) := by
  have := Module.Finite.of_zigzag h
  rw [← projectiveTrace_eq_trace, ← projectiveTrace_comp_dualTensorHom_comm_lTensor,
    show dualTensorHom R M M _ = LinearMap.id from
      LinearMap.ext fun x ↦ (dualTensorHom_comm_lTensor_apply e t x).trans (h x),
    comp_id]

/-- The rank of a free module `M` is the closed loop of any solution `(t, e)` of the zigzag
equation: `e` applied to the swap of `t`. -/
theorem finrank_eq_apply_comm_of_zigzag [Module.Free R M] (e : N ⊗[R] M →ₗ[R] R) (t : M ⊗[R] N)
    (h : ∀ x, TensorProduct.rid R M (e.lTensor M (TensorProduct.assoc R M N M (t ⊗ₜ x))) = x) :
    (finrank R M : R) = e (TensorProduct.comm R M N t) := by
  have := Module.Finite.of_zigzag h
  have hid : trace R M LinearMap.id = (finrank R M : R) := by
    classical
    cases subsingleton_or_nontrivial R
    · exact Subsingleton.elim _ _
    rw [trace_eq_matrix_trace R (Module.Free.chooseBasis R M), toMatrix_id,
      Matrix.trace_one, finrank_eq_card_chooseBasisIndex]
  rw [← hid, trace_eq_apply_comm_rTensor_of_zigzag _ h, LinearMap.rTensor_id,
    LinearMap.id_apply]

end Zigzag

end LinearMap
