/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Coevaluation
public import Mathlib.LinearAlgebra.Trace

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

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M] [AddCommGroup N] [Module R N]

/-- The trace of an endomorphism `f` of a finite free module `M` is the closed loop of any
solution of the zigzag equation: if `t : M ⊗ N` and `e : N ⊗ M →ₗ[R] R` satisfy
`(M ◁ e) ∘ α ∘ (t ⊗ -) = ρ⁻¹`, so that `x ↦ ∑ e (yᵢ ⊗ x) • xᵢ` is the identity for
`t = ∑ xᵢ ⊗ yᵢ`, then the trace of `f` is `e` applied to the swap of `(f ⊗ id) t`. -/
theorem trace_eq_apply_comm_rTensor_of_zigzag (t : M ⊗[R] N) (e : N ⊗[R] M →ₗ[R] R)
    (h : ∀ x, TensorProduct.rid R M (e.lTensor M (TensorProduct.assoc R M N M (t ⊗ₜ x))) = x)
    (f : M →ₗ[R] M) :
    trace R M f = e (TensorProduct.comm R M N (f.rTensor N t)) := by
  -- `Φ s` is the operator `x ↦ ∑ e (yᵢ ⊗ x) • xᵢ` attached to `s = ∑ xᵢ ⊗ yᵢ`.
  let Φ : M ⊗[R] N →ₗ[R] M →ₗ[R] M := TensorProduct.curry
    ((TensorProduct.rid R M).toLinearMap ∘ₗ e.lTensor M ∘ₗ
      (TensorProduct.assoc R M N M).toLinearMap)
  have hΦ : Φ t = LinearMap.id := LinearMap.ext h
  have hnat : (LinearMap.llcomp R M M M f) ∘ₗ Φ = Φ ∘ₗ f.rTensor N :=
    TensorProduct.ext' fun x y ↦ LinearMap.ext fun z ↦ by simp [Φ]
  have htrace : trace R M ∘ₗ Φ = e ∘ₗ (TensorProduct.comm R M N).toLinearMap :=
    TensorProduct.ext' fun x y ↦ by
      have : Φ (x ⊗ₜ y) = (e ∘ₗ TensorProduct.mk R N M y).smulRight x :=
        LinearMap.ext fun z ↦ by simp [Φ]
      simp [this, trace_smulRight]
  calc trace R M f = trace R M (f ∘ₗ Φ t) := by rw [hΦ, LinearMap.comp_id]
    _ = trace R M (Φ (f.rTensor N t)) := congrArg (trace R M) (LinearMap.congr_fun hnat t)
    _ = e (TensorProduct.comm R M N (f.rTensor N t)) := LinearMap.congr_fun htrace _

/-- The rank of a finite free module `M` is the closed loop of any solution `(t, e)` of the
zigzag equation: `e` applied to the swap of `t`. -/
theorem finrank_eq_apply_comm_of_zigzag (t : M ⊗[R] N) (e : N ⊗[R] M →ₗ[R] R)
    (h : ∀ x, TensorProduct.rid R M (e.lTensor M (TensorProduct.assoc R M N M (t ⊗ₜ x))) = x) :
    (finrank R M : R) = e (TensorProduct.comm R M N t) := by
  rw [← trace_id, trace_eq_apply_comm_rTensor_of_zigzag t e h, LinearMap.rTensor_id,
    LinearMap.id_apply]

end Zigzag

end LinearMap
