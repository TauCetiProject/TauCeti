/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Contracting a vanishing sum of pure tensors

A linear functional on `W` contracts `V ⊗ W` to `V`. Applied to a relation `∑ₙ pₙ ⊗ wₙ = 0`, it
isolates one coefficient when it vanishes on all but one of the `wₙ`.

## Main results

* `TensorProduct.smul_eq_zero_of_sum_tmul_eq_zero`: if `∑ₙ pₙ ⊗ wₙ = 0` and `φ(wₙ) = 0` for `n ≠ m`,
  then `φ(wₘ) pₘ = 0`.
-/

public section

open scoped TensorProduct

namespace TensorProduct

variable {R V W ι : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V] [AddCommMonoid W]
  [Module R W]

/-- If `∑ₙ pₙ ⊗ wₙ = 0`, and a linear functional `φ` vanishes on every `wₙ` with `n ≠ m`, then
`φ(wₘ) pₘ = 0`. -/
theorem smul_eq_zero_of_sum_tmul_eq_zero {s : Finset ι} {p : ι → V} {w : ι → W}
    (h : ∑ n ∈ s, p n ⊗ₜ[R] w n = 0) (φ : W →ₗ[R] R) {m : ι} (hm : m ∈ s)
    (hφ : ∀ n ∈ s, n ≠ m → φ (w n) = 0) : φ (w m) • p m = 0 := by
  have h0 := congrArg ((TensorProduct.rid R V).toLinearMap ∘ₗ φ.lTensor V) h
  simp only [map_sum, map_zero, LinearMap.comp_apply, LinearMap.lTensor_tmul,
    LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul] at h0
  rwa [Finset.sum_eq_single_of_mem m hm fun n hn hne ↦ by rw [hφ n hn hne, zero_smul]] at h0

end TensorProduct
