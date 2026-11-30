/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Pure tensors of finite linear combinations

The pure tensor of two finite linear combinations `(∑ aᵢ • xᵢ) ⊗ (∑ bⱼ • yⱼ)` expands as the
double sum `∑ᵢ ∑ⱼ (aᵢ * bⱼ) • (xᵢ ⊗ yⱼ)` (`TensorProduct.sum_smul_tmul_sum_smul`). This is the
expansion of a pure tensor of two vectors written in bases, or in local frames, of the factors.
-/

public section

open scoped TensorProduct

namespace TensorProduct

variable {R M N ι κ : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- The pure tensor of two finite linear combinations is the double sum of the products of the
coefficients times the pure tensors of the vectors. -/
theorem sum_smul_tmul_sum_smul (s : Finset ι) (t : Finset κ) (a : ι → R) (x : ι → M)
    (b : κ → R) (y : κ → N) :
    (∑ i ∈ s, a i • x i) ⊗ₜ[R] (∑ j ∈ t, b j • y j) =
      ∑ i ∈ s, ∑ j ∈ t, (a i * b j) • (x i ⊗ₜ[R] y j) := by
  rw [sum_tmul]
  simp only [tmul_sum, smul_tmul_smul]

end TensorProduct
