/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Finite chains of linear kernels

A kernel sends a family of input vectors to a family of output vectors by summing one
linear map application per input index. The index types and coefficient spaces may vary
at each step of the chain.
-/

public section

namespace TauCeti

variable {𝕜 : Type*} {I V : ℕ → Type*} [∀ j, Fintype (I j)]
variable [Semiring 𝕜] [∀ j, AddCommMonoid (V j)] [∀ j, Module 𝕜 (V j)]

/-- Apply the first `n` finite kernels, summing over the input indices at each step. -/
def sumKernelChain (K : ∀ j, I j → I (j + 1) → V j →ₗ[𝕜] V (j + 1)) (v : I 0 → V 0) :
    (n : ℕ) → I n → V n
  | 0 => v
  | n + 1 => fun b ↦ ∑ a, K n a b (sumKernelChain K v n a)

/-- A chain of length zero leaves the input family unchanged. -/
@[simp]
theorem sumKernelChain_zero (K : ∀ j, I j → I (j + 1) → V j →ₗ[𝕜] V (j + 1))
    (v : I 0 → V 0) : sumKernelChain K v 0 = v := (rfl)

/-- Extending the chain by one step sums the next kernel against the previous output. -/
@[simp]
theorem sumKernelChain_succ_apply (K : ∀ j, I j → I (j + 1) → V j →ₗ[𝕜] V (j + 1))
    (v : I 0 → V 0) (n : ℕ) (b : I (n + 1)) :
    sumKernelChain K v (n + 1) b = ∑ a, K n a b (sumKernelChain K v n a) := (rfl)

end TauCeti
