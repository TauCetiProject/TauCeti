/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.HeavyBall
public import TauCeti.Analysis.Optimization.SpanMethod.Basic

/-!
# Gradient descent and momentum methods are span methods

A first-order method is a *span method* (`TauCeti.IsSpanFirstOrder`) if each iterate `x k` lies in
`x 0` plus the span of the gradients at `x 0, …, x (k - 1)`. Lower complexity bounds are proved for
all span methods at once. This file shows that the usual gradient methods belong to the class: it
is enough that each displacement `x (k + 1) - x 0` is a linear combination of the gradients at
`x 0, …, x k` and of the displacements `x i - x 0`, `i ≤ k`
(`TauCeti.IsSpanFirstOrder.of_forall_succ_sub_mem`), so gradient descent with any step sizes and
the heavy-ball method, with step sizes and momenta that may change from step to step, are span
methods. No assumption on the function is needed.

## Main results

* `TauCeti.isSpanFirstOrder_of_succ_eq_gradientStep_add_smul`: gradient steps with momentum, with
  variable step sizes and momenta.
* `TauCeti.isSpanFirstOrder_gradientDescent`, `TauCeti.isSpanFirstOrder_heavyBall`: gradient
  descent and the heavy-ball method.

## References

* Yu. Nesterov, *Lectures on Convex Optimization*, 2nd ed., Springer Optimization and Its
  Applications 137, Springer, 2018, Assumption 2.1.4, p. 69.
-/

public section

open Set Submodule
open scoped Gradient

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {x : ℕ → E}

/-- **Gradient steps with momentum form a span method.** The step sizes `α k` and the momenta `β k`
may change from step to step. The momentum term of the first step is `x 0 - x 0 = 0`. -/
theorem isSpanFirstOrder_of_succ_eq_gradientStep_add_smul {α β : ℕ → ℝ}
    (h : ∀ k, x (k + 1) = gradientStep f (α k) (x k) + β k • (x k - x (k - 1))) :
    IsSpanFirstOrder f x := by
  refine .of_forall_succ_sub_mem fun k ↦ ?_
  set S := span ℝ ((fun i ↦ ∇ f (x i)) '' Iic k ∪ (fun i ↦ x i - x 0) '' Iic k)
  have hg : ∇ f (x k) ∈ S := subset_span (.inl ⟨k, self_mem_Iic, rfl⟩)
  have hd {i : ℕ} (hi : i ≤ k) : x i - x 0 ∈ S := subset_span (.inr ⟨i, hi, rfl⟩)
  have hstep : x (k + 1) - x 0 = (x k - x 0) - α k • ∇ f (x k) +
      β k • ((x k - x 0) - (x (k - 1) - x 0)) := by
    rw [h, gradientStep_def]
    module
  rw [hstep]
  exact add_mem (sub_mem (hd le_rfl) (S.smul_mem _ hg))
    (S.smul_mem _ (sub_mem (hd le_rfl) (hd (Nat.sub_le k 1))))

/-- Gradient descent with any step sizes `η k` is a span method. -/
theorem isSpanFirstOrder_of_succ_eq_gradientStep {η : ℕ → ℝ}
    (h : ∀ k, x (k + 1) = gradientStep f (η k) (x k)) : IsSpanFirstOrder f x :=
  isSpanFirstOrder_of_succ_eq_gradientStep_add_smul (α := η) (β := 0) fun k ↦ by simp [h]

/-- Gradient descent with a constant step size is a span method. -/
theorem isSpanFirstOrder_gradientDescent (f : E → ℝ) (η : ℝ) (x₀ : E) :
    IsSpanFirstOrder f (gradientDescent f η x₀) :=
  isSpanFirstOrder_of_succ_eq_gradientStep (gradientDescent_succ f η x₀)

/-- The heavy-ball method is a span method. -/
theorem isSpanFirstOrder_heavyBall (f : E → ℝ) (α β : ℝ) (x₀ : E) :
    IsSpanFirstOrder f (heavyBall f α β x₀) :=
  isSpanFirstOrder_of_succ_eq_gradientStep_add_smul (α := fun _ ↦ α) (β := fun _ ↦ β) fun k ↦ by
    cases k <;> simp

end TauCeti
