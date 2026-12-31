/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
import TauCeti.Analysis.Calculus.Gradient.Affine

/-!
# Span methods

A first-order method is a *span method* (`TauCeti.IsSpanFirstOrder f x`) if each iterate `x k` lies
in `x 0` plus the span of the gradients `∇f(x 0), …, ∇f(x (k - 1))` (Nesterov, Assumption 2.1.4).
Lower complexity bounds for first-order optimization are proved for all span methods at once.

A span method for a rescaled function `y ↦ c f (a • (y - b))` gives, after the same affine change of
variable, a span method for `f`, which moves a lower bound proved at the origin to any starting
point.

## Main definitions

* `TauCeti.IsSpanFirstOrder f x`: `x k - x 0` lies in the span of the gradients of `f` at
  `x 0, …, x (k - 1)`.

## Main results

* `TauCeti.IsSpanFirstOrder.mem_of_gradient_mem`: a span method whose gradients advance by at
  most one step along an increasing chain of subspaces stays in the chain.
* `TauCeti.IsSpanFirstOrder.smul_sub`: a span method `x` for `y ↦ c f (a • (y - b))` gives the
  span method `k ↦ a • (x k - b)` for `f`.
* `TauCeti.IsSpanFirstOrder.of_forall_succ_sub_mem`: a step may use the earlier displacements
  `x i - x 0` as well as the gradients.

## References

* Yu. Nesterov, *Lectures on Convex Optimization*, 2nd ed., Springer Optimization and Its
  Applications 137, Springer, 2018, Assumption 2.1.4, p. 69.
-/

public section

open Set Submodule
open scoped Gradient

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Nesterov's span condition (Assumption 2.1.4): `x k - x 0` lies in the span of the gradients
of `f` at `x 0, …, x (k - 1)`. -/
def IsSpanFirstOrder (f : E → ℝ) (x : ℕ → E) : Prop :=
  ∀ k, x k - x 0 ∈ Submodule.span ℝ ((fun i ↦ ∇ f (x i)) '' Set.Iio k)

/-- Unfolding lemma for `IsSpanFirstOrder`. -/
theorem isSpanFirstOrder_iff {f : E → ℝ} {x : ℕ → E} :
    IsSpanFirstOrder f x ↔
      ∀ k, x k - x 0 ∈ Submodule.span ℝ ((fun i ↦ ∇ f (x i)) '' Set.Iio k) :=
  Iff.rfl

/-- If the gradient of `f` maps the `i`-th subspace `W i` of an increasing chain into `W (i + 1)`,
then a span method for `f` started in `W 0` has `x k ∈ W k` for every `k`. -/
theorem IsSpanFirstOrder.mem_of_gradient_mem {f : E → ℝ} {x : ℕ → E}
    (hx : IsSpanFirstOrder f x) {W : ℕ → Submodule ℝ E} (hW : Monotone W) (h0 : x 0 ∈ W 0)
    (hgrad : ∀ i y, y ∈ W i → ∇ f y ∈ W (i + 1)) (k : ℕ) : x k ∈ W k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hspan : Submodule.span ℝ ((fun i ↦ ∇ f (x i)) '' Set.Iio k) ≤ W k := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      exact hW (Nat.succ_le_of_lt hi) (hgrad i (x i) (ih i hi))
    simpa using add_mem (hW (Nat.zero_le k) h0) (hspan (hx k))

/-- **Rescaling a span method.** If `x` is a span method for the rescaled function
`y ↦ c f (a • (y - b))`, then `k ↦ a • (x k - b)` is a span method for `f`. -/
theorem IsSpanFirstOrder.smul_sub {f : E → ℝ} {c a : ℝ} {b : E} {x : ℕ → E}
    (hx : IsSpanFirstOrder (fun y ↦ c * f (a • (y - b))) x) :
    IsSpanFirstOrder f fun k ↦ a • (x k - b) := by
  intro k
  have hspan : Submodule.span ℝ ((fun i ↦ ∇ (fun y ↦ c * f (a • (y - b))) (x i)) '' Set.Iio k) ≤
      Submodule.span ℝ ((fun i ↦ ∇ f (a • (x i - b))) '' Set.Iio k) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe]
    beta_reduce
    rw [gradient_mul_comp_smul_sub]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  rw [← _root_.smul_sub, sub_sub_sub_cancel_right]
  exact Submodule.smul_mem _ _ (hspan (hx k))

/-- A method is a span method if each displacement `x (k + 1) - x 0` is a linear combination of
the gradients at `x 0, …, x k` and of the displacements `x i - x 0`, `i ≤ k`. -/
theorem IsSpanFirstOrder.of_forall_succ_sub_mem {f : E → ℝ} {x : ℕ → E}
    (h : ∀ k, x (k + 1) - x 0 ∈
      span ℝ ((fun i ↦ ∇ f (x i)) '' Iic k ∪ (fun i ↦ x i - x 0) '' Iic k)) :
    IsSpanFirstOrder f x := by
  rw [isSpanFirstOrder_iff]
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      refine span_le.2 (union_subset ?_ ?_) (h k)
      · exact (image_mono fun i hi ↦ Nat.lt_succ_of_le hi).trans subset_span
      · rintro _ ⟨i, hi, rfl⟩
        exact span_mono (image_mono (Iio_subset_Iio (Nat.le_succ_of_le hi)))
          (ih i (Nat.lt_succ_of_le hi))

end TauCeti
