/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.LipschitzSmooth
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Coercive
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Preconditioned gradient descent

Let `f` be a real function on a real Hilbert space and `P : E ≃L[ℝ] E` a preconditioner, bounded
below in the sense that `p * ‖v‖ ^ 2 ≤ ⟪P v, v⟫` for every `v`. Preconditioned gradient descent
with step size `η` moves from `x` to `x - η • d x` along the scaled gradient
`d x = P.symm (∇ f x)`. For `P = 1` it is gradient descent.

The scaled gradient satisfies `p * ‖d x‖ ^ 2 ≤ ⟪∇ f x, d x⟫`, so for `0 < p` and `∇ f x ≠ 0` the
step direction `-d x` is a strict descent direction. For a `K`-smooth `f` the quadratic upper
bound along `d x` gives, for `0 ≤ η` with `η * K ≤ p`,
`f (x - η • d x) ≤ f x - η / 2 * ⟪∇ f x, d x⟫`. Along the iterates this telescopes: if `f` is
bounded below by `m` and `0 < η`, then `∑_{i < k} ⟪∇ f (x i), d (x i)⟫ ≤ 2 * (f (x 0) - m) / η`.
The terms are therefore summable and the gradients tend to `0`.

## Main statements

* `TauCeti.LipschitzSmoothWith.apply_sub_smul_symm_gradient_le`: sufficient decrease for a
  preconditioned gradient step.
* `TauCeti.preconditioned_mul_sum_le`: the telescoped sufficient decrease.
* `TauCeti.preconditioned_sum_le`: `∑_{i < k} ⟪∇ f (x i), d (x i)⟫ ≤ 2 * (f (x 0) - m) / η`.
* `TauCeti.preconditioned_summable`, `TauCeti.tendsto_gradient_preconditioned`: the terms
  `⟪∇ f (x i), d (x i)⟫` are summable, and the gradients along the iterates tend to `0`.
* `LinearMap.IsSymmetric.symm_gradient_inner_apply_self_div_two`,
  `LinearMap.IsSymmetric.sub_smul_symm_gradient_inner_apply_self_div_two`: preconditioning the
  quadratic form `x ↦ ⟪P x, x⟫ / 2` of a symmetric `P` by `P` itself, the scaled gradient is `x`,
  so a step of size `η` multiplies the iterate by `1 - η`, and
  `LinearMap.IsSymmetric.sub_symm_gradient_inner_apply_self_div_two`: the step `1` reaches `0`.

The quadratic upper bound along a general direction and the resulting sufficient decrease are
`TauCeti.LipschitzSmoothWith.apply_sub_smul_le` and
`TauCeti.LipschitzSmoothWith.apply_sub_smul_le_of_mul_norm_sq_le`. The bounds
`p * ‖P.symm g‖ ^ 2 ≤ ⟪g, P.symm g⟫` and `‖P.symm g‖ ^ 2 ≤ ⟪g, P.symm g⟫ / p` for `0 < p` on the
scaled gradient are `ContinuousLinearEquiv.mul_norm_symm_apply_sq_le_inner` and
`ContinuousLinearEquiv.norm_symm_apply_sq_le_inner_div`.

## References

* D. P. Bertsekas, *Nonlinear programming*, 2nd ed., Athena Scientific, 1999, Section 1.2
  (scaled gradient methods).
-/

public section

open Filter Finset Topology
open scoped NNReal InnerProductSpace Gradient

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [CompleteSpace E] {K : ℝ≥0} {f : E → ℝ} {p η m : ℝ}

/-- **Sufficient decrease for a preconditioned gradient step.** Let `f` be `K`-smooth, let
`p * ‖v‖ ^ 2 ≤ ⟪P v, v⟫` for every `v`, and let `0 ≤ η` with `η * K ≤ p`. Then
`f (x - η • P.symm (∇ f x)) ≤ f x - η / 2 * ⟪∇ f x, P.symm (∇ f x)⟫`. -/
theorem LipschitzSmoothWith.apply_sub_smul_symm_gradient_le (hf : LipschitzSmoothWith ℝ K f)
    {P : E ≃L[ℝ] E} (hP : ∀ v, p * ‖v‖ ^ 2 ≤ ⟪P v, v⟫_ℝ) (hη : 0 ≤ η) (hηK : η * K ≤ p) (x : E) :
    f (x - η • P.symm (∇ f x)) ≤ f x - η / 2 * ⟪∇ f x, P.symm (∇ f x)⟫_ℝ :=
  hf.apply_sub_smul_le_of_mul_norm_sq_le hη hηK (P.mul_norm_symm_apply_sq_le_inner hP _)

/-- **Telescoped sufficient decrease for preconditioned gradient descent.** Let `f` be `K`-smooth,
let `p * ‖v‖ ^ 2 ≤ ⟪P v, v⟫` for every `v`, and let `0 ≤ η` with `η * K ≤ p`. If
`x (i + 1) = x i - η • P.symm (∇ f (x i))` for all `i`, then
`η / 2 * ∑_{i < k} ⟪∇ f (x i), P.symm (∇ f (x i))⟫ ≤ f (x 0) - f (x k)`. -/
theorem preconditioned_mul_sum_le (hf : LipschitzSmoothWith ℝ K f) (P : E ≃L[ℝ] E)
    (hP : ∀ v, p * ‖v‖ ^ 2 ≤ ⟪P v, v⟫_ℝ) (hη : 0 ≤ η) (hηK : η * K ≤ p) (x : ℕ → E)
    (hx : ∀ i, x (i + 1) = x i - η • P.symm (∇ f (x i))) (k : ℕ) :
    η / 2 * ∑ i ∈ range k, ⟪∇ f (x i), P.symm (∇ f (x i))⟫_ℝ ≤ f (x 0) - f (x k) := by
  rw [mul_sum, ← sum_range_sub' (fun i ↦ f (x i))]
  refine sum_le_sum fun i _ ↦ ?_
  have h := hf.apply_sub_smul_symm_gradient_le hP hη hηK (x i)
  rw [← hx] at h
  linarith

/-- **Preconditioned gradient descent on a smooth function.** Let `f` be `K`-smooth and bounded
below by `m`, let `p * ‖v‖ ^ 2 ≤ ⟪P v, v⟫` for every `v`, and let `0 < η` with `η * K ≤ p`. If
`x (i + 1) = x i - η • P.symm (∇ f (x i))` for all `i`, then
`∑_{i < k} ⟪∇ f (x i), P.symm (∇ f (x i))⟫ ≤ 2 * (f (x 0) - m) / η`. -/
theorem preconditioned_sum_le (hf : LipschitzSmoothWith ℝ K f) (hm : ∀ y, m ≤ f y)
    (P : E ≃L[ℝ] E) (hP : ∀ v, p * ‖v‖ ^ 2 ≤ ⟪P v, v⟫_ℝ) (hη : 0 < η) (hηK : η * K ≤ p)
    (x : ℕ → E) (hx : ∀ i, x (i + 1) = x i - η • P.symm (∇ f (x i))) (k : ℕ) :
    ∑ i ∈ range k, ⟪∇ f (x i), P.symm (∇ f (x i))⟫_ℝ ≤ 2 * (f (x 0) - m) / η := by
  rw [le_div_iff₀' hη]
  linarith [preconditioned_mul_sum_le hf P hP hη.le hηK x hx k, hm (x k)]

/-- Under the hypotheses of `TauCeti.preconditioned_sum_le`, the terms
`⟪∇ f (x i), P.symm (∇ f (x i))⟫` are summable. -/
theorem preconditioned_summable (hf : LipschitzSmoothWith ℝ K f) (hm : ∀ y, m ≤ f y)
    (P : E ≃L[ℝ] E) (hP : ∀ v, p * ‖v‖ ^ 2 ≤ ⟪P v, v⟫_ℝ) (hη : 0 < η) (hηK : η * K ≤ p)
    (x : ℕ → E) (hx : ∀ i, x (i + 1) = x i - η • P.symm (∇ f (x i))) :
    Summable fun i ↦ ⟪∇ f (x i), P.symm (∇ f (x i))⟫_ℝ := by
  have hp : 0 ≤ p := (mul_nonneg hη.le K.coe_nonneg).trans hηK
  refine summable_of_sum_range_le (fun i ↦ ?_) (preconditioned_sum_le hf hm P hP hη hηK x hx)
  exact (mul_nonneg hp (sq_nonneg _)).trans (P.mul_norm_symm_apply_sq_le_inner hP _)

/-- Under the hypotheses of `TauCeti.preconditioned_sum_le`, the gradients along the iterates of
preconditioned gradient descent tend to `0`. -/
theorem tendsto_gradient_preconditioned (hf : LipschitzSmoothWith ℝ K f) (hm : ∀ y, m ≤ f y)
    (P : E ≃L[ℝ] E) (hP : ∀ v, p * ‖v‖ ^ 2 ≤ ⟪P v, v⟫_ℝ) (hη : 0 < η) (hηK : η * K ≤ p)
    (x : ℕ → E) (hx : ∀ i, x (i + 1) = x i - η • P.symm (∇ f (x i))) :
    Tendsto (fun i ↦ ∇ f (x i)) atTop (𝓝 0) := by
  rcases ((mul_nonneg hη.le K.coe_nonneg).trans hηK).eq_or_lt with rfl | hp
  · -- For `p = 0` the function is `0`-smooth and bounded below, so its gradient vanishes.
    have hK : (K : ℝ) = 0 := le_antisymm (nonpos_of_mul_nonpos_right hηK hη) K.coe_nonneg
    refine tendsto_const_nhds.congr fun i ↦ ?_
    have h := hf.norm_gradient_sq_le hm (x i)
    rw [hK, mul_zero, zero_mul] at h
    exact (norm_eq_zero.1 ((sq_nonpos_iff _).1 h)).symm
  · -- For `0 < p` the preconditioned gradients tend to `0`, and `P` maps them to the gradients.
    have hd : Tendsto (fun i ↦ P.symm (∇ f (x i))) atTop (𝓝 0) := by
      have hs := ((preconditioned_summable hf hm P hP hη hηK x hx).tendsto_atTop_zero).div_const p
      rw [zero_div] at hs
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsq : Tendsto (fun i ↦ ‖P.symm (∇ f (x i))‖ ^ 2) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ sq_nonneg _)
          (fun i ↦ P.norm_symm_apply_sq_le_inner_div hp hP (∇ f (x i))) hs
      simpa using hsq.sqrt
    have h := (P.continuous.tendsto 0).comp hd
    simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply, map_zero] using h

end TauCeti

namespace LinearMap.IsSymmetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {P : E ≃L[ℝ] E}

/-- For a symmetric invertible operator `P`, the scaled gradient `P.symm (∇ f x)` of the quadratic
form `f x = ⟪P x, x⟫ / 2` is `x`. -/
theorem symm_gradient_inner_apply_self_div_two
    (hP : ((P : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric) (x : E) :
    P.symm (∇ (fun y ↦ ⟪P y, y⟫_ℝ / 2) x) = x := by
  have h := hP.gradient_inner_apply_self_div_two x
  rw [ContinuousLinearEquiv.coe_coe] at h
  rw [h, ContinuousLinearEquiv.symm_apply_apply]

/-- For a symmetric invertible operator `P`, preconditioned descent with preconditioner `P` and
step `η` on `x ↦ ⟪P x, x⟫ / 2` multiplies the iterate by `1 - η`. -/
theorem sub_smul_symm_gradient_inner_apply_self_div_two
    (hP : ((P : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric) (η : ℝ) (x : E) :
    x - η • P.symm (∇ (fun y ↦ ⟪P y, y⟫_ℝ / 2) x) = (1 - η) • x := by
  rw [hP.symm_gradient_inner_apply_self_div_two, sub_smul, one_smul]

/-- For a symmetric invertible operator `P`, preconditioned descent with preconditioner `P` and
step `1` on `x ↦ ⟪P x, x⟫ / 2` reaches `0` in one step, from every starting point. -/
theorem sub_symm_gradient_inner_apply_self_div_two
    (hP : ((P : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric) (x : E) :
    x - P.symm (∇ (fun y ↦ ⟪P y, y⟫_ℝ / 2) x) = 0 := by
  rw [hP.symm_gradient_inner_apply_self_div_two, sub_self]

end LinearMap.IsSymmetric
