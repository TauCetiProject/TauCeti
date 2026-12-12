/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Convex.Strong

/-!
# Bregman divergences

The Bregman divergence of a function `ψ : F → ℝ` on a real normed space measures how far `ψ` lies
above its tangent hyperplane: for points `u` and `v`,

`bregmanDiv ψ u v = ψ u - ψ v - fderiv ℝ ψ v (u - v)`.

For `ψ = ‖·‖ ^ 2` on a real inner product space it is `‖u - v‖ ^ 2`, and for the negative entropy
on the probability simplex it is the Kullback–Leibler divergence whenever all coordinates of `v`
are positive. Bregman divergences are the
proximity terms of mirror descent, whose analysis rests on two facts proved here: the three-point
identity, which only uses the linearity of the derivatives, and the lower bound
`m / 2 * ‖u - v‖ ^ 2 ≤ bregmanDiv ψ u v` for an `m`-strongly convex `ψ` differentiable at `v`.

Where `ψ` is not differentiable at `v`, `fderiv ℝ ψ v` is `0` and the divergence is `ψ u - ψ v`;
the lower bound therefore asks for differentiability at `v`.

## Main definitions

* `TauCeti.bregmanDiv ψ u v`: the Bregman divergence of `ψ` from `u` to `v`.

## Main results

* `TauCeti.bregmanDiv_add_bregmanDiv`: the three-point identity
  `bregmanDiv ψ u v + bregmanDiv ψ v w = bregmanDiv ψ u w + (fderiv ℝ ψ w - fderiv ℝ ψ v) (u - v)`.
* `TauCeti.bregmanDiv_const_mul`, `TauCeti.bregmanDiv_add`: the divergence is homogeneous in `ψ`,
  and additive in `ψ` for summands differentiable at `v`.
* `StrongConvexOn.mul_norm_sub_sq_le_bregmanDiv`: the Bregman divergence of a function
  `m`-strongly convex on `K` is at least `m / 2 * ‖u - v‖ ^ 2` for `u, v ∈ K` with `ψ`
  differentiable at `v`.
* `ConvexOn.bregmanDiv_nonneg`: the Bregman divergence of a function convex on `K` is nonnegative
  for `u, v ∈ K` with `ψ` differentiable at `v`.
* `TauCeti.bregmanDiv_norm_sq`, `TauCeti.bregmanDiv_norm_sq_div_two`: the Bregman divergence of
  `‖·‖ ^ 2` is `‖u - v‖ ^ 2`, and that of `‖·‖ ^ 2 / 2` is `‖u - v‖ ^ 2 / 2`.
* `TauCeti.bregmanDiv_sum_mul_log`: the Bregman divergence of the negative entropy
  `q ↦ ∑ a, q a * log (q a)` to a point with nonzero coordinates is
  `∑ a, (u a * log (u a / v a) - u a + v a)`.

## References

* F. Orabona, *A modern introduction to online learning*, arXiv:1912.13213, Definition 6.4,
  Lemma 6.7 (the three-point identity, after Chen and Teboulle) and equation (6.4).
* S. Bubeck, *Convex optimization: algorithms and complexity*, Foundations and Trends in Machine
  Learning 8 (2015), equation (4.1).
* G. Chen and M. Teboulle, *Convergence analysis of a proximal-like minimization algorithm using
  Bregman functions*, SIAM J. Optim. 3 (1993).
-/

public section

open scoped RealInnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set F} {m : ℝ} {ψ : F → ℝ}
  {u v : F}

namespace TauCeti

/-- The **Bregman divergence** of `ψ` from `u` to `v`: the gap
`ψ u - ψ v - fderiv ℝ ψ v (u - v)` between `ψ` at `u` and its tangent hyperplane at `v`. Where `ψ`
is not differentiable at `v` the derivative is `0`, and the divergence is `ψ u - ψ v`. -/
noncomputable def bregmanDiv (ψ : F → ℝ) (u v : F) : ℝ :=
  ψ u - ψ v - fderiv ℝ ψ v (u - v)

theorem bregmanDiv_def (ψ : F → ℝ) (u v : F) :
    bregmanDiv ψ u v = ψ u - ψ v - fderiv ℝ ψ v (u - v) :=
  (rfl)

@[simp]
theorem bregmanDiv_self (ψ : F → ℝ) (u : F) : bregmanDiv ψ u u = 0 := by
  simp [bregmanDiv_def]

/-- **The three-point identity** for Bregman divergences:
`bregmanDiv ψ u v + bregmanDiv ψ v w = bregmanDiv ψ u w + (fderiv ℝ ψ w - fderiv ℝ ψ v) (u - v)`.
No differentiability is needed. -/
theorem bregmanDiv_add_bregmanDiv (ψ : F → ℝ) (u v w : F) :
    bregmanDiv ψ u v + bregmanDiv ψ v w =
      bregmanDiv ψ u w + (fderiv ℝ ψ w - fderiv ℝ ψ v) (u - v) := by
  have h : u - w = (u - v) + (v - w) := by abel
  simp only [bregmanDiv_def, sub_apply, h, map_add]
  ring

/-- The Bregman divergence is homogeneous in the function: that of `c * ψ` is `c` times that of
`ψ`. No differentiability is needed. -/
theorem bregmanDiv_const_mul (c : ℝ) (ψ : F → ℝ) (u v : F) :
    bregmanDiv (fun y ↦ c * ψ y) u v = c * bregmanDiv ψ u v := by
  have h : (fun y ↦ c * ψ y) = c • ψ := funext fun y ↦ by rw [Pi.smul_apply, smul_eq_mul]
  rw [bregmanDiv_def, bregmanDiv_def, h, fderiv_const_smul_field]
  simp only [smul_apply, smul_eq_mul, Pi.smul_apply]
  ring

/-- The Bregman divergence is additive in the function, for summands differentiable at `v`. -/
theorem bregmanDiv_add {φ : F → ℝ} (hψ : DifferentiableAt ℝ ψ v) (hφ : DifferentiableAt ℝ φ v)
    (u : F) : bregmanDiv (fun y ↦ ψ y + φ y) u v = bregmanDiv ψ u v + bregmanDiv φ u v := by
  simp only [bregmanDiv_def, fderiv_fun_add hψ hφ, add_apply]
  ring

/-- The Bregman divergence of `‖·‖ ^ 2` on a real inner product space is the squared distance. -/
@[simp]
theorem bregmanDiv_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E) :
    bregmanDiv (fun x : E ↦ ‖x‖ ^ 2) u v = ‖u - v‖ ^ 2 := by
  rw [bregmanDiv_def, fderiv_norm_sq_apply, norm_sub_sq_real]
  simp only [smul_apply, innerSL_apply_apply, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_comm u v, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- The Bregman divergence of `‖·‖ ^ 2 / 2` on a real inner product space is half the squared
distance. -/
@[simp]
theorem bregmanDiv_norm_sq_div_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : bregmanDiv (fun x : E ↦ ‖x‖ ^ 2 / 2) u v = ‖u - v‖ ^ 2 / 2 := by
  have h : (fun x : E ↦ ‖x‖ ^ 2 / 2) = fun x ↦ 2⁻¹ * ‖x‖ ^ 2 := funext fun x ↦ by ring
  rw [h, bregmanDiv_const_mul, bregmanDiv_norm_sq]
  ring

/-- The Bregman divergence of the negative entropy `q ↦ ∑ a, q a * log (q a)` on `ι → ℝ`, from `u`
to a point `v` with nonzero coordinates, is `∑ a, (u a * log (u a / v a) - u a + v a)`. When `u`
and `v` both have coordinate sum `1`, as on the probability simplex, this is the Kullback–Leibler
divergence `∑ a, u a * log (u a / v a)`. -/
theorem bregmanDiv_sum_mul_log {ι : Type*} [Fintype ι] (u : ι → ℝ) {v : ι → ℝ}
    (hv : ∀ a, v a ≠ 0) :
    bregmanDiv (fun q : ι → ℝ ↦ ∑ a, q a * Real.log (q a)) u v =
      ∑ a, (u a * Real.log (u a / v a) - u a + v a) := by
  have hd : HasFDerivAt (fun q : ι → ℝ ↦ ∑ a, q a * Real.log (q a))
      (∑ a, (Real.log (v a) + 1) • ContinuousLinearMap.proj a) v :=
    HasFDerivAt.fun_sum fun a _ ↦ by
      have h := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : ι ↦ ℝ) a v
      exact (Real.hasDerivAt_mul_log (hv a)).comp_hasFDerivAt v h
  rw [bregmanDiv_def, hd.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, Pi.sub_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rcases eq_or_ne (u a) 0 with hu | hu
  · simp only [hu, zero_mul, zero_sub]
    ring
  · rw [Real.log_div hu (hv a)]
    ring

end TauCeti

open TauCeti

/-- **The lower bound on the Bregman divergence of a strongly convex function.** If `ψ` is
`m`-strongly convex on `K`, `u, v ∈ K` and `ψ` is differentiable at `v`, then
`m / 2 * ‖u - v‖ ^ 2 ≤ bregmanDiv ψ u v`. -/
theorem StrongConvexOn.mul_norm_sub_sq_le_bregmanDiv (hψ : StrongConvexOn K m ψ) (hu : u ∈ K)
    (hv : v ∈ K) (hd : DifferentiableAt ℝ ψ v) : m / 2 * ‖u - v‖ ^ 2 ≤ bregmanDiv ψ u v := by
  have h := hψ.add_add_le_of_hasFDerivWithinAt hv hu hd.hasFDerivAt.hasFDerivWithinAt
  rw [bregmanDiv_def]
  linarith

/-- The Bregman divergence of a function convex on `K` from `u ∈ K` to a point `v ∈ K` at which it
is differentiable is nonnegative. -/
theorem ConvexOn.bregmanDiv_nonneg (hψ : ConvexOn ℝ K ψ) (hu : u ∈ K) (hv : v ∈ K)
    (hd : DifferentiableAt ℝ ψ v) : 0 ≤ bregmanDiv ψ u v := by
  simpa using (strongConvexOn_zero.2 hψ).mul_norm_sub_sq_le_bregmanDiv hu hv hd
