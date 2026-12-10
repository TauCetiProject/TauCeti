/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Inexact Newton methods

Let `E` be a Banach space and `F` a normed space, and let `f : E → F` have derivative `f' x` at
every point `x` of a ball about a zero `x⋆`, with `f'(x⋆) = A` a continuous linear equivalence.
An *inexact Newton sequence* with forcing terms `η` solves the Newton equation only up to a
relative residual: `‖f(x_k) + f'(x_k)(x_{k+1} - x_k)‖ ≤ η_k ‖f(x_k)‖`
(`TauCeti.IsInexactNewtonSeq`).

Writing `e = x - x⋆` and `x₊ = x + s`, at a point where `f'(x)` is invertible
`e₊ = f'(x)⁻¹ ((f x + f'(x) s) - (f x - f'(x) e))`. The first term is the residual of the step,
of norm at most `η ‖f x‖ ≤ η L ‖e‖`, and the second is the error of the linearization at `x`,
which is `o(e)` when `f'` is continuous at `x⋆` and `O(‖e‖²)` when `f'` is Lipschitz. Hence:

* with a Lipschitz derivative, `‖x₊ - x⋆‖ ≤ K (‖e‖ + η) ‖e‖` near `x⋆`;
* with `f'` continuous at `x⋆`, forcing terms bounded by a small `ηBar` give q-linear convergence,
  and forcing terms tending to `0` give superlinear convergence.

The forcing terms may be negative; a step with `η < 0` forces `f x = 0` and `f'(x) s = 0`.

## Main definitions

* `TauCeti.IsInexactNewtonSeq f f' η x`: `x` is an inexact Newton sequence with forcing terms `η`.

## Main results

* `TauCeti.inexactNewton_step_le`: with `f'` continuous at `x⋆`, there is `C` such that for every
  `ε > 0`, near `x⋆` every inexact Newton step with forcing term `η` has
  `‖x + s - x⋆‖ ≤ (C max η 0 + ε) ‖x - x⋆‖`.
* `TauCeti.inexactNewton_one_step`: the one-step estimate under a Lipschitz derivative.
* `TauCeti.inexactNewton_linear`: local q-linear convergence for small forcing terms.
* `TauCeti.inexactNewton_superlinear`: local superlinear convergence for forcing terms tending to
  `0`.

## References

* C. T. Kelley, *Iterative Methods for Linear and Nonlinear Equations*, SIAM, 1995: (6.1),
  p. 95, Theorem 6.1.1, p. 95, and Theorem 6.1.2, p. 96.
* J. Nocedal, S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006: (11.17) and
  Framework 11.2, p. 277, and Theorem 11.3, p. 278.

The linear-convergence statement corresponds to `exists_inexactNewton_linear_bound` of
B. Braams, `lean-NASC` (<https://github.com/bjbraams/lean-NASC>), file
`NASC/NonlinearEquations/Newton.lean`, here for maps between two spaces with a derivative given on
a ball.
-/

public section

open Asymptotics Filter Metric
open scoped Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- An **inexact Newton sequence** with forcing terms `η` (Nocedal–Wright, (11.17); Kelley, (6.1)):
the step `s_k = x_{k+1} - x_k` satisfies `‖f(x_k) + f'(x_k) s_k‖ ≤ η_k ‖f(x_k)‖`. -/
def IsInexactNewtonSeq (f : E → F) (f' : E → E →L[ℝ] F) (η : ℕ → ℝ) (x : ℕ → E) : Prop :=
  ∀ k, ‖f (x k) + f' (x k) (x (k + 1) - x k)‖ ≤ η k * ‖f (x k)‖

/-- Unfolding `TauCeti.IsInexactNewtonSeq`. -/
theorem isInexactNewtonSeq_iff {f : E → F} {f' : E → E →L[ℝ] F} {η : ℕ → ℝ} {x : ℕ → E} :
    IsInexactNewtonSeq f f' η x ↔
      ∀ k, ‖f (x k) + f' (x k) (x (k + 1) - x k)‖ ≤ η k * ‖f (x k)‖ :=
  Iff.rfl

/-- The error after an inexact Newton step: if `D` is invertible, then
`‖x + s - x⋆‖ ≤ ‖D⁻¹‖ (‖v + D s‖ + ‖v - D (x - x⋆)‖)` for every `v`, in particular for `v = f x`. -/
private theorem norm_add_sub_le_of_isInvertible {D : E →L[ℝ] F} (hD : D.IsInvertible) (v : F)
    (x s xStar : E) :
    ‖x + s - xStar‖ ≤ ‖D.inverse‖ * (‖v + D s‖ + ‖v - D (x - xStar)‖) := by
  have h : x + s - xStar = D.inverse ((v + D s) - (v - D (x - xStar))) := by
    rw [← hD.inverse_apply_self (x + s - xStar)]
    congr 1
    simp only [map_sub, map_add]
    abel
  rw [h]
  exact (D.inverse.le_opNorm _).trans (by gcongr; exact norm_sub_le _ _)

/-- The error of a Newton linearization under a Lipschitz derivative on a ball: for `x` in the
ball, `‖f x - f'(x)(x - x⋆)‖ ≤ |γ| ‖x - x⋆‖²` when `f(x⋆) = 0`. -/
private theorem norm_sub_apply_sub_le_of_lipschitz {f : E → F} {f' : E → E →L[ℝ] F} {xStar : E}
    {κ γ : ℝ} (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x)
    (hLip : ∀ x ∈ ball xStar κ, ∀ y ∈ ball xStar κ, ‖f' x - f' y‖ ≤ γ * ‖x - y‖)
    (hzero : f xStar = 0) {x : E} (hx : x ∈ ball xStar κ) :
    ‖f x - f' x (x - xStar)‖ ≤ |γ| * ‖x - xStar‖ ^ 2 := by
  have hstar : xStar ∈ ball xStar κ := mem_ball_self (pos_of_mem_ball hx)
  -- the mean value theorem for `y ↦ f y - f'(x) y` on `closedBall x ‖x⋆ - x‖ ∩ ball x⋆ κ`
  have hderiv : ∀ y ∈ closedBall x ‖xStar - x‖ ∩ ball xStar κ, HasFDerivWithinAt
      (fun y ↦ f y - f' x y) (f' y - f' x) (closedBall x ‖xStar - x‖ ∩ ball xStar κ) y :=
    fun y hy ↦ ((hf y hy.2).sub (f' x).hasFDerivAt).hasFDerivWithinAt
  have hbound : ∀ y ∈ closedBall x ‖xStar - x‖ ∩ ball xStar κ,
      ‖f' y - f' x‖ ≤ |γ| * ‖xStar - x‖ := fun y hy ↦ by
    have hy₁ := hy.1
    rw [mem_closedBall, dist_eq_norm] at hy₁
    exact (hLip y hy.2 x hx).trans ((mul_le_mul_of_nonneg_right (le_abs_self γ)
      (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left hy₁ (abs_nonneg γ)))
  have hconv : Convex ℝ (closedBall x ‖xStar - x‖ ∩ ball xStar κ) :=
    (convex_closedBall x _).inter (convex_ball xStar κ)
  have hmv := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbound
    ⟨mem_closedBall_self (norm_nonneg _), hx⟩ ⟨by rw [mem_closedBall, dist_eq_norm], hstar⟩
  calc ‖f x - f' x (x - xStar)‖ = ‖f xStar - f' x xStar - (f x - f' x x)‖ := by
        rw [← norm_neg]
        simp only [hzero, map_sub]
        congr 1
        abel
    _ ≤ |γ| * ‖xStar - x‖ * ‖xStar - x‖ := hmv
    _ = |γ| * ‖x - xStar‖ ^ 2 := by rw [norm_sub_rev]; ring

variable [CompleteSpace E]

/-- Near a zero `x⋆` with `f'(x⋆) = A` invertible and `f'` continuous at `x⋆`, the derivative is
invertible with inverse bounded by `M`, `‖f x‖ ≤ L ‖x - x⋆‖`, and the linearization error
`f x - f'(x)(x - x⋆)` is at most `ε ‖x - x⋆‖`, for any `ε > 0`. -/
private theorem eventually_inexactNewton_bounds {f : E → F} {f' : E → E →L[ℝ] F} {xStar : E}
    {κ : ℝ} (A : E ≃L[ℝ] F) (hκ : 0 < κ) (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x)
    (hf' : ContinuousAt f' xStar) (hzero : f xStar = 0) (hA : f' xStar = (A : E →L[ℝ] F)) :
    ∃ M > 0, ∃ L ≥ 0, ∀ ε > 0, ∀ᶠ x in 𝓝 xStar, (f' x).IsInvertible ∧ ‖(f' x).inverse‖ ≤ M ∧
      ‖f x‖ ≤ L * ‖x - xStar‖ ∧ ‖f x - f' x (x - xStar)‖ ≤ ε * ‖x - xStar‖ := by
  have hinv : (f' xStar).IsInvertible := ⟨A, hA.symm⟩
  have hd : HasFDerivAt f (f' xStar) xStar := hf xStar (mem_ball_self hκ)
  have hcont : ContinuousAt (fun x ↦ (f' x).inverse) xStar :=
    (hinv.contDiffAt_map_inverse (n := 0)).continuousAt.comp hf'
  refine ⟨‖(f' xStar).inverse‖ + 1, by positivity, ‖f' xStar‖ + 1, by positivity,
    fun ε hε ↦ ?_⟩
  -- the linearization error `f x - f'(x)(x - x⋆)` is `o(x - x⋆)`
  have hlin : (fun x ↦ (f' x - f' xStar) (x - xStar)) =o[𝓝 xStar] (fun x ↦ x - xStar) := by
    refine isLittleO_iff.2 fun c hc ↦ ?_
    filter_upwards [Metric.tendsto_nhds.1 hf' c hc] with x hx
    rw [dist_eq_norm] at hx
    exact ((f' x - f' xStar).le_opNorm _).trans (by gcongr)
  have hr : (fun x ↦ f x - f' x (x - xStar)) =o[𝓝 xStar] (fun x ↦ x - xStar) :=
    (hd.isLittleO.sub hlin).congr_left fun x ↦ by
      simp only [hzero, sub_apply, sub_zero]
      abel
  filter_upwards [hf'.eventually hinv.eventually_nhds,
    hcont.norm.eventually_le_const (lt_add_one _), hd.isLittleO.def one_pos, hr.def hε]
    with x hx hxM hxf hxr
  refine ⟨hx, hxM, ?_, hxr⟩
  calc ‖f x‖ = ‖(f x - f xStar - f' xStar (x - xStar)) + f' xStar (x - xStar)‖ := by
        rw [hzero, sub_zero, sub_add_cancel]
    _ ≤ 1 * ‖x - xStar‖ + ‖f' xStar‖ * ‖x - xStar‖ :=
        norm_add_le_of_le hxf ((f' xStar).le_opNorm _)
    _ = (‖f' xStar‖ + 1) * ‖x - xStar‖ := by ring

/-- **The inexact Newton step near a nondegenerate zero.** Let `f` have derivative `f' x` on a
ball about `x⋆`, with `f'` continuous at `x⋆`, `f(x⋆) = 0` and `f'(x⋆) = A` invertible. There is
`C ≥ 0` such that for every `ε > 0` there is `δ > 0` with
`‖x + s - x⋆‖ ≤ (C max η 0 + ε) ‖x - x⋆‖` whenever `x ∈ B(x⋆, δ)` and
`‖f x + f'(x) s‖ ≤ η ‖f x‖`. -/
theorem inexactNewton_step_le {f : E → F} {f' : E → E →L[ℝ] F} {xStar : E} {κ : ℝ}
    (A : E ≃L[ℝ] F) (hκ : 0 < κ) (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x)
    (hf' : ContinuousAt f' xStar) (hzero : f xStar = 0) (hA : f' xStar = (A : E →L[ℝ] F)) :
    ∃ C ≥ 0, ∀ ε > 0, ∃ δ > 0, ∀ x ∈ ball xStar δ, ∀ (s : E) (η : ℝ),
      ‖f x + f' x s‖ ≤ η * ‖f x‖ → ‖x + s - xStar‖ ≤ (C * max η 0 + ε) * ‖x - xStar‖ := by
  obtain ⟨M, hM, L, hL, hev⟩ := eventually_inexactNewton_bounds A hκ hf hf' hzero hA
  refine ⟨M * L, by positivity, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hev (ε / M) (by positivity))
  refine ⟨δ, hδ, fun x hx s η hs ↦ ?_⟩
  obtain ⟨hinv, hxM, hxf, hxr⟩ := hball x hx
  have hη := hs.trans (mul_le_mul_of_nonneg_right (le_max_left η 0) (norm_nonneg (f x)))
  calc ‖x + s - xStar‖ ≤ ‖(f' x).inverse‖ * (‖f x + f' x s‖ + ‖f x - f' x (x - xStar)‖) :=
        norm_add_sub_le_of_isInvertible hinv _ _ _ _
    _ ≤ M * (max η 0 * (L * ‖x - xStar‖) + ε / M * ‖x - xStar‖) := by
        gcongr
        exact hη.trans (mul_le_mul_of_nonneg_left hxf (le_max_right _ _))
    _ = (M * L * max η 0 + ε) * ‖x - xStar‖ := by
        field_simp

/-- **The one-step estimate of inexact Newton** (Kelley, Theorem 6.1.1). Let `f` have derivative
`f' x` on a ball about `x⋆`, with `f'` Lipschitz there, `f(x⋆) = 0` and `f'(x⋆) = A` invertible.
There are `δ > 0` and `K` with `‖x + s - x⋆‖ ≤ K (‖x - x⋆‖ + η) ‖x - x⋆‖` whenever
`x ∈ B(x⋆, δ)` and `‖f x + f'(x) s‖ ≤ η ‖f x‖`. -/
theorem inexactNewton_one_step {f : E → F} {f' : E → E →L[ℝ] F} {xStar : E} {κ γ : ℝ}
    (A : E ≃L[ℝ] F) (hκ : 0 < κ) (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x)
    (hLip : ∀ x ∈ ball xStar κ, ∀ y ∈ ball xStar κ, ‖f' x - f' y‖ ≤ γ * ‖x - y‖)
    (hzero : f xStar = 0) (hA : f' xStar = (A : E →L[ℝ] F)) :
    ∃ δ > 0, ∃ K, ∀ x ∈ ball xStar δ, ∀ (s : E) (η : ℝ), ‖f x + f' x s‖ ≤ η * ‖f x‖ →
      ‖x + s - xStar‖ ≤ K * (‖x - xStar‖ + η) * ‖x - xStar‖ := by
  -- a Lipschitz derivative is continuous at `x⋆`
  have hf' : ContinuousAt f' xStar := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ ↦
      norm_nonneg _) ?_ (by simpa using (tendsto_norm_sub_self xStar).const_mul γ))
    filter_upwards [ball_mem_nhds xStar hκ] with x hx
    exact hLip x hx xStar (mem_ball_self hκ)
  obtain ⟨M, hM, L, hL, hev⟩ := eventually_inexactNewton_bounds A hκ hf hf' hzero hA
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hev 1 one_pos)
  refine ⟨min (min δ₁ κ) (1 / (M * |γ| + 1)), by positivity, M * (L + |γ|), fun x hx s η hs ↦ ?_⟩
  have hx₁ : x ∈ ball xStar δ₁ := ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hx
  have hxκ : x ∈ ball xStar κ := ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hx
  have hxs : ‖x - xStar‖ < 1 / (M * |γ| + 1) :=
    (mem_ball_iff_norm.1 hx).trans_le (min_le_right _ _)
  obtain ⟨hinv, hxM, hxf, -⟩ := hball x hx₁
  have hr := norm_sub_apply_sub_le_of_lipschitz hf hLip hzero hxκ
  -- `‖x₊ - x⋆‖ ≤ M (‖f x + f'(x) s‖ + |γ| ‖e‖²)`, and the same with `s = 0`
  have key (t : E) : ‖x + t - xStar‖ ≤ M * (‖f x + f' x t‖ + |γ| * ‖x - xStar‖ ^ 2) :=
    (norm_add_sub_le_of_isInvertible hinv _ _ _ _).trans (by gcongr)
  rcases le_or_gt 0 η with hη | hη
  · calc ‖x + s - xStar‖ ≤ M * (η * (L * ‖x - xStar‖) + |γ| * ‖x - xStar‖ ^ 2) :=
          (key s).trans (by gcongr; exact hs.trans (mul_le_mul_of_nonneg_left hxf hη))
      _ ≤ M * (L + |γ|) * (‖x - xStar‖ + η) * ‖x - xStar‖ := by
          have := norm_nonneg (x - xStar)
          have := abs_nonneg γ
          nlinarith [mul_nonneg (mul_nonneg hM.le hη) this, mul_nonneg hM.le hL]
  -- a negative forcing term forces `f x = 0`, hence `x = x⋆`, and a zero step
  have hfx : f x = 0 := by
    by_contra h
    exact (norm_nonneg _).not_gt
      (hs.trans_lt (mul_neg_of_neg_of_pos hη (norm_pos_iff.2 h)))
  have he : ‖x - xStar‖ ≤ M * |γ| * ‖x - xStar‖ ^ 2 := by
    simpa [hfx, mul_assoc] using key 0
  have he0 : x - xStar = 0 := by
    by_contra h
    have hpos := norm_pos_iff.2 h
    have : M * |γ| * ‖x - xStar‖ < 1 := by
      rw [lt_div_iff₀ (by positivity)] at hxs
      nlinarith [abs_nonneg γ]
    nlinarith
  have hres : ‖f x + f' x s‖ ≤ 0 := by simpa [hfx] using hs
  have h0 := key s
  rw [he0, norm_zero] at h0 ⊢
  nlinarith [norm_nonneg (f x + f' x s)]

/-- **Local linear convergence of inexact Newton** (Nocedal–Wright, Theorem 11.3(i); Kelley,
Theorem 6.1.2). Let `f` have derivative `f' x` on a ball about `x⋆`, with `f'` continuous at `x⋆`,
`f(x⋆) = 0` and `f'(x⋆) = A` invertible. There are `ηBar > 0`, `δ > 0` and `q < 1` such that every
inexact Newton sequence with forcing terms `η_k ≤ ηBar` starting in `B(x⋆, δ)` stays there,
contracts its error by `q` at every step, and converges to `x⋆`. -/
theorem inexactNewton_linear {f : E → F} {f' : E → E →L[ℝ] F} {xStar : E} {κ : ℝ}
    (A : E ≃L[ℝ] F) (hκ : 0 < κ) (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x)
    (hf' : ContinuousAt f' xStar) (hzero : f xStar = 0) (hA : f' xStar = (A : E →L[ℝ] F)) :
    ∃ ηBar > 0, ∃ δ > 0, ∃ q < 1, ∀ (η : ℕ → ℝ) (x : ℕ → E), x 0 ∈ ball xStar δ →
      (∀ k, η k ≤ ηBar) → IsInexactNewtonSeq f f' η x →
      (∀ k, x k ∈ ball xStar δ ∧ ‖x (k + 1) - xStar‖ ≤ q * ‖x k - xStar‖) ∧
      Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨C, hC, hstep⟩ := inexactNewton_step_le A hκ hf hf' hzero hA
  obtain ⟨δ, hδ, hball⟩ := hstep 4⁻¹ (by norm_num)
  refine ⟨(4 * (C + 1))⁻¹, by positivity, δ, hδ, 2⁻¹, by norm_num, fun η x hx₀ hη hx ↦ ?_⟩
  -- from a point of the ball, a step halves the error
  have hhalf (k : ℕ) (hk : x k ∈ ball xStar δ) : ‖x (k + 1) - xStar‖ ≤ 2⁻¹ * ‖x k - xStar‖ := by
    have hηk : C * max (η k) 0 ≤ C * (4 * (C + 1))⁻¹ :=
      mul_le_mul_of_nonneg_left (max_le (hη k) (by positivity)) hC
    have hC4 : C * (4 * (C + 1))⁻¹ ≤ 4⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    have h := hball (x k) hk _ (η k) (hx k)
    rw [add_sub_cancel] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hseq (k : ℕ) : x k ∈ ball xStar δ ∧ ‖x k - xStar‖ ≤ 2⁻¹ ^ k * ‖x 0 - xStar‖ := by
    induction k with
    | zero => simpa using hx₀
    | succ k ih =>
      have h := hhalf k ih.1
      refine ⟨mem_ball_iff_norm.2 (lt_of_le_of_lt ?_ (mem_ball_iff_norm.1 ih.1)), ?_⟩
      · linarith [norm_nonneg (x k - xStar)]
      · rw [pow_succ]
        linarith [ih.2]
  refine ⟨fun k ↦ ⟨(hseq k).1, hhalf k (hseq k).1⟩, ?_⟩
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ (hseq k).2) ?_)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num)).mul_const ‖x 0 - xStar‖

/-- **Local superlinear convergence of inexact Newton** (Nocedal–Wright, Theorem 11.3(ii);
Kelley, Theorem 6.1.2). Under the hypotheses of `TauCeti.inexactNewton_linear` there are
`ηBar > 0` and `δ > 0` such that every inexact Newton sequence starting in `B(x⋆, δ)` whose forcing
terms are bounded by `ηBar` and tend to `0` converges to `x⋆` superlinearly:
`x_{k+1} - x⋆ = o(x_k - x⋆)`. -/
theorem inexactNewton_superlinear {f : E → F} {f' : E → E →L[ℝ] F} {xStar : E} {κ : ℝ}
    (A : E ≃L[ℝ] F) (hκ : 0 < κ) (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x)
    (hf' : ContinuousAt f' xStar) (hzero : f xStar = 0) (hA : f' xStar = (A : E →L[ℝ] F)) :
    ∃ ηBar > 0, ∃ δ > 0, ∀ (η : ℕ → ℝ) (x : ℕ → E), x 0 ∈ ball xStar δ →
      (∀ k, η k ≤ ηBar) → Tendsto η atTop (𝓝 0) → IsInexactNewtonSeq f f' η x →
      Tendsto x atTop (𝓝 xStar) ∧
      (fun k ↦ x (k + 1) - xStar) =o[atTop] (fun k ↦ x k - xStar) := by
  obtain ⟨ηBar, hηBar, δ, hδ, _q, -, hlin⟩ := inexactNewton_linear A hκ hf hf' hzero hA
  obtain ⟨C, -, hstep⟩ := inexactNewton_step_le A hκ hf hf' hzero hA
  refine ⟨ηBar, hηBar, δ, hδ, fun η x hx₀ hη hηt hx ↦ ?_⟩
  have htend := (hlin η x hx₀ hη hx).2
  refine ⟨htend, isLittleO_iff.2 fun ε hε ↦ ?_⟩
  obtain ⟨δ', hδ', hball⟩ := hstep (ε / 2) (by positivity)
  -- eventually the iterates lie in `B(x⋆, δ')` and `C max η_k 0 ≤ ε / 2`
  have hηt' : Tendsto (fun k ↦ C * max (η k) 0) atTop (𝓝 0) := by
    simpa using (hηt.max (tendsto_const_nhds (x := (0 : ℝ)))).const_mul C
  filter_upwards [htend (ball_mem_nhds xStar hδ'), hηt' (Iic_mem_nhds (half_pos hε))]
    with k hk hηk
  have h := hball (x k) hk _ (η k) (hx k)
  rw [add_sub_cancel] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith [Set.mem_Iic.1 hηk]) (norm_nonneg _))

end TauCeti
