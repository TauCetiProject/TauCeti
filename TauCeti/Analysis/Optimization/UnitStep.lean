/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.LineSearch
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Gradient.SecondOrder
import TauCeti.Analysis.InnerProductSpace.RelativeNormBound
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# The unit step near a nondegenerate minimizer

Let `f` be a `C²` function on a finite-dimensional real inner product space, and let the iterates
`x k → x⋆` of a line search method `x (k + 1) = x k + α k • p k` approach a point where
`∇ f x⋆ = 0` and the Hessian `H = D(∇ f)(x⋆)` is positive definite. If the directions `p k ≠ 0`
satisfy the Dennis–Moré type condition `‖∇ f (x k) + D(∇ f)(x k) (p k)‖ / ‖p k‖ → 0`, then the
unit step is eventually a Wolfe step for every `c₁ < 1/2` and `c₂ > 0`, and if the steps are
eventually `1` the convergence is superlinear
(`TauCeti.eventually_isWolfeStep_one_and_superlinear`).

The proof compares everything with the fixed Hessian `H`. Since `∇ f` is `C¹`, it is strictly
differentiable at `x⋆`: for every `ε > 0`, `‖∇ f y - ∇ f z - H (y - z)‖ ≤ ε ‖y - z‖` for `y`, `z`
near `x⋆`, and integrating along a segment gives the second-order bound
`f y ≤ f z + ⟪∇ f z, y - z⟫ + ⟪H (y - z), y - z⟫ / 2 + ε / 2 * ‖y - z‖²`
(`ApproximatesLinearOn.le_add_inner_gradient_add_inner_div_two`). Positive definiteness of `H`
gives `m ‖v‖² ≤ ⟪H v, v⟫` with `m > 0` (finite dimension), so `‖p k‖ ≤ (2 / m) ‖∇ f (x k)‖ → 0`,
and with `s k = ∇ f (x k) + H (p k) = o(‖p k‖)` the decrease and curvature conditions reduce to
inequalities between `⟪∇ f (x k), p k⟫ ≈ -⟪H (p k), p k⟫` and `‖p k‖²`.

## Main results

* `TauCeti.eventually_isWolfeStep_one_and_superlinear`: the unit step and the superlinear rate
  (Nocedal–Wright, Theorem 3.6, with `c₁ < 1/2`).
* `TauCeti.eventually_isWolfeStep_one_and_superlinear_of_limit_hessian`: the same conclusions
  from the condition `‖∇ f (x k) + H (p k)‖ / ‖p k‖ → 0` with the Hessian `H` at `x⋆`, to which
  the first result is reduced.

## References

* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006, Theorem 3.6,
  p. 46.
-/

public section

open Filter Topology Metric
open scoped Gradient InnerProductSpace NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Along iterates `x k → x⋆` of a `C²` function, the condition
`‖∇ f (x k) + D(∇ f)(x k) (p k)‖ / ‖p k‖ → 0` holds with the Hessian at `x⋆` in place of the
Hessian at `x k`. -/
private theorem tendsto_norm_gradient_add_div {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x p : ℕ → E}
    {xs : E} (hp : ∀ k, p k ≠ 0) (hlim : Tendsto x atTop (𝓝 xs))
    (hdir : Tendsto (fun k => ‖∇ f (x k) + fderiv ℝ (∇ f) (x k) (p k)‖ / ‖p k‖) atTop (𝓝 0)) :
    Tendsto (fun k => ‖∇ f (x k) + fderiv ℝ (∇ f) xs (p k)‖ / ‖p k‖) atTop (𝓝 0) := by
  have hHc : Tendsto (fun k ↦ ‖fderiv ℝ (∇ f) (x k) - fderiv ℝ (∇ f) xs‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1
      ((hf.contDiffAt.continuousAt_fderiv_gradient le_rfl).tendsto.comp hlim)
  refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_)
    (by simpa only [add_zero] using hdir.add hHc)
  have hpk := norm_pos_iff.2 (hp k)
  rw [div_le_iff₀ hpk, add_mul, div_mul_cancel₀ _ hpk.ne']
  have hsplit : ∇ f (x k) + fderiv ℝ (∇ f) xs (p k) = (∇ f (x k) + fderiv ℝ (∇ f) (x k) (p k)) -
      (fderiv ℝ (∇ f) (x k) - fderiv ℝ (∇ f) xs) (p k) := by
    rw [sub_apply]
    abel
  rw [hsplit]
  exact (norm_sub_le _ _).trans (add_le_add_right (ContinuousLinearMap.le_opNorm _ _) _)

/-- The directions tend to `0`: with `s k = ∇ f (x k) + H (p k) = o(‖p k‖)` and
`m ‖v‖ ≤ ‖H v‖`, eventually `‖p k‖ ≤ (2 / m) ‖∇ f (x k)‖`, and `∇ f (x k) → ∇ f x⋆ = 0`. -/
private theorem tendsto_direction_zero {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x p : ℕ → E} {xs : E}
    {m : ℝ} (hm : 0 < m) (hlim : Tendsto x atTop (𝓝 xs)) (hg : ∇ f xs = 0)
    (hH : ∀ v, m * ‖v‖ ≤ ‖fderiv ℝ (∇ f) xs v‖)
    (hs : ∀ᶠ k in atTop, ‖∇ f (x k) + fderiv ℝ (∇ f) xs (p k)‖ ≤ m / 2 * ‖p k‖) :
    Tendsto p atTop (𝓝 0) := by
  have hgrad : Tendsto (fun k ↦ ∇ f (x k)) atTop (𝓝 0) :=
    hg ▸ ((hf.continuous_gradient (by norm_num)).tendsto xs).comp hlim
  refine squeeze_zero_norm' ?_ (by simpa using (hgrad.norm.const_mul (2 / m)))
  filter_upwards [hs] with k hk
  have h1 := hH (p k)
  have h2 : ‖fderiv ℝ (∇ f) xs (p k)‖ ≤ ‖∇ f (x k) + fderiv ℝ (∇ f) xs (p k)‖ + ‖∇ f (x k)‖ := by
    simpa using norm_sub_le (∇ f (x k) + fderiv ℝ (∇ f) xs (p k)) (∇ f (x k))
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  linarith

/-- The sufficient decrease condition for the unit step from `y` along `q`, from the linear
approximation of `∇ f` by `H` on a convex set, the coercivity of `H`, and
`|⟪∇ f y, q⟫ + ⟪H q, q⟫| ≤ t ‖q‖²` with `t` small. -/
private theorem decrease_of_estimates {f : E → ℝ} {H : E →L[ℝ] E} {c₁ m : ℝ} {t : ℝ≥0}
    {s : Set E} {y q : E} (hc₁ : c₁ < 1 / 2) (hf : Differentiable ℝ f)
    (hcoer : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ) (ht : (3 / 2 - c₁) * t ≤ (1 / 2 - c₁) * m)
    (hest : ApproximatesLinearOn (∇ f) H s t) (hs : Convex ℝ s) (hy : y ∈ s) (hyq : y + q ∈ s)
    (hres : |⟪∇ f y, q⟫_ℝ + ⟪H q, q⟫_ℝ| ≤ t * ‖q‖ ^ 2) :
    f (y + q) ≤ f y + c₁ * ⟪∇ f y, q⟫_ℝ := by
  have hF := hest.le_add_inner_gradient_add_inner_div_two hs (fun x _ ↦ hf x) hyq hy
  rw [add_sub_cancel_left] at hF
  have h1 := mul_le_mul_of_nonneg_left (abs_le.1 hres).2 (by linarith : 0 ≤ 1 - c₁)
  have h2 := mul_le_mul_of_nonneg_left (hcoer q) (by linarith : 0 ≤ 1 / 2 - c₁)
  have h3 := mul_le_mul_of_nonneg_right ht (sq_nonneg ‖q‖)
  linarith

/-- The curvature condition for the unit step from `y` along `q`, from the linear approximation of
`∇ f` by `H` on a set, the coercivity of `H`, and `|⟪∇ f y, q⟫ + ⟪H q, q⟫| ≤ t ‖q‖²` with `t`
small. -/
private theorem curvature_of_estimates {f : E → ℝ} {H : E →L[ℝ] E} {c₂ m : ℝ} {t : ℝ≥0}
    {s : Set E} {y q : E} (hc₂ : 0 ≤ c₂) (hcoer : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ)
    (ht : (2 + c₂) * t ≤ c₂ * m) (hest : ApproximatesLinearOn (∇ f) H s t) (hy : y ∈ s)
    (hyq : y + q ∈ s) (hres : |⟪∇ f y, q⟫_ℝ + ⟪H q, q⟫_ℝ| ≤ t * ‖q‖ ^ 2) :
    c₂ * ⟪∇ f y, q⟫_ℝ ≤ ⟪∇ f (y + q), q⟫_ℝ := by
  have hdiff : |⟪∇ f (y + q), q⟫_ℝ - ⟪∇ f y, q⟫_ℝ - ⟪H q, q⟫_ℝ| ≤ t * ‖q‖ ^ 2 := by
    have he := hest _ hyq _ hy
    rw [add_sub_cancel_left] at he
    rw [← inner_sub_left, ← inner_sub_left, ← Real.norm_eq_abs]
    exact norm_inner_le_mul_norm_sq_of_norm_le he
  have h1 := mul_le_mul_of_nonneg_left (abs_le.1 hres).2 hc₂
  have h2 := mul_le_mul_of_nonneg_left (hcoer q) hc₂
  have h3 := mul_le_mul_of_nonneg_right ht (sq_nonneg ‖q‖)
  linarith [(abs_le.1 hres).1, (abs_le.1 hdiff).1]

/-- Part (i) of `eventually_isWolfeStep_one_and_superlinear`, from the estimates on `s k`, the
coercivity of the Hessian `H` at `x⋆`, the strict differentiability of `∇ f` at `x⋆` and the
convergence of `x k` and `x k + p k` to `x⋆`. -/
private theorem eventually_isWolfeStep_one {f : E → ℝ} {H : E →L[ℝ] E} {c₁ c₂ m : ℝ}
    {x p : ℕ → E} {xs : E} (hc₁ : c₁ < 1 / 2) (hc₂ : 0 < c₂) (hf : Differentiable ℝ f)
    (hstrict : HasStrictFDerivAt (∇ f) H xs) (hm : 0 < m)
    (hcoer : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ)
    (hs : ∀ η > 0, ∀ᶠ k in atTop, ‖∇ f (x k) + H (p k)‖ ≤ η * ‖p k‖)
    (hnear : ∀ s ∈ 𝓝 xs, ∀ᶠ k in atTop, x k ∈ s ∧ x k + p k ∈ s) :
    ∀ᶠ k in atTop, IsWolfeStep f c₁ c₂ (x k) (p k) 1 := by
  have : 0 < 1 / 2 - c₁ := by linarith
  have hb : 0 < 3 / 2 - c₁ := by linarith
  obtain ⟨t, ht, ht1, ht2⟩ : ∃ t : ℝ≥0, 0 < t ∧ (3 / 2 - c₁) * t ≤ (1 / 2 - c₁) * m ∧
      (2 + c₂) * t ≤ c₂ * m := by
    have h : 0 < min ((1 / 2 - c₁) * m / (3 / 2 - c₁)) (c₂ * m / (2 + c₂)) := by positivity
    exact ⟨⟨_, h.le⟩, h, (le_div_iff₀' hb).1 (min_le_left _ _),
      (le_div_iff₀' (by positivity)).1 (min_le_right _ _)⟩
  obtain ⟨s, hsxs, hest⟩ := hstrict.approximates_deriv_on_nhds (Or.inr ht)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hsxs
  filter_upwards [hs t ht, hnear _ (ball_mem_nhds xs hδ)] with k hsk ⟨hxk, hxpk⟩
  have hres : |⟪∇ f (x k), p k⟫_ℝ + ⟪H (p k), p k⟫_ℝ| ≤ t * ‖p k‖ ^ 2 := by
    rw [← inner_add_left, ← Real.norm_eq_abs]
    exact norm_inner_le_mul_norm_sq_of_norm_le hsk
  have hest' := hest.mono_set hball
  refine isWolfeStep_iff.2 ⟨one_pos, ?_, ?_⟩
  · rw [one_smul, mul_one]
    exact decrease_of_estimates hc₁ hf hcoer ht1 hest' (convex_ball xs δ) hxk hxpk hres
  · rw [one_smul]
    exact curvature_of_estimates hc₂.le hcoer ht2 hest' hxk hxpk hres

/-- Part (ii) of `eventually_isWolfeStep_one_and_superlinear`: with unit steps, `H` applied to the
new error `x k + p k - x⋆` is `(H (x k - x⋆) - ∇ f (x k)) + s k`, of size `o(‖x k - x⋆‖)`. -/
private theorem tendsto_superlinear {f : E → ℝ} {H : E →L[ℝ] E} {m : ℝ} {x p : ℕ → E}
    {α : ℕ → ℝ} {xs : E} (hstrict : HasStrictFDerivAt (∇ f) H xs)
    (hx : ∀ k, x (k + 1) = x k + α k • p k) (hg : ∇ f xs = 0)
    (hm : 0 < m) (hH : ∀ v, m * ‖v‖ ≤ ‖H v‖)
    (hs : ∀ η > 0, ∀ᶠ k in atTop, ‖∇ f (x k) + H (p k)‖ ≤ η * ‖p k‖)
    (hnear : ∀ s ∈ 𝓝 xs, ∀ᶠ k in atTop, x k ∈ s ∧ x k + p k ∈ s)
    (hα : ∀ᶠ k in atTop, α k = 1) :
    Tendsto (fun k => ‖x (k + 1) - xs‖ / ‖x k - xs‖) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun k ↦ ha.trans_le (by positivity),
    fun b hb ↦ ?_⟩
  obtain ⟨t, ht, ht1, ht2⟩ : ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) ≤ m / 2 ∧ (t : ℝ) ≤ b * m / 8 := by
    have h : 0 < min (m / 2) (b * m / 8) := by positivity
    exact ⟨⟨_, h.le⟩, h, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨s, hsxs, hest⟩ := hstrict.approximates_deriv_on_nhds (Or.inr ht)
  filter_upwards [hs t ht, hnear s hsxs, hα] with k hsk hxk hαk
  rw [hx k, hαk, one_smul]
  set e := x k - xs
  set e' := x k + p k - xs
  have hgrad := hest _ hxk.1 _ (mem_of_mem_nhds hsxs)
  rw [hg, sub_zero] at hgrad
  have hHe' : H e' = (H e - ∇ f (x k)) + (∇ f (x k) + H (p k)) := by
    simp only [e, e', map_sub, map_add]
    abel
  have hpe : ‖p k‖ ≤ ‖e'‖ + ‖e‖ := by
    simpa [e, e'] using norm_sub_le e' e
  have h1 := hH e'
  have h2 : ‖H e'‖ ≤ t * ‖e‖ + t * ‖p k‖ := by
    rw [hHe']
    refine (norm_add_le _ _).trans (add_le_add ?_ hsk)
    rwa [norm_sub_rev]
  have h3 := mul_le_mul_of_nonneg_left hpe t.coe_nonneg
  have h4 := mul_le_mul_of_nonneg_right ht1 (norm_nonneg e')
  have h5 := mul_le_mul_of_nonneg_right ht2 (norm_nonneg e)
  have hfin : ‖e'‖ ≤ b / 2 * ‖e‖ := le_of_mul_le_mul_left (by linarith) hm
  exact (div_le_of_le_mul₀ (norm_nonneg _) (by positivity) hfin).trans_lt (by linarith)

/-- **The unit step near a nondegenerate minimizer, with the Hessian at the limit.** Let `f` be
`C²` on a finite-dimensional space, `x (k + 1) = x k + α k • p k` with `p k ≠ 0`, `x k → x⋆`,
`∇ f x⋆ = 0`, the Hessian `H` at `x⋆` positive definite, and `‖∇ f (x k) + H (p k)‖ / ‖p k‖ → 0`.
Then the unit step is eventually a Wolfe step for `c₁ < 1/2` and `c₂ > 0`, and if `α k = 1`
eventually, the convergence is superlinear. -/
theorem eventually_isWolfeStep_one_and_superlinear_of_limit_hessian [FiniteDimensional ℝ E]
    {f : E → ℝ} {c₁ c₂ : ℝ} {x p : ℕ → E} {α : ℕ → ℝ} {xs : E} (hc₁ : c₁ < 1 / 2) (hc₂ : 0 < c₂)
    (hf : ContDiff ℝ 2 f) (hp : ∀ k, p k ≠ 0) (hx : ∀ k, x (k + 1) = x k + α k • p k)
    (hlim : Tendsto x atTop (𝓝 xs)) (hg : ∇ f xs = 0)
    (hpd : ∀ v, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ f) xs v, v⟫_ℝ)
    (hdir : Tendsto (fun k => ‖∇ f (x k) + fderiv ℝ (∇ f) xs (p k)‖ / ‖p k‖) atTop (𝓝 0)) :
    (∀ᶠ k in atTop, IsWolfeStep f c₁ c₂ (x k) (p k) 1) ∧
      ((∀ᶠ k in atTop, α k = 1) →
        Tendsto (fun k => ‖x (k + 1) - xs‖ / ‖x k - xs‖) atTop (𝓝 0)) := by
  set H := fderiv ℝ (∇ f) xs
  have hC : ContDiff ℝ 1 (∇ f) := hf.gradient_right (by norm_num)
  have hstrict : HasStrictFDerivAt (∇ f) H xs := hC.hasStrictFDerivAt one_ne_zero
  obtain ⟨m, hm, hcoer⟩ := (isCompact_singleton (x := ())).exists_pos_forall_mul_norm_sq_le
    (b := fun _ ↦ (innerSL ℝ).comp H) continuousOn_const (fun _ _ v hv ↦ by simpa using hpd v hv)
  replace hcoer : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ := by simpa using hcoer
  have hHv := H.mul_norm_le_norm_apply_of_coercive fun v ↦ by simpa using hcoer v
  have hs (η : ℝ) (hη : 0 < η) : ∀ᶠ k in atTop, ‖∇ f (x k) + H (p k)‖ ≤ η * ‖p k‖ := by
    filter_upwards [hdir.eventually (gt_mem_nhds hη)] with k hk
    exact ((div_lt_iff₀ (norm_pos_iff.2 (hp k))).1 hk).le
  have hpt := tendsto_direction_zero hf hm hlim hg hHv (hs _ (half_pos hm))
  have hnear (s : Set E) (hs : s ∈ 𝓝 xs) : ∀ᶠ k in atTop, x k ∈ s ∧ x k + p k ∈ s :=
    (hlim.eventually_mem hs).and ((add_zero xs ▸ hlim.add hpt).eventually_mem hs)
  exact ⟨eventually_isWolfeStep_one hc₁ hc₂ (hf.differentiable (by norm_num)) hstrict hm hcoer
      hs hnear,
    tendsto_superlinear hstrict hx hg hm hHv hs hnear⟩

/-- **The unit step near a nondegenerate minimizer** (Nocedal–Wright, Theorem 3.6, with
`c₁ < 1/2`). Let `f` be `C²` on a finite-dimensional space, `x (k + 1) = x k + α k • p k` with
`p k ≠ 0`, `x k → x⋆`, `∇ f x⋆ = 0`, the Hessian at `x⋆` positive definite, and
`‖∇ f (x k) + D(∇ f)(x k) (p k)‖ / ‖p k‖ → 0`. Then the unit step is eventually a Wolfe step for
`c₁ < 1/2` and `c₂ > 0`, and if `α k = 1` eventually, the convergence is superlinear. -/
theorem eventually_isWolfeStep_one_and_superlinear [FiniteDimensional ℝ E] {f : E → ℝ}
    {c₁ c₂ : ℝ} {x p : ℕ → E} {α : ℕ → ℝ} {xs : E} (hc₁ : c₁ < 1 / 2) (hc₂ : 0 < c₂)
    (hf : ContDiff ℝ 2 f) (hp : ∀ k, p k ≠ 0) (hx : ∀ k, x (k + 1) = x k + α k • p k)
    (hlim : Tendsto x atTop (𝓝 xs)) (hg : ∇ f xs = 0)
    (hpd : ∀ v, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ f) xs v, v⟫_ℝ)
    (hdir : Tendsto (fun k => ‖∇ f (x k) + fderiv ℝ (∇ f) (x k) (p k)‖ / ‖p k‖) atTop (𝓝 0)) :
    (∀ᶠ k in atTop, IsWolfeStep f c₁ c₂ (x k) (p k) 1) ∧
      ((∀ᶠ k in atTop, α k = 1) →
        Tendsto (fun k => ‖x (k + 1) - xs‖ / ‖x k - xs‖) atTop (𝓝 0)) :=
  eventually_isWolfeStep_one_and_superlinear_of_limit_hessian hc₁ hc₂ hf hp hx hlim hg hpd
    (tendsto_norm_gradient_add_div hf hp hlim hdir)

end TauCeti
