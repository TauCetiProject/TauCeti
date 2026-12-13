/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.LineSearch
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.Gradient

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
differentiable at `x⋆`: `‖∇ f y - ∇ f z - H (y - z)‖ ≤ ε ‖y - z‖` for `y`, `z` near `x⋆`, and
integrating along a segment gives the second-order bound
`f y ≤ f z + ⟪∇ f z, y - z⟫ + ⟪H (y - z), y - z⟫ / 2 + ε ‖y - z‖²`. Positive definiteness of `H`
gives `m ‖v‖² ≤ ⟪H v, v⟫` with `m > 0` (finite dimension), so `‖p k‖ ≤ (2 / m) ‖∇ f (x k)‖ → 0`,
and with `s k = ∇ f (x k) + H (p k) = o(‖p k‖)` the decrease and curvature conditions reduce to
inequalities between `⟪∇ f (x k), p k⟫ ≈ -⟪H (p k), p k⟫` and `‖p k‖²`.

## Main results

* `ContinuousLinearMap.exists_pos_mul_norm_sq_le_inner_of_pos`: in finite dimension, an operator
  with a positive quadratic form is coercive.
* `TauCeti.le_add_inner_add_inner_div_two_of_norm_gradient_sub_le`: a second-order upper bound
  for `f` from a first-order estimate of its gradient on a convex set.
* `TauCeti.exists_pos_forall_norm_gradient_sub_le`: the gradient of a `C²` function is strictly
  differentiable, uniformly near any point.
* `TauCeti.eventually_isWolfeStep_one_and_superlinear`: the unit step and the superlinear rate
  (Nocedal–Wright, Theorem 3.6, with `c₁ < 1/2`).

## References

* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006, Theorem 3.6,
  p. 46.
-/

public section

open Filter Topology Metric
open scoped Gradient InnerProductSpace

/-- **Coercivity in finite dimension.** On a finite-dimensional real inner product space, an
operator with `0 < ⟪T v, v⟫` for every `v ≠ 0` satisfies `m ‖v‖² ≤ ⟪T v, v⟫` for some `m > 0`:
the quadratic form attains a positive minimum on the unit sphere. -/
theorem ContinuousLinearMap.exists_pos_mul_norm_sq_le_inner_of_pos {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {T : E →L[ℝ] E}
    (hT : ∀ v, v ≠ 0 → 0 < ⟪T v, v⟫_ℝ) : ∃ m > 0, ∀ v, m * ‖v‖ ^ 2 ≤ ⟪T v, v⟫_ℝ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨1, one_pos, fun v ↦ by simp [Subsingleton.elim v 0]⟩
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one)
    (by fun_prop : Continuous fun v : E ↦ ⟪T v, v⟫_ℝ).continuousOn
  have hu1 : ‖u‖ = 1 := by simpa using hu
  refine ⟨⟪T u, u⟫_ℝ, hT u (norm_ne_zero_iff.1 (by rw [hu1]; exact one_ne_zero)), fun v ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hw : ‖v‖⁻¹ • v ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvpos.ne']
  have h : ⟪T u, u⟫_ℝ ≤ ⟪T (‖v‖⁻¹ • v), ‖v‖⁻¹ • v⟫_ℝ := hmin hw
  rw [map_smul, real_inner_smul_left, real_inner_smul_right] at h
  have hsq : ‖v‖ ^ 2 * (‖v‖⁻¹ * (‖v‖⁻¹ * ⟪T v, v⟫_ℝ)) = ⟪T v, v⟫_ℝ := by
    field_simp
  calc ⟪T u, u⟫_ℝ * ‖v‖ ^ 2 ≤ (‖v‖⁻¹ * (‖v‖⁻¹ * ⟪T v, v⟫_ℝ)) * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = ⟪T v, v⟫_ℝ := by rw [mul_comm, hsq]

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Second-order upper bound from a gradient estimate.** If on a convex set `s` the gradient of
a differentiable `f` satisfies `‖∇ f y - ∇ f z - H (y - z)‖ ≤ ε ‖y - z‖`, then
`f y ≤ f z + ⟪∇ f z, y - z⟫ + ⟪H (y - z), y - z⟫ / 2 + ε ‖y - z‖²` on `s`. -/
theorem le_add_inner_add_inner_div_two_of_norm_gradient_sub_le {f : E → ℝ} {H : E →L[ℝ] E}
    {s : Set E} {ε : ℝ} (hf : Differentiable ℝ f) (hs : Convex ℝ s)
    (hH : ∀ y ∈ s, ∀ z ∈ s, ‖∇ f y - ∇ f z - H (y - z)‖ ≤ ε * ‖y - z‖) {y z : E} (hy : y ∈ s)
    (hz : z ∈ s) :
    f y ≤ f z + ⟪∇ f z, y - z⟫_ℝ + ⟪H (y - z), y - z⟫_ℝ / 2 + ε * ‖y - z‖ ^ 2 := by
  set d := y - z
  rcases eq_or_ne d 0 with hd | hd
  · rw [hd, inner_zero_right, map_zero, inner_zero_left, norm_zero, sub_eq_zero.1 hd]
    simp
  have hε : 0 ≤ ε := by
    have h := (norm_nonneg _).trans (hH y hy z hz)
    exact le_of_mul_le_mul_right (by simpa using h) (norm_pos_iff.2 hd)
  -- `φ t = f (z + t d) - t ⟪∇ f z, d⟫ - (t² / 2) ⟪H d, d⟫` has derivative
  -- `⟪∇ f (z + t d) - ∇ f z - H (t d), d⟫`, of size at most `ε ‖d‖²` for `t ∈ [0, 1]`
  let φ : ℝ → ℝ := fun t ↦ f (z + t • d) - t * ⟪∇ f z, d⟫_ℝ - t ^ 2 / 2 * ⟪H d, d⟫_ℝ
  have hseg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : z + t • d ∈ s := by
    have := hs.add_smul_sub_mem hz hy ht
    simpa [d] using this
  have hderiv (t : ℝ) : HasDerivAt φ
      (⟪∇ f (z + t • d) - ∇ f z - H ((z + t • d) - z), d⟫_ℝ) t := by
    have hline : HasDerivAt (fun t : ℝ ↦ z + t • d) d t :=
      ((hasDerivAt_id t).smul_const d).const_add z |>.congr_deriv (one_smul ℝ d)
    have hcomp := ((hf (z + t • d)).hasGradientAt.hasFDerivAt).comp_hasDerivAt t hline
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 * ⟪H d, d⟫_ℝ) (t * ⟪H d, d⟫_ℝ) t := by
      convert ((hasDerivAt_pow 2 t).div_const 2).mul_const ⟪H d, d⟫_ℝ using 1
      simp only [Nat.cast_ofNat]
      ring
    convert (hcomp.sub ((hasDerivAt_id t).mul_const ⟪∇ f z, d⟫_ℝ)).sub hsq using 1
    · rfl
    rw [add_sub_cancel_left, map_smul, inner_sub_left, inner_sub_left, inner_smul_left,
      InnerProductSpace.toDual_apply_apply, RCLike.conj_to_real, one_mul]
  have hbound (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
      ‖⟪∇ f (z + t • d) - ∇ f z - H ((z + t • d) - z), d⟫_ℝ‖ ≤ ε * ‖d‖ ^ 2 := by
    have hts := hseg t (Set.Ico_subset_Icc_self ht)
    calc _ ≤ ‖∇ f (z + t • d) - ∇ f z - H ((z + t • d) - z)‖ * ‖d‖ := norm_inner_le_norm _ _
      _ ≤ ε * ‖(z + t • d) - z‖ * ‖d‖ := by gcongr; exact hH _ hts z hz
      _ ≤ ε * ‖d‖ * ‖d‖ := by
          gcongr
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
          exact mul_le_of_le_one_left (norm_nonneg d) ht.2.le
      _ = ε * ‖d‖ ^ 2 := by ring
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t _ ↦ (hderiv t).hasDerivWithinAt) hbound 1 (Set.right_mem_Icc.2 zero_le_one)
  have h1 : φ 1 = f y - ⟪∇ f z, d⟫_ℝ - ⟪H d, d⟫_ℝ / 2 := by simp [φ, d]; ring
  have h0 : φ 0 = f z := by simp [φ]
  rw [h1, h0, Real.norm_eq_abs, sub_zero, mul_one] at hmvt
  linarith [le_abs_self (f y - ⟪∇ f z, d⟫_ℝ - ⟪H d, d⟫_ℝ / 2 - f z)]

/-- **Strict differentiability of the gradient.** For a `C²` function, near any point `x⋆` the
gradient is approximated by the Hessian `H = D(∇ f)(x⋆)` uniformly in both arguments:
`‖∇ f y - ∇ f z - H (y - z)‖ ≤ ε ‖y - z‖` on a ball around `x⋆`. -/
theorem exists_pos_forall_norm_gradient_sub_le {f : E → ℝ} (hf : ContDiff ℝ 2 f) (xs : E) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ y ∈ ball xs δ, ∀ z ∈ ball xs δ,
      ‖∇ f y - ∇ f z - fderiv ℝ (∇ f) xs (y - z)‖ ≤ ε * ‖y - z‖ := by
  have hC : ContDiff ℝ 1 (∇ f) := hf.gradient_right (by norm_num)
  have hCa : ContDiffAt ℝ 1 (∇ f) xs := hC.contDiffAt
  have hstrict : HasStrictFDerivAt (∇ f) (fderiv ℝ (∇ f) xs) xs :=
    hCa.hasStrictFDerivAt (hC.differentiable one_ne_zero xs).hasFDerivAt one_ne_zero
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (hstrict.isLittleO.def hε)
  refine ⟨δ, hδ, fun y hy z hz ↦ h (y := (y, z)) ?_⟩
  rw [Prod.dist_eq]
  exact max_lt hy hz


omit [CompleteSpace E] in
/-- A coercive operator bounds the norm below: `m ‖v‖² ≤ ⟪T v, v⟫` gives `m ‖v‖ ≤ ‖T v‖`. -/
private theorem mul_norm_le_norm_apply {T : E →L[ℝ] E} {m : ℝ}
    (hT : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪T v, v⟫_ℝ) (v : E) : m * ‖v‖ ≤ ‖T v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have h := (hT v).trans (real_inner_le_norm (T v) v)
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  nlinarith

/-- Along iterates `x k → x⋆` of a `C²` function, the condition
`‖∇ f (x k) + D(∇ f)(x k) (p k)‖ / ‖p k‖ → 0` holds with the Hessian at `x⋆` in place of the
Hessian at `x k`. -/
private theorem eventually_norm_gradient_add_le {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x p : ℕ → E}
    {xs : E} (hp : ∀ k, p k ≠ 0) (hlim : Tendsto x atTop (𝓝 xs))
    (hdir : Tendsto (fun k => ‖∇ f (x k) + fderiv ℝ (∇ f) (x k) (p k)‖ / ‖p k‖) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, ‖∇ f (x k) + fderiv ℝ (∇ f) xs (p k)‖ ≤ η * ‖p k‖ := by
  have hHc : Tendsto (fun k ↦ fderiv ℝ (∇ f) (x k)) atTop (𝓝 (fderiv ℝ (∇ f) xs)) :=
    (((hf.gradient_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).tendsto
      xs).comp hlim
  filter_upwards [hdir.eventually (gt_mem_nhds (half_pos hη)),
    hHc.eventually (closedBall_mem_nhds _ (half_pos hη))] with k h1 h2
  have hpk : 0 < ‖p k‖ := norm_pos_iff.2 (hp k)
  rw [div_lt_iff₀ hpk] at h1
  rw [dist_eq_norm, norm_sub_rev] at h2
  have hsplit : ∇ f (x k) + fderiv ℝ (∇ f) xs (p k) = (∇ f (x k) + fderiv ℝ (∇ f) (x k) (p k)) +
      (fderiv ℝ (∇ f) xs - fderiv ℝ (∇ f) (x k)) (p k) := by
    rw [sub_apply]
    abel
  have h3 := (fderiv ℝ (∇ f) xs - fderiv ℝ (∇ f) (x k)).le_opNorm (p k)
  rw [hsplit]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ η / 2 * ‖p k‖ + η / 2 * ‖p k‖ :=
        add_le_add h1.le (h3.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)))
    _ = η * ‖p k‖ := by ring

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

/-- The sufficient decrease condition for the unit step from `y` along `q`, from the second-order
bound of `f` around `H` on a ball, the coercivity of `H`, and `‖∇ f y + H q‖ ≤ t ‖q‖` with `t`
small. -/
private theorem decrease_of_estimates {f : E → ℝ} {H : E →L[ℝ] E} {c₁ m t δ : ℝ} {xs y q : E}
    (hc₁ : c₁ < 1 / 2) (hf : Differentiable ℝ f) (hcoer : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ)
    (hm : 0 < m) (ht : (2 * (1 / 2 - c₁) + 3) * t ≤ (1 / 2 - c₁) * m)
    (hest : ∀ y ∈ ball xs δ, ∀ z ∈ ball xs δ, ‖∇ f y - ∇ f z - H (y - z)‖ ≤ t * ‖y - z‖)
    (hy : y ∈ ball xs δ) (hyq : y + q ∈ ball xs δ) (hs : ‖∇ f y + H q‖ ≤ t * ‖q‖) :
    f (y + q) ≤ f y + c₁ * ⟪∇ f y, q⟫_ℝ := by
  have hF := le_add_inner_add_inner_div_two_of_norm_gradient_sub_le hf (convex_ball xs δ) hest
    hyq hy
  rw [add_sub_cancel_left] at hF
  have hS : |⟪∇ f y + H q, q⟫_ℝ| ≤ t * ‖q‖ ^ 2 := (abs_real_inner_le_norm _ _).trans (by
    rw [sq, ← mul_assoc]; gcongr)
  have hG : ⟪∇ f y, q⟫_ℝ = ⟪∇ f y + H q, q⟫_ℝ - ⟪H q, q⟫_ℝ := by rw [inner_add_left]; ring
  rw [hG] at hF ⊢
  have h1 : (1 - c₁) * ⟪∇ f y + H q, q⟫_ℝ ≤ (1 - c₁) * (t * ‖q‖ ^ 2) :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans hS) (by linarith)
  have h2 : (1 / 2 - c₁) * (m * ‖q‖ ^ 2) ≤ (1 / 2 - c₁) * ⟪H q, q⟫_ℝ :=
    mul_le_mul_of_nonneg_left (hcoer q) (by linarith)
  have ham : 0 ≤ (1 / 2 - c₁) * m := mul_nonneg (by linarith) hm.le
  have h3 : 0 ≤ ((1 / 2 - c₁) * m - (2 * (1 / 2 - c₁) + 3) / 2 * t) * ‖q‖ ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  nlinarith

/-- The curvature condition for the unit step from `y` along `q`, from the gradient estimate
around `H` on a ball, the coercivity of `H`, and `‖∇ f y + H q‖ ≤ t ‖q‖` with `t` small. -/
private theorem curvature_of_estimates {f : E → ℝ} {H : E →L[ℝ] E} {c₂ m t δ : ℝ} {xs y q : E}
    (hc₂ : 0 < c₂) (hcoer : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ) (ht1 : t ≤ m / 2)
    (ht3 : 4 * t ≤ c₂ * m)
    (hest : ∀ y ∈ ball xs δ, ∀ z ∈ ball xs δ, ‖∇ f y - ∇ f z - H (y - z)‖ ≤ t * ‖y - z‖)
    (hy : y ∈ ball xs δ) (hyq : y + q ∈ ball xs δ) (hs : ‖∇ f y + H q‖ ≤ t * ‖q‖) :
    c₂ * ⟪∇ f y, q⟫_ℝ ≤ ⟪∇ f (y + q), q⟫_ℝ := by
  have he := hest _ hyq _ hy
  rw [add_sub_cancel_left] at he
  have hS : |⟪∇ f y + H q, q⟫_ℝ| ≤ t * ‖q‖ ^ 2 := (abs_real_inner_le_norm _ _).trans (by
    rw [sq, ← mul_assoc]; gcongr)
  -- `∇ f (y + q) = (∇ f y + H q) + e` with `‖e‖ ≤ t ‖q‖`
  have hR : ⟪∇ f y + H q, q⟫_ℝ - t * ‖q‖ ^ 2 ≤ ⟪∇ f (y + q), q⟫_ℝ := by
    have h := (abs_real_inner_le_norm (∇ f (y + q) - ∇ f y - H q) q).trans
      (mul_le_mul_of_nonneg_right he (norm_nonneg q))
    have hsplit : ⟪∇ f (y + q), q⟫_ℝ =
        ⟪∇ f y + H q, q⟫_ℝ + ⟪∇ f (y + q) - ∇ f y - H q, q⟫_ℝ := by
      simp only [inner_sub_left, inner_add_left]
      ring
    rw [hsplit]
    have := neg_abs_le ⟪∇ f (y + q) - ∇ f y - H q, q⟫_ℝ
    nlinarith
  have hG : ⟪∇ f y, q⟫_ℝ = ⟪∇ f y + H q, q⟫_ℝ - ⟪H q, q⟫_ℝ := by rw [inner_add_left]; ring
  rw [hG]
  have h1 : c₂ * ⟪∇ f y + H q, q⟫_ℝ ≤ c₂ * (t * ‖q‖ ^ 2) :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans hS) hc₂.le
  have h2 : c₂ * (m * ‖q‖ ^ 2) ≤ c₂ * ⟪H q, q⟫_ℝ := mul_le_mul_of_nonneg_left (hcoer q) hc₂.le
  have h3 : 0 ≤ (c₂ * m - 4 * t) * ‖q‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h4 : 0 ≤ c₂ * ((m / 2 - t) * ‖q‖ ^ 2) :=
    mul_nonneg hc₂.le (mul_nonneg (by linarith) (sq_nonneg _))
  have h5 : -(t * ‖q‖ ^ 2) ≤ ⟪∇ f y + H q, q⟫_ℝ := (neg_le_neg hS).trans (neg_abs_le _)
  nlinarith

/-- Part (i) of `eventually_isWolfeStep_one_and_superlinear`, from the estimates on `s k`, the
coercivity of the Hessian `H` at `x⋆` and the convergence of `x k` and `x k + p k` to `x⋆`. -/
private theorem eventually_isWolfeStep_one {f : E → ℝ} {c₁ c₂ m : ℝ} {x p : ℕ → E} {xs : E}
    (hc₁ : c₁ < 1 / 2) (hc₂ : 0 < c₂) (hf : ContDiff ℝ 2 f) (hm : 0 < m)
    (hcoer : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ f) xs v, v⟫_ℝ)
    (hs : ∀ η > 0, ∀ᶠ k in atTop, ‖∇ f (x k) + fderiv ℝ (∇ f) xs (p k)‖ ≤ η * ‖p k‖)
    (hball : ∀ δ > 0, ∀ᶠ k in atTop, x k ∈ ball xs δ ∧ x k + p k ∈ ball xs δ) :
    ∀ᶠ k in atTop, IsWolfeStep f c₁ c₂ (x k) (p k) 1 := by
  set t := min (m / 2) (min ((1 / 2 - c₁) * m / (2 * (1 / 2 - c₁) + 3)) (c₂ * m / 4))
    with ht_def
  have ht : 0 < t := lt_min (half_pos hm) (lt_min (by positivity) (by positivity))
  have ht2 : (2 * (1 / 2 - c₁) + 3) * t ≤ (1 / 2 - c₁) * m := by
    have := (min_le_right _ _).trans (min_le_left _ _) |>.trans_eq' ht_def.symm
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have ht3 : 4 * t ≤ c₂ * m := by
    have := (min_le_right _ _).trans (min_le_right _ _) |>.trans_eq' ht_def.symm
    linarith
  obtain ⟨δ, hδ, hest⟩ := exists_pos_forall_norm_gradient_sub_le hf xs ht
  filter_upwards [hs t ht, hball δ hδ] with k hsk ⟨hxk, hxpk⟩
  refine isWolfeStep_iff.2 ⟨one_pos, ?_, ?_⟩
  · rw [one_smul, mul_one]
    exact decrease_of_estimates hc₁ (hf.differentiable (by norm_num)) hcoer hm ht2 hest hxk hxpk
      hsk
  · rw [one_smul]
    exact curvature_of_estimates hc₂ hcoer (min_le_left _ _) ht3 hest hxk hxpk hsk

/-- Part (ii) of `eventually_isWolfeStep_one_and_superlinear`: with unit steps, `H` applied to the
new error `x k + p k - x⋆` is `(H (x k - x⋆) - ∇ f (x k)) + s k`, of size `o(‖x k - x⋆‖)`. -/
private theorem tendsto_superlinear {f : E → ℝ} {m : ℝ} {x p : ℕ → E} {α : ℕ → ℝ} {xs : E}
    (hf : ContDiff ℝ 2 f) (hx : ∀ k, x (k + 1) = x k + α k • p k) (hg : ∇ f xs = 0)
    (hm : 0 < m) (hH : ∀ v, m * ‖v‖ ≤ ‖fderiv ℝ (∇ f) xs v‖)
    (hs : ∀ η > 0, ∀ᶠ k in atTop, ‖∇ f (x k) + fderiv ℝ (∇ f) xs (p k)‖ ≤ η * ‖p k‖)
    (hball : ∀ δ > 0, ∀ᶠ k in atTop, x k ∈ ball xs δ ∧ x k + p k ∈ ball xs δ)
    (hα : ∀ᶠ k in atTop, α k = 1) :
    Tendsto (fun k => ‖x (k + 1) - xs‖ / ‖x k - xs‖) atTop (𝓝 0) := by
  set H := fderiv ℝ (∇ f) xs
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun k ↦ ha.trans_le (by positivity),
    fun b hb ↦ ?_⟩
  set t := min (m / 2) (b * m / 8) with ht_def
  have ht : 0 < t := lt_min (half_pos hm) (by positivity)
  have ht1 : t ≤ m / 2 := min_le_left _ _
  have ht2 : 8 * t ≤ b * m := by
    have := (min_le_right _ _).trans_eq' ht_def.symm
    linarith
  obtain ⟨δ, hδ, hest⟩ := exists_pos_forall_norm_gradient_sub_le hf xs ht
  filter_upwards [hs t ht, hball δ hδ, hα] with k hsk hb hαk
  have hxk := hb.1
  rw [hx k, hαk, one_smul]
  set e := x k - xs
  set e' := x k + p k - xs
  have hgrad := hest _ hxk _ (mem_ball_self hδ)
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
    rw [norm_sub_rev]
    exact hgrad
  have h3 : t * ‖p k‖ ≤ t * (‖e'‖ + ‖e‖) := mul_le_mul_of_nonneg_left hpe ht.le
  have h4 : 0 ≤ (m / 2 - t) * ‖e'‖ := mul_nonneg (by linarith) (norm_nonneg _)
  have h5 : 0 ≤ (b * m - 8 * t) * ‖e‖ := mul_nonneg (by linarith) (norm_nonneg _)
  have hfin : ‖e'‖ ≤ b / 2 * ‖e‖ := by
    have : m * ‖e'‖ ≤ m * (b / 2 * ‖e‖) := by nlinarith
    exact le_of_mul_le_mul_left this hm
  exact (div_le_of_le_mul₀ (norm_nonneg _) (by positivity) hfin).trans_lt (by linarith)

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
        Tendsto (fun k => ‖x (k + 1) - xs‖ / ‖x k - xs‖) atTop (𝓝 0)) := by
  set H := fderiv ℝ (∇ f) xs
  obtain ⟨m, hm, hcoer⟩ := H.exists_pos_mul_norm_sq_le_inner_of_pos hpd
  have hHv := mul_norm_le_norm_apply hcoer
  have hs (η : ℝ) (hη : 0 < η) := eventually_norm_gradient_add_le hf hp hlim hdir hη
  have hpt := tendsto_direction_zero hf hm hlim hg hHv (hs _ (half_pos hm))
  have hball (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ k in atTop, x k ∈ ball xs δ ∧ x k + p k ∈ ball xs δ :=
    (hlim.eventually (ball_mem_nhds xs hδ)).and
      ((add_zero xs ▸ hlim.add hpt).eventually (ball_mem_nhds xs hδ))
  exact ⟨eventually_isWolfeStep_one hc₁ hc₂ hf hm hcoer hs hball,
    tendsto_superlinear hf hx hg hm hHv hs hball⟩

end TauCeti
