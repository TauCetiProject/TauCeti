/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply

/-!
# Seminorm estimates for translates of Schwartz functions

This file bounds the Schwartz seminorms `p_{k,n}(f) = sup ‖x‖ ^ k ‖D^n f(x)‖` of the functions
obtained from a Schwartz function `f` by translating it, complementing the bounds for
directional derivatives in `TauCeti.Analysis.Distribution.SchwartzSpace.Deriv`
(`SchwartzMap.seminorm_lineDerivOp_le`).

* The reflected translate `y ↦ f (x - y)` grows polynomially in the translation,
  `p_{k,n}(f (x - ·)) ≤ 2 ^ k (p_{k,n}(f) + ‖x‖ ^ k p_{0,n}(f))`.
* The first-order Taylor remainder of the translation, `f (· - h) - f + ∂_h f`, is quadratic in
  `h`: `p_{k,n}` of it is at most `‖h‖ ^ 2 2 ^ k (p_{k,n+2}(f) + ‖h‖ ^ k p_{0,n+2}(f))`.

Since a continuous linear map out of Schwartz space is bounded by finitely many seminorms, the
last estimate makes its composite with translation differentiable, with the derivative along `v`
given by applying the map to `-∂_v f`. This is how the convolution `x ↦ u (g (x - ·))` of a
tempered distribution `u` with a Schwartz function `g` is shown to be smooth of temperate growth
(`TemperedDistribution.schwartzConvolution`).

The same two estimates show that `f (· - h) - f` tends to `0` in every seminorm as `h → 0`:
translation is continuous on Schwartz space.

## Main declarations

* `SchwartzMap.seminorm_reflectTranslateCLM_le`: the bound for reflected translates.
* `SchwartzMap.norm_iteratedFDeriv_compSubConstCLM_sub_add_lineDerivOp_le`,
  `SchwartzMap.seminorm_compSubConstCLM_sub_add_lineDerivOp_le`: the pointwise and seminorm bounds
  for the Taylor remainder of translation.
* `SchwartzMap.continuous_compSubConstCLM`: translation is continuous on Schwartz space.
* `SchwartzMap.lineDerivOp_reflectTranslateCLM`,
  `SchwartzMap.compSubConstCLM_reflectTranslateCLM`: directional derivatives and translates of
  reflected translates.
-/

public section

open LineDeriv Metric
open scoped ContDiff

namespace SchwartzMap

variable {𝕜 E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

section Translate

variable [RCLike 𝕜] [NormedSpace 𝕜 F]

/-- Differentiating the reflected translate `y ↦ f (x - y)` along `v` reflects and translates
`-∂_v f`. -/
theorem lineDerivOp_reflectTranslateCLM (x v : E) (f : 𝓢(E, F)) :
    ∂_{v} (reflectTranslateCLM 𝕜 x f) = -reflectTranslateCLM 𝕜 x (∂_{v} f) := by
  ext y
  have hfun : ⇑(reflectTranslateCLM 𝕜 x f) = fun z ↦ f (x - z) :=
    funext (reflectTranslateCLM_apply x f)
  have hd : HasFDerivAt (fun z ↦ f (x - z)) ((fderiv ℝ f (x - y)).comp
      (-ContinuousLinearMap.id ℝ E)) y :=
    (f.hasFDerivAt (x - y)).comp y ((hasFDerivAt_id y).const_sub x)
  rw [lineDerivOp_apply_eq_fderiv, hfun, hd.fderiv]
  simp [lineDerivOp_apply_eq_fderiv]

/-- Translating the reflected translate `y ↦ f (x - y)` by `h` gives the reflected translate
`y ↦ f (x + h - y)`. -/
@[simp]
theorem compSubConstCLM_reflectTranslateCLM (x h : E) (f : 𝓢(E, F)) :
    (reflectTranslateCLM 𝕜 x f).compSubConstCLM 𝕜 h = reflectTranslateCLM 𝕜 (x + h) f := by
  ext y
  simp [sub_sub_eq_add_sub]

/-- **Pointwise Taylor estimate for translation.** If `‖D^{n+2} f‖ ≤ B` on the closed ball of
radius `‖h‖` about `y`, then the `n`-th derivative at `y` of the first-order Taylor remainder
`f (· - h) - f + ∂_h f` has norm at most `B ‖h‖ ^ 2`. -/
theorem norm_iteratedFDeriv_compSubConstCLM_sub_add_lineDerivOp_le (f : 𝓢(E, F)) (h y : E)
    {n : ℕ} {B : ℝ} (hB : ∀ w ∈ closedBall y ‖h‖, ‖iteratedFDeriv ℝ (n + 2) f w‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (f.compSubConstCLM 𝕜 h - f + ∂_{h} f) y‖ ≤ B * ‖h‖ ^ 2 := by
  have hf : ContDiff ℝ ∞ f := f.smooth ⊤
  set g := iteratedFDeriv ℝ n f
  -- The `n`-th derivative of the remainder is the Taylor remainder of `g = D^n f`.
  have hR : iteratedFDeriv ℝ n (f.compSubConstCLM 𝕜 h - f + ∂_{h} f) y =
      g (y - h) - g y + fderiv ℝ g y h := by
    have hfun : ⇑(f.compSubConstCLM 𝕜 h - f + ∂_{h} f) =
        fun z ↦ f (z - h) - f z + fderiv ℝ f z h := by
      funext z
      simp [lineDerivOp_apply_eq_fderiv]
    have hsub : ContDiff ℝ ∞ fun z ↦ f (z - h) := hf.comp (contDiff_id.sub contDiff_const)
    have hder : ContDiff ℝ n fun z ↦ fderiv ℝ f z h :=
      (hf.fderiv_right (by exact_mod_cast le_top)).clm_apply contDiff_const
    rw [hfun, fun_iteratedFDeriv_add_apply (((hsub.sub hf).of_le (by exact_mod_cast le_top))
        |>.contDiffAt) hder.contDiffAt,
      fun_iteratedFDeriv_sub_apply ((hsub.of_le (by exact_mod_cast le_top)).contDiffAt)
        ((hf.of_le (by exact_mod_cast le_top)).contDiffAt),
      iteratedFDeriv_comp_sub, hf.iteratedFDeriv_fderiv_apply (by simp)]
  have hdiff (j : ℕ) : Differentiable ℝ (iteratedFDeriv ℝ j f) :=
    hf.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)
  -- Mean value inequality for `D^{n+1} f`, whose derivative is `D^{n+2} f`, on the ball.
  have hmv₁ : ∀ z ∈ closedBall y ‖h‖, ‖fderiv ℝ g z - fderiv ℝ g y‖ ≤ B * ‖h‖ := by
    intro z hz
    have hnorm : ‖fderiv ℝ g z - fderiv ℝ g y‖ =
        ‖iteratedFDeriv ℝ (n + 1) f z - iteratedFDeriv ℝ (n + 1) f y‖ := by
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, Function.comp_apply,
        ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
    have hmv := (convex_closedBall y ‖h‖).norm_image_sub_le_of_norm_fderiv_le
      (f := iteratedFDeriv ℝ (n + 1) f) (fun w _ ↦ hdiff (n + 1) w)
      (fun w hw ↦ (norm_fderiv_iteratedFDeriv (𝕜 := ℝ)).trans_le (hB w hw))
      (mem_closedBall_self (norm_nonneg h)) hz
    have hzy : ‖z - y‖ ≤ ‖h‖ := by rwa [← dist_eq_norm, ← mem_closedBall]
    rw [hnorm]
    exact hmv.trans (by gcongr; exact (norm_nonneg _).trans (hB y (mem_closedBall_self
      (norm_nonneg h))))
  -- Mean value inequality for `g` against its derivative at `y`.
  have hmv₂ := (convex_closedBall y ‖h‖).norm_image_sub_le_of_norm_fderiv_le' (f := g)
    (φ := fderiv ℝ g y) (fun z _ ↦ hdiff n z) hmv₁ (mem_closedBall_self (norm_nonneg h))
    (by rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg])
  simp only [sub_sub_cancel_left, map_neg, sub_neg_eq_add, norm_neg] at hmv₂
  rw [hR, sq, ← mul_assoc]
  exact hmv₂

section Seminorm

variable [SMulCommClass ℝ 𝕜 F]

/-- The reflected translate `y ↦ f (x - y)` of a Schwartz function grows polynomially in `x`:
`p_{k,n}(f (x - ·)) ≤ 2 ^ k (p_{k,n}(f) + ‖x‖ ^ k p_{0,n}(f))`. -/
theorem seminorm_reflectTranslateCLM_le (x : E) (f : 𝓢(E, F)) (k n : ℕ) :
    SchwartzMap.seminorm 𝕜 k n (reflectTranslateCLM 𝕜 x f) ≤
      2 ^ k * (SchwartzMap.seminorm 𝕜 k n f + ‖x‖ ^ k * SchwartzMap.seminorm 𝕜 0 n f) := by
  refine seminorm_le_bound 𝕜 k n _ (by positivity) fun y ↦ ?_
  -- The reflected translate is `(· + x)` composed with the reflection, a linear isometry.
  have hfun : ⇑(reflectTranslateCLM 𝕜 x f) =
      (fun z ↦ f (z + x)) ∘ LinearIsometryEquiv.neg ℝ (E := E) := by
    funext z
    simp [neg_add_eq_sub]
  have hD : ‖iteratedFDeriv ℝ n (reflectTranslateCLM 𝕜 x f) y‖ =
      ‖iteratedFDeriv ℝ n f (x - y)‖ := by
    rw [hfun, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right, iteratedFDeriv_comp_add_right]
    simp [neg_add_eq_sub]
  have hy : ‖y‖ ^ k ≤ 2 ^ k * (‖x - y‖ ^ k + ‖x‖ ^ k) := by
    have h₁ : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
      simpa [add_comm] using norm_sub_le x (x - y)
    calc ‖y‖ ^ k ≤ (‖x - y‖ + ‖x‖) ^ k := by gcongr
      _ ≤ 2 ^ (k - 1) * (‖x - y‖ ^ k + ‖x‖ ^ k) := add_pow_le (norm_nonneg _) (norm_nonneg _) k
      _ ≤ 2 ^ k * (‖x - y‖ ^ k + ‖x‖ ^ k) := by
        gcongr
        · norm_num
        · omega
  rw [hD]
  calc ‖y‖ ^ k * ‖iteratedFDeriv ℝ n f (x - y)‖
      ≤ 2 ^ k * (‖x - y‖ ^ k + ‖x‖ ^ k) * ‖iteratedFDeriv ℝ n f (x - y)‖ := by gcongr
    _ = 2 ^ k * (‖x - y‖ ^ k * ‖iteratedFDeriv ℝ n f (x - y)‖ +
          ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f (x - y)‖) := by ring
    _ ≤ 2 ^ k * (SchwartzMap.seminorm 𝕜 k n f + ‖x‖ ^ k * SchwartzMap.seminorm 𝕜 0 n f) := by
        gcongr
        · exact le_seminorm 𝕜 k n f (x - y)
        · exact norm_iteratedFDeriv_le_seminorm 𝕜 f n (x - y)

/-- **The Taylor remainder of translation is quadratic.** The first-order Taylor remainder
`f (· - h) - f + ∂_h f` of the translates of a Schwartz function satisfies
`p_{k,n} ≤ ‖h‖ ^ 2 2 ^ k (p_{k,n+2}(f) + ‖h‖ ^ k p_{0,n+2}(f))`. -/
theorem seminorm_compSubConstCLM_sub_add_lineDerivOp_le (f : 𝓢(E, F)) (h : E) (k n : ℕ) :
    SchwartzMap.seminorm 𝕜 k n (f.compSubConstCLM 𝕜 h - f + ∂_{h} f) ≤
      ‖h‖ ^ 2 * (2 ^ k * (SchwartzMap.seminorm 𝕜 k (n + 2) f +
        ‖h‖ ^ k * SchwartzMap.seminorm 𝕜 0 (n + 2) f)) := by
  set A := 2 ^ k * (SchwartzMap.seminorm 𝕜 k (n + 2) f +
    ‖h‖ ^ k * SchwartzMap.seminorm 𝕜 0 (n + 2) f)
  refine seminorm_le_bound 𝕜 k n _ (by positivity) fun y ↦ ?_
  -- The weight at `y` is controlled on the closed ball of radius `‖h‖` about `y`.
  have hweight : ∀ w ∈ closedBall y ‖h‖,
      ‖y‖ ^ k * ‖iteratedFDeriv ℝ (n + 2) f w‖ ≤ A := by
    intro w hw
    have hyw : ‖y‖ ≤ ‖w‖ + ‖h‖ := by
      rw [mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub] at hw
      linarith [norm_le_norm_add_norm_sub' y w]
    have hy : ‖y‖ ^ k ≤ 2 ^ k * (‖w‖ ^ k + ‖h‖ ^ k) :=
      calc ‖y‖ ^ k ≤ (‖w‖ + ‖h‖) ^ k := by gcongr
        _ ≤ 2 ^ (k - 1) * (‖w‖ ^ k + ‖h‖ ^ k) := add_pow_le (norm_nonneg _) (norm_nonneg _) k
        _ ≤ 2 ^ k * (‖w‖ ^ k + ‖h‖ ^ k) := by gcongr <;> [norm_num; omega]
    calc ‖y‖ ^ k * ‖iteratedFDeriv ℝ (n + 2) f w‖
        ≤ 2 ^ k * (‖w‖ ^ k + ‖h‖ ^ k) * ‖iteratedFDeriv ℝ (n + 2) f w‖ := by gcongr
      _ = 2 ^ k * (‖w‖ ^ k * ‖iteratedFDeriv ℝ (n + 2) f w‖ +
            ‖h‖ ^ k * ‖iteratedFDeriv ℝ (n + 2) f w‖) := by ring
      _ ≤ A := by
          simp only [A]
          gcongr
          · exact le_seminorm 𝕜 k (n + 2) f w
          · exact norm_iteratedFDeriv_le_seminorm 𝕜 f (n + 2) w
  rcases (pow_nonneg (norm_nonneg y) k).eq_or_lt with hy | hy
  · rw [← hy, zero_mul]
    positivity
  -- Away from the origin, dividing by the weight bounds `D^{n+2} f` on the ball.
  calc ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (f.compSubConstCLM 𝕜 h - f + ∂_{h} f) y‖
      ≤ ‖y‖ ^ k * (A / ‖y‖ ^ k * ‖h‖ ^ 2) := by
        gcongr
        refine norm_iteratedFDeriv_compSubConstCLM_sub_add_lineDerivOp_le f h y fun w hw ↦ ?_
        rw [le_div_iff₀ hy, mul_comm]
        exact hweight w hw
    _ = ‖h‖ ^ 2 * A := by field_simp

open Filter Topology in
/-- The translates `f (· - h)` tend to `f` in the Schwartz topology as `h → 0`: `f (· - h) - f`
is the Taylor remainder minus `∂_h f`, and both have seminorms that are `O(‖h‖)`. -/
private theorem tendsto_compSubConstCLM_zero (f : 𝓢(E, F)) :
    Tendsto (fun h : E ↦ f.compSubConstCLM 𝕜 h) (𝓝 0) (𝓝 f) := by
  rw [(schwartz_withSeminorms 𝕜 E F).tendsto_nhds _ f]
  rintro ⟨k, n⟩ ε hε
  set b : E → ℝ := fun h ↦ ‖h‖ ^ 2 * (2 ^ k * (SchwartzMap.seminorm 𝕜 k (n + 2) f +
      ‖h‖ ^ k * SchwartzMap.seminorm 𝕜 0 (n + 2) f)) + ‖h‖ * SchwartzMap.seminorm 𝕜 k (n + 1) f
  have hb : Tendsto b (𝓝 0) (𝓝 0) := by
    have : Continuous b := by fun_prop
    simpa [b] using this.tendsto 0
  filter_upwards [hb.eventually (gt_mem_nhds hε)] with h hh
  refine lt_of_le_of_lt ?_ hh
  have hsplit : f.compSubConstCLM 𝕜 h - f =
      (f.compSubConstCLM 𝕜 h - f + ∂_{h} f) - ∂_{h} f := by
    abel
  rw [schwartzSeminormFamily_apply, hsplit]
  exact (map_sub_le_add _ _ _).trans (add_le_add
    (seminorm_compSubConstCLM_sub_add_lineDerivOp_le f h k n) (seminorm_lineDerivOp_le h f k n))

open Filter Topology in
/-- **Translation is continuous on Schwartz space.** For a Schwartz function `f`, the map
`a ↦ f (· - a)` is continuous into the Schwartz space. -/
theorem continuous_compSubConstCLM (f : 𝓢(E, F)) :
    Continuous fun a : E ↦ f.compSubConstCLM 𝕜 a := by
  refine continuous_iff_continuousAt.2 fun a ↦ ?_
  have h := (tendsto_compSubConstCLM_zero (𝕜 := 𝕜) (f.compSubConstCLM 𝕜 a)).comp
    (tendsto_sub_nhds_zero_iff.2 (Filter.tendsto_id (x := 𝓝 a)))
  simpa [ContinuousAt, Function.comp_def, compSubConstCLM_comp] using h

end Seminorm

end Translate

end SchwartzMap
