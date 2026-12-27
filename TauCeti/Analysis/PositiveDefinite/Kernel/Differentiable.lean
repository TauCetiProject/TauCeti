/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.InnerProductSpace.Continuous

/-!
# Differentiability of the feature map of a smooth kernel

Let `k` be a real positive-definite kernel on a normed space `E` that is `C²` as a function on
`E × E`. Its canonical feature map `Φ` then has a derivative in every direction
(`Matrix.PosSemidef.hasLineDerivAt_kolmogorovFeature`), and the inner products of these derivatives
are the derivatives of `k`:

* `⟪Φ x, ∂ᵥ Φ y⟫` is the derivative of `k x` at `y` in the direction `v`
  (`Matrix.PosSemidef.inner_kolmogorovFeature_lineDeriv`);
* `⟪∂ᵥ Φ x, ∂_w Φ y⟫` is the mixed second derivative of `k`, in the direction `v` in the first and
  `w` in the second variable (`Matrix.PosSemidef.inner_lineDeriv_kolmogorovFeature_lineDeriv`).

The difference quotients of `Φ` are a Cauchy family, because their inner products are second
difference quotients of `k`, which converge as both step sizes tend to `0` independently
(`TauCeti.tendsto_mixed_difference_quotient`). The derivatives of `Φ` are continuous
(`Matrix.PosSemidef.continuous_lineDeriv_kolmogorovFeature`).

## References

* I. Steinwart and A. Christmann, *Support Vector Machines*, Springer (2008), Section 4.3.
-/

public section

open Filter Function Topology
open scoped RealInnerProductSpace

namespace TauCeti

/-- **Mixed second difference quotients.** Let `f' s t` be the derivative of `f s` at `t`, and let
`f'' s t` be the derivative of `s ↦ f' s t` at `s`. If `f''` is continuous at `(0, 0)`, then
`(f s t - f 0 t - f s 0 + f 0 0) / (s t)` tends to `f'' 0 0` as `s` and `t` tend to `0`
independently of each other. -/
theorem tendsto_mixed_difference_quotient {f f' f'' : ℝ → ℝ → ℝ}
    (hf : ∀ s t, HasDerivAt (f s) (f' s t) t) (hf' : ∀ s t, HasDerivAt (fun s ↦ f' s t) (f'' s t) s)
    (hc : ContinuousAt (uncurry f'') (0, 0)) :
    Tendsto (fun p : ℝ × ℝ ↦ p.1⁻¹ * p.2⁻¹ * (f p.1 p.2 - f 0 p.2 - f p.1 0 + f 0 0))
      (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 (f'' 0 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hc (ε / 2) (half_pos hε)
  have hmem : ∀ᶠ s : ℝ in 𝓝[≠] 0, s ∈ Metric.ball 0 δ ∧ s ≠ 0 :=
    (eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds _ hδ)).and
      self_mem_nhdsWithin
  filter_upwards [hmem.prod_mk hmem] with ⟨s, t⟩ ⟨⟨hs, hs0⟩, ht, ht0⟩
  have h0 : (0 : ℝ) ∈ Metric.ball 0 δ := Metric.mem_ball_self hδ
  -- the function `s ↦ f' s t - f'' 0 0 * s` has a small derivative
  have h₁ {r : ℝ} (hr : r ∈ Metric.ball 0 δ) :
      ‖(f' s r - f'' 0 0 * s) - (f' 0 r - f'' 0 0 * 0)‖ ≤ ε / 2 * ‖s - 0‖ := by
    refine (convex_ball 0 δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s ↦ f' s r - f'' 0 0 * s) (f' := fun s ↦ f'' s r - f'' 0 0 * 1)
      (fun s' _ ↦ ((hf' s' r).sub ((hasDerivAt_id s').const_mul _)).hasDerivWithinAt)
      (fun s' hs' ↦ ?_) h0 hs
    have := hball (x := (s', r)) (by
      rw [Prod.dist_eq]
      exact max_lt hs' hr)
    simpa [dist_eq_norm] using this.le
  have h₂ : ‖(f s t - f 0 t - f'' 0 0 * s * t) - (f s 0 - f 0 0 - f'' 0 0 * s * 0)‖ ≤
      ε / 2 * ‖s‖ * ‖t - 0‖ := by
    refine (convex_ball 0 δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t ↦ f s t - f 0 t - f'' 0 0 * s * t)
      (f' := fun t ↦ f' s t - f' 0 t - f'' 0 0 * s * 1)
      (fun r _ ↦ (((hf s r).sub (hf 0 r)).sub
        ((hasDerivAt_id r).const_mul _)).hasDerivWithinAt) (fun r hr ↦ ?_) h0 ht
    have := h₁ hr
    rw [sub_zero] at this
    refine (congrArg norm ?_).trans_le this
    ring
  have hst : 0 < ‖s‖ * ‖t‖ := mul_pos (norm_pos_iff.2 hs0) (norm_pos_iff.2 ht0)
  have key : s⁻¹ * t⁻¹ * (f s t - f 0 t - f s 0 + f 0 0) - f'' 0 0 =
      (s * t)⁻¹ * ((f s t - f 0 t - f'' 0 0 * s * t) - (f s 0 - f 0 0 - f'' 0 0 * s * 0)) := by
    field
  rw [dist_eq_norm, key, norm_mul, norm_inv, norm_mul, inv_mul_lt_iff₀ hst]
  rw [sub_zero] at h₂
  nlinarith

end TauCeti

namespace Matrix.PosSemidef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : E → E → ℝ}

private theorem hasDerivAt_add_smul (z v : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ z + t • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add z

/-- **The feature map of a `C²` kernel has a derivative in every direction.** -/
theorem hasLineDerivAt_kolmogorovFeature (hk : Matrix.PosSemidef k)
    (hkc : ContDiff ℝ 2 (uncurry k)) (x v : E) :
    HasLineDerivAt ℝ hk.kolmogorovFeature (lineDeriv ℝ hk.kolmogorovFeature x v) x v := by
  have hd : ContDiff ℝ 1 (fderiv ℝ (uncurry k)) := hkc.fderiv_right le_rfl
  let q (t : ℝ) : hk.KolmogorovSpace :=
    t⁻¹ • (hk.kolmogorovFeature (x + t • v) - hk.kolmogorovFeature x)
  -- the inner products of the difference quotients converge
  obtain ⟨c, hc⟩ : ∃ c : ℝ, Tendsto (fun p : ℝ × ℝ ↦ ⟪q p.1, q p.2⟫) (𝓝[≠] 0 ×ˢ 𝓝[≠] 0)
      (𝓝 c) := by
    refine ⟨_, (TauCeti.tendsto_mixed_difference_quotient
      (f := fun s t ↦ k (x + s • v) (x + t • v))
      (f' := fun s t ↦ fderiv ℝ (uncurry k) (x + s • v, x + t • v) (0, v))
      (f'' := fun s t ↦ fderiv ℝ (fderiv ℝ (uncurry k)) (x + s • v, x + t • v) (v, 0) (0, v))
      (fun s t ↦ ?_) (fun s t ↦ ?_) ?_).congr fun p ↦ ?_⟩
    · exact ((hkc.differentiable two_ne_zero) (x + s • v, x + t • v)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t (x + s • v)).prodMk (hasDerivAt_add_smul x v t))
    · have h := ((hd.differentiable one_ne_zero) (x + s • v, x + t • v)).hasFDerivAt.comp_hasDerivAt
        s ((hasDerivAt_add_smul x v s).prodMk (hasDerivAt_const s (x + t • v)))
      simpa using h.clm_apply (hasDerivAt_const s ((0 : E), v))
    · have := hd.continuous_fderiv one_ne_zero
      simp only [uncurry_def]
      fun_prop
    · simp only [q, real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
        inner_kolmogorovFeature, zero_smul, add_zero]
      ring
  -- so the difference quotients are a Cauchy family
  have hcauchy : Cauchy (Filter.map q (𝓝[≠] 0)) := by
    rw [cauchy_map_iff', tendsto_uniformity_iff_dist_tendsto_zero]
    have h : Tendsto (fun p : ℝ × ℝ ↦ dist (q p.1) (q p.2) ^ 2) (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 0) := by
      have h₁ := hc.comp ((tendsto_fst (f := 𝓝[≠] (0 : ℝ)) (g := 𝓝[≠] (0 : ℝ))).prodMk tendsto_fst)
      have h₂ := hc.comp ((tendsto_snd (f := 𝓝[≠] (0 : ℝ)) (g := 𝓝[≠] (0 : ℝ))).prodMk tendsto_snd)
      have h₃ := (h₁.sub (hc.const_mul 2)).add h₂
      rw [show c - 2 * c + c = 0 by ring] at h₃
      refine h₃.congr fun p ↦ ?_
      rw [dist_eq_norm, norm_sub_sq_real, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq]
      rfl
    simpa using h.sqrt
  obtain ⟨L, hL⟩ := CompleteSpace.complete hcauchy
  have h : HasLineDerivAt ℝ hk.kolmogorovFeature L x v :=
    hasDerivAt_iff_tendsto_slope_zero.2 (by simpa [q, Tendsto] using hL)
  rwa [h.lineDeriv]

/-- The inner product of `Φ x` with the derivative of the feature map `Φ` at `y` in the direction
`v` is the derivative of `k x` at `y` in the direction `v`. -/
theorem inner_kolmogorovFeature_lineDeriv (hk : Matrix.PosSemidef k)
    (hkc : ContDiff ℝ 2 (uncurry k)) (x y v : E) :
    ⟪hk.kolmogorovFeature x, lineDeriv ℝ hk.kolmogorovFeature y v⟫ = fderiv ℝ (k x) y v := by
  have h := (hasDerivAt_const (0 : ℝ) (hk.kolmogorovFeature x)).inner ℝ
    (hk.hasLineDerivAt_kolmogorovFeature hkc y v)
  simp only [inner_kolmogorovFeature, inner_zero_left, add_zero] at h
  have hkx : DifferentiableAt ℝ (k x) y :=
    (hkc.differentiable two_ne_zero (x, y)).comp y (hasFDerivAt_prodMk_right x y).differentiableAt
  exact HasLineDerivAt.unique h (hkx.hasFDerivAt.hasLineDerivAt v)

/-- The inner product of the derivatives of the feature map `Φ` at `x` in the direction `v` and at
`y` in the direction `w` is the mixed second derivative of `k`. -/
theorem inner_lineDeriv_kolmogorovFeature_lineDeriv (hk : Matrix.PosSemidef k)
    (hkc : ContDiff ℝ 2 (uncurry k)) (x y v w : E) :
    ⟪lineDeriv ℝ hk.kolmogorovFeature x v, lineDeriv ℝ hk.kolmogorovFeature y w⟫ =
      fderiv ℝ (fun x' ↦ fderiv ℝ (k x') y w) x v := by
  have h := (hk.hasLineDerivAt_kolmogorovFeature hkc x v).inner ℝ
    (hasDerivAt_const (0 : ℝ) (lineDeriv ℝ hk.kolmogorovFeature y w))
  simp only [hk.inner_kolmogorovFeature_lineDeriv hkc, inner_zero_right, zero_add] at h
  have hdiff : DifferentiableAt ℝ (fun x' ↦ fderiv ℝ (k x') y w) x :=
    ((ContDiff.fderiv (f := k) hkc contDiff_const le_rfl).differentiable one_ne_zero x).clm_apply
      (differentiableAt_const w)
  have h' : HasLineDerivAt ℝ (fun x' ↦ fderiv ℝ (k x') y w)
      ⟪lineDeriv ℝ hk.kolmogorovFeature x v, lineDeriv ℝ hk.kolmogorovFeature y w⟫ x v := h
  exact h'.unique (hdiff.hasFDerivAt.hasLineDerivAt v)

/-- The derivative of the feature map of a `C²` kernel in a fixed direction is continuous. -/
theorem continuous_lineDeriv_kolmogorovFeature (hk : Matrix.PosSemidef k)
    (hkc : ContDiff ℝ 2 (uncurry k)) (v : E) :
    Continuous fun x ↦ lineDeriv ℝ hk.kolmogorovFeature x v := by
  have hF : ContDiff ℝ 1 fun p : E × E ↦ fderiv ℝ (k p.1) p.2 v :=
    (ContDiff.fderiv (f := fun (q : E × E) y ↦ k q.1 y)
      (hkc.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd le_rfl).clm_apply
        contDiff_const
  have := hF.continuous_fderiv one_ne_zero
  refine TauCeti.continuous_of_continuous_inner (𝕜 := ℝ) ?_
  have h (x y : E) : fderiv ℝ (fun x' ↦ fderiv ℝ (k x') y v) x v =
      fderiv ℝ (fun p : E × E ↦ fderiv ℝ (k p.1) p.2 v) (x, y) (v, 0) := by
    rw [TauCeti.fderiv_slice_left (f := fun p : E × E ↦ fderiv ℝ (k p.1) p.2 v)
      (hF.differentiable one_ne_zero _)]
    simp
  simp only [hk.inner_lineDeriv_kolmogorovFeature_lineDeriv hkc, h]
  fun_prop

end Matrix.PosSemidef
