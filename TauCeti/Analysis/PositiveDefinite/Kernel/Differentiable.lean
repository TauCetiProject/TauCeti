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
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.FDeriv.MixedPartial
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.LineDeriv.Basic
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

namespace Matrix.PosSemidef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : E → E → ℝ}

/-- The inner product with a fixed vector commutes with the derivative in a direction. -/
private theorem hasLineDerivAt_inner_const {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : E → H} {f' : H} {x v : E} (h : HasLineDerivAt ℝ f f' x v)
    (c : H) : HasLineDerivAt ℝ (fun x ↦ ⟪f x, c⟫) ⟪f', c⟫ x v := by
  unfold HasLineDerivAt at h ⊢
  simpa using h.inner ℝ (hasDerivAt_const (0 : ℝ) c)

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
        ((hasDerivAt_const t (x + s • v)).prodMk (TauCeti.hasDerivAt_add_smul x v t))
    · have h := ((hd.differentiable one_ne_zero) (x + s • v, x + t • v)).hasFDerivAt.comp_hasDerivAt
        s ((TauCeti.hasDerivAt_add_smul x v s).prodMk (hasDerivAt_const s (x + t • v)))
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
  replace hL : Tendsto q (𝓝[≠] 0) (𝓝 L) := hL
  have h : HasLineDerivAt ℝ hk.kolmogorovFeature L x v :=
    hasLineDerivAt_iff_tendsto_slope_zero.2 hL
  rwa [h.lineDeriv]

/-- The inner product of `Φ x` with the derivative of the feature map `Φ` at `y` in the direction
`v` is the derivative of `k x` at `y` in the direction `v`. -/
theorem inner_kolmogorovFeature_lineDeriv (hk : Matrix.PosSemidef k)
    (hkc : ContDiff ℝ 2 (uncurry k)) (x y v : E) :
    ⟪hk.kolmogorovFeature x, lineDeriv ℝ hk.kolmogorovFeature y v⟫ = fderiv ℝ (k x) y v := by
  have h := hasLineDerivAt_inner_const (hk.hasLineDerivAt_kolmogorovFeature hkc y v)
    (hk.kolmogorovFeature x)
  simp only [real_inner_comm (hk.kolmogorovFeature x), inner_kolmogorovFeature] at h
  have hkx : DifferentiableAt ℝ (k x) y :=
    (hkc.differentiable two_ne_zero (x, y)).comp y (hasFDerivAt_prodMk_right x y).differentiableAt
  exact h.unique (hkx.hasFDerivAt.hasLineDerivAt v)

/-- The inner product of the derivatives of the feature map `Φ` at `x` in the direction `v` and at
`y` in the direction `w` is the mixed second derivative of `k`. -/
theorem inner_lineDeriv_kolmogorovFeature_lineDeriv (hk : Matrix.PosSemidef k)
    (hkc : ContDiff ℝ 2 (uncurry k)) (x y v w : E) :
    ⟪lineDeriv ℝ hk.kolmogorovFeature x v, lineDeriv ℝ hk.kolmogorovFeature y w⟫ =
      fderiv ℝ (fun x' ↦ fderiv ℝ (k x') y w) x v := by
  have h := hasLineDerivAt_inner_const (hk.hasLineDerivAt_kolmogorovFeature hkc x v)
    (lineDeriv ℝ hk.kolmogorovFeature y w)
  simp only [hk.inner_kolmogorovFeature_lineDeriv hkc] at h
  have hdiff : DifferentiableAt ℝ (fun x' ↦ fderiv ℝ (k x') y w) x :=
    ((ContDiff.fderiv (f := k) hkc contDiff_const le_rfl).differentiable one_ne_zero x).clm_apply
      (differentiableAt_const w)
  exact h.unique (hdiff.hasFDerivAt.hasLineDerivAt v)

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
