/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Interval
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic

/-!
# Differentiating interval integrals of time-dependent functions on a manifold

Let `G : ℝ → M → F` be a time-dependent function on a manifold `M`, jointly `C¹` on `ℝ × M`. This
file differentiates integrals of `G` over an interval of times under the integral sign.

The differential of the function `x ↦ ∫_a^b G(t, x) dt` on `M` is `∫_a^b dG_t dt`, the integral of
the differentials (`TauCeti.Manifold.mvfderiv_intervalIntegral`). This is proved in a chart, by
differentiating under the integral within a convex subset of the model range, so it also holds at
boundary points.

Let moreover `w : ℝ × ℝ → M` be a `C¹` map of the plane, with coordinates `(s, t)`. The derivative
in `s` of the integral over `t` of `G` along `w` is
`d/ds ∫_a^b G(t, w(s, t)) dt = ∫_a^b dG_t(∂_s w(s, t)) dt`
(`TauCeti.Manifold.hasDerivAt_intervalIntegral_apply_comp`). It is the manifold form of
`TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn`, whose partial derivative `∂_s` is identified
with the manifold differential of `G_t` applied to the partial derivative `∂_s w`.

## Main results

* `TauCeti.Manifold.fderiv_apply_comp_apply`: the partial derivative in `s` of
  `(s, t) ↦ G t (w (s, t))` is `dG_t(∂_s w)`.
* `TauCeti.Manifold.continuous_mvfderiv_apply_mfderiv`: this partial derivative is continuous
  in `t`.
* `TauCeti.Manifold.hasDerivAt_intervalIntegral_apply_comp`: differentiation under the integral.
* `TauCeti.Manifold.mvfderiv_intervalIntegral`: the differential of `x ↦ ∫_a^b G(t, x) dt` is the
  integral of the differentials, and `TauCeti.Manifold.mvfderiv_intervalIntegral_apply` is its value
  `∫_a^b dG_t(v) dt` at a tangent vector `v`.
-/

public section

open Function MeasureTheory Set
open scoped Manifold Interval ContDiff Topology

namespace TauCeti.Manifold

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ → M → F} {w : ℝ × ℝ → M}

/-- For a jointly `C^n` time-dependent function `G` and a `C^n` map `w` of the plane, the function
`(s, t) ↦ G t (w (s, t))` is `C^n`. -/
theorem contDiff_apply_comp {n : ℕ∞ω} (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) n (uncurry G))
    (hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) I n w) : ContDiff ℝ n fun z : ℝ × ℝ ↦ G z.2 (w z) :=
  contMDiff_iff_contDiff.mp (hG.comp (contDiff_snd.contMDiff.prodMk hw))

/-- For a jointly `C¹` time-dependent function `G` and a `C¹` map `w` of the plane, the partial
derivative in `s` of `(s, t) ↦ G t (w (s, t))` is `dG_t(∂_s w)`. -/
theorem fderiv_apply_comp_apply (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) 1 (uncurry G))
    (hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 w) (z : ℝ × ℝ) :
    fderiv ℝ (fun z : ℝ × ℝ ↦ G z.2 (w z)) z (1, 0) =
      mvfderiv I (G z.2) (w z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w z (1, 0)) := by
  obtain ⟨s, t⟩ := z
  have h₁ : HasDerivAt (fun s' ↦ G t (w (s', t)))
      (fderiv ℝ (fun z : ℝ × ℝ ↦ G z.2 (w z)) (s, t) (1, 0)) s :=
    ((contDiff_apply_comp hG hw).differentiable one_ne_zero (s, t)).hasFDerivAt.comp_hasDerivAt
      (f := fun s' : ℝ ↦ (s', t)) s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s t))
  have hGt : MDifferentiableAt I 𝓘(ℝ, F) (G t) (w (s, t)) :=
    ((hG.comp (contMDiff_const.prodMk contMDiff_id)) (w (s, t))).mdifferentiableAt one_ne_zero
  exact h₁.unique (hasDerivAt_comp_curve hGt
    (hasMFDerivAt_apply_fst ((hw (s, t)).mdifferentiableAt one_ne_zero)))

/-- For a jointly `C¹` time-dependent function `G` and a `C¹` map `w` of the plane, the integrand
`t ↦ dG_t(∂_s w)(s₀, t)` of the derivative of `s ↦ ∫ G(t, w(s, t)) dt` is continuous. -/
theorem continuous_mvfderiv_apply_mfderiv
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) 1 (uncurry G)) (hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 w)
    (s₀ : ℝ) :
    Continuous fun t ↦ mvfderiv I (G t) (w (s₀, t)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w (s₀, t) (1, 0)) :=
  ((((contDiff_apply_comp hG hw).continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
    (continuous_const.prodMk continuous_id : Continuous fun t : ℝ ↦ (s₀, t))).congr
    fun t ↦ fderiv_apply_comp_apply hG hw (s₀, t)

/-- **Differentiation under the integral along a map of the plane.** For a jointly `C¹`
time-dependent function `G` and a `C¹` map `w` of the plane, `s ↦ ∫_a^b G(t, w(s, t)) dt` has
derivative `∫_a^b dG_t(∂_s w(s₀, t)) dt` at `s₀`. -/
theorem hasDerivAt_intervalIntegral_apply_comp
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) 1 (uncurry G)) (hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 w)
    (s₀ a b : ℝ) :
    HasDerivAt (fun s ↦ ∫ t in a..b, G t (w (s, t)))
      (∫ t in a..b, mvfderiv I (G t) (w (s₀, t)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w (s₀, t) (1, 0)))
      s₀ := by
  obtain ⟨-, hd⟩ := hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ
    (contDiff_apply_comp hG hw).contDiffOn (subset_univ ({s₀} ×ˢ [[a, b]])) (x₀ := s₀)
  simpa only [fderiv_apply_comp_apply hG hw] using hd

section Slice

variable [IsManifold I 1 M] {x : M}

/-- **Differentiation under the integral on a manifold.** For a jointly `C¹` time-dependent
function `G`, the differential of `x ↦ ∫_a^b G(t, x) dt` at `x` is the integral `∫_a^b dG_t dt` of
the differentials at `x`, as continuous linear maps on the model space `E` of `T_xM`. The point `x`
may lie on the boundary. -/
theorem mvfderiv_intervalIntegral (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) 1 (uncurry G))
    (a b : ℝ) (x : M) :
    mvfderiv I (fun x ↦ ∫ t in a..b, G t x) x =
      intervalIntegral (E := E →L[ℝ] F) (fun t ↦ mvfderiv I (G t) x) a b volume := by
  wlog hab : a ≤ b with h
  · have hneg : (fun x ↦ ∫ t in a..b, G t x) = -fun x ↦ ∫ t in b..a, G t x :=
      funext fun x ↦ intervalIntegral.integral_symm b a
    rw [hneg, mvfderiv_neg, h hG b a x (le_of_not_ge hab)]
    -- `TangentSpace I x` is by definition the model space `E`, whose norm the integral uses.
    exact (intervalIntegral.integral_symm (E := E →L[ℝ] F) b a).symm
  set φ := extChartAt I x
  -- Near `φ x` the target of the chart contains a convex set `s` with unique derivatives.
  obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := I) x)
  set s := range I ∩ Metric.ball (φ x) ε
  have hs : UniqueDiffOn ℝ s := I.uniqueDiffOn.inter Metric.isOpen_ball
  have hxs : φ x ∈ s := ⟨mem_range_self _, Metric.mem_ball_self hε⟩
  have hF : ContDiffOn ℝ 1 (fun p : E × ℝ ↦ G p.2 (φ.symm p.1)) (s ×ˢ univ) :=
    contMDiffOn_iff_contDiffOn.1 <| hG.comp_contMDiffOn <|
      contDiff_snd.contMDiff.contMDiffOn.prodMk <|
        (contMDiffOn_extChartAt_symm x).comp contDiff_fst.contMDiff.contMDiffOn
          fun p (hp : p ∈ s ×ˢ univ) ↦ hεt ⟨hp.1.2, hp.1.1⟩
  let D (t : ℝ) : E →L[ℝ] F := fderivWithin ℝ (fun y ↦ G t (φ.symm y)) s (φ x)
  have hD (t : ℝ) : D t = mvfderiv I (G t) x :=
    (fderivWithin_inter (Metric.ball_mem_nhds _ hε)).trans (mvfderiv_eq_fderivWithin_range
      ((hG.comp (contMDiff_const.prodMk contMDiff_id) x).mdifferentiableAt one_ne_zero)).symm
  -- Differentiate within `s`, for parameters in the compact space `[a, b]`.
  set μ : Measure (Icc a b) := (volume.restrict (Icc a b)).comap Subtype.val
  have hι : MeasurableEmbedding (Subtype.val : Icc a b → ℝ) := .subtypeVal measurableSet_Icc
  have hμ : μ.map Subtype.val = volume.restrict (Ioc a b) := by
    rw [hι.map_comap, Subtype.range_coe, Measure.restrict_restrict measurableSet_Icc, inter_self,
      restrict_Ioc_eq_restrict_Icc]
  have hμG (y : E) : ∫ t in a..b, G t (φ.symm y) = ∫ t : Icc a b, G t (φ.symm y) ∂μ := by
    rw [intervalIntegral.integral_of_le hab, ← hμ, hι.integral_map]
  have hd := ((I.convex_range.inter (convex_ball _ _)).hasFDerivWithinAt_integral_smul_of_contDiffOn
    (μ := μ) (g := fun _ ↦ (1 : ℝ)) (integrable_const 1) continuous_subtypeVal
    (hs.prod uniqueDiffOn_univ) hF (fun _ hx _ ↦ ⟨hx, mem_univ _⟩) hxs
    (hs _ hxs)).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _ hε))
  simp only [one_smul] at hd
  have hd' : HasFDerivWithinAt (fun y ↦ ∫ t in a..b, G t (φ.symm y)) (∫ t : Icc a b, D t ∂μ)
      (range I) (φ x) :=
    hd.congr (fun y _ ↦ hμG y) (hμG _)
  rw [mvfderiv_eq_fderivWithin_range
    ((hG.parametric_intervalIntegral (n := 1) a b x).mdifferentiableAt one_ne_zero)]
  refine (hd'.fderivWithin (I.uniqueDiffOn _ (mem_range_self _))).trans ?_
  simp only [← hD]
  rw [intervalIntegral.integral_of_le hab, ← hμ, hι.integral_map]

/-- For a jointly `C¹` time-dependent function `G`, the differential of `x ↦ ∫_a^b G(t, x) dt` sends
a tangent vector `v` to `∫_a^b dG_t(v) dt`. -/
theorem mvfderiv_intervalIntegral_apply
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) 1 (uncurry G)) (a b : ℝ) (v : TangentSpace I x) :
    mvfderiv I (fun x ↦ ∫ t in a..b, G t x) x v = ∫ t in a..b, mvfderiv I (G t) x v := by
  rw [mvfderiv_intervalIntegral hG a b x]
  -- `TangentSpace I x` is by definition the model space `E`, whose norm the integral uses.
  exact ContinuousLinearMap.intervalIntegral_apply (F := E)
    ((continuous_mvfderiv hG x).intervalIntegrable a b) v

end Slice

end TauCeti.Manifold
