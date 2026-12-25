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
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Basic

/-!
# Differentiating integrals of time-dependent functions along maps of the plane

Let `G : ℝ → M → F` be a time-dependent function on a manifold `M`, jointly `C¹` on `ℝ × M`, and
`w : ℝ × ℝ → M` a `C¹` map of the plane, with coordinates `(s, t)`. This file differentiates in
`s` the integral over `t` of `G` along `w`:
`d/ds ∫_a^b G(t, w(s, t)) dt = ∫_a^b dG_t(∂_s w(s, t)) dt`
(`TauCeti.Manifold.hasDerivAt_intervalIntegral_apply_comp`). It is the manifold form of
`TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn`, whose partial derivative `∂_s` is identified
with the manifold differential of `G_t` applied to the partial derivative `∂_s w`.

Applied along a curve with prescribed velocity, this computes the differential of the function
`x ↦ ∫_a^b G(t, x) dt` on `M`: it sends `v` to `∫_a^b dG_t(v) dt`.

## Main results

* `TauCeti.Manifold.fderiv_apply_comp_apply`: the partial derivative in `s` of
  `(s, t) ↦ G t (w (s, t))` is `dG_t(∂_s w)`.
* `TauCeti.Manifold.continuous_mvfderiv_apply_mfderiv`: this partial derivative is continuous
  in `t`.
* `TauCeti.Manifold.hasDerivAt_intervalIntegral_apply_comp`: differentiation under the integral.
* `TauCeti.Manifold.contMDiff_intervalIntegral`: for a jointly `C^n` function `G`, the integral
  `x ↦ ∫_a^b G(t, x) dt` is `C^n`.
* `TauCeti.Manifold.mvfderiv_intervalIntegral_apply`: the differential of this integral.
-/

public section

open Function Set
open scoped Manifold Interval ContDiff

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

/-- For a jointly `C^n` time-dependent function `G`, the integral `x ↦ ∫_a^b G(t, x) dt` is
`C^n`. -/
theorem contMDiff_intervalIntegral {n : ℕ∞} [IsManifold I n M]
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) n (uncurry G)) (a b : ℝ) :
    ContMDiff I 𝓘(ℝ, F) n fun x ↦ ∫ t in a..b, G t x := by
  wlog hab : a ≤ b with h
  · simp_rw [intervalIntegral.integral_symm b a]
    exact (h hG b a (le_of_not_ge hab)).neg
  simp_rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact fun x ↦ isCompact_Icc.contMDiffAt_parametric_setIntegral (J := 𝓘(ℝ, ℝ))
    isCompact_Icc.measure_lt_top.ne
    fun _ _ ↦ (hG.comp (contMDiff_snd.prodMk contMDiff_fst)).contMDiffAt

section Slice

/-- For a curve `γ`, the partial derivative at `(0, t)` of `(s, t) ↦ γ s` in the direction of `s`
is the velocity of `γ` at `0`. -/
private theorem mfderiv_comp_fst_apply_one_zero {γ : ℝ → M} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0)
    (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (γ ∘ Prod.fst) ((0 : ℝ), t) (1, 0) = curveVelocity I γ 0 := by
  have h : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) I (γ ∘ Prod.fst) ((0 : ℝ), t)
      ((mfderiv 𝓘(ℝ, ℝ) I γ 0).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) :=
    hγ.hasMFDerivAt.comp ((0 : ℝ), t) (hasFDerivAt_fst.hasMFDerivAt)
  rw [h.mfderiv, curveVelocity_apply]
  rfl

variable [IsManifold I 1 M] [BoundarylessManifold I M]

/-- For a jointly `C¹` time-dependent function `G` and a tangent vector `v`, the function
`t ↦ dG_t(v)` is continuous. -/
theorem continuous_mvfderiv_apply (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) 1 (uncurry G))
    (x : M) (v : TangentSpace I x) : Continuous fun t ↦ mvfderiv I (G t) x v := by
  obtain ⟨γ, rfl, hγ, rfl⟩ := exists_contMDiff_curveVelocity_eq (n := 1) x
    BoundarylessManifold.isInteriorPoint v 0
  have h := continuous_mvfderiv_apply_mfderiv hG (w := γ ∘ Prod.fst)
    (hγ.comp contDiff_fst.contMDiff) 0
  exact h.congr fun t ↦ congrArg (mvfderiv I (G t) (γ 0))
    (mfderiv_comp_fst_apply_one_zero (hγ.mdifferentiableAt one_ne_zero) t)

/-- **Differentiation under the integral on a manifold.** For a jointly `C¹` time-dependent
function `G`, the differential of `x ↦ ∫_a^b G(t, x) dt` sends a tangent vector `v` to
`∫_a^b dG_t(v) dt`. -/
theorem mvfderiv_intervalIntegral_apply
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) 1 (uncurry G)) (a b : ℝ)
    (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun x ↦ ∫ t in a..b, G t x) x v = ∫ t in a..b, mvfderiv I (G t) x v := by
  -- Differentiate along a curve with velocity `v`.
  obtain ⟨γ, rfl, hγ, rfl⟩ := exists_contMDiff_curveVelocity_eq (n := 1) x
    BoundarylessManifold.isInteriorPoint v 0
  have hd := hasDerivAt_intervalIntegral_apply_comp hG (w := γ ∘ Prod.fst)
    (hγ.comp contDiff_fst.contMDiff) 0 a b
  have hc := hasDerivAt_comp_curve
    (((contMDiff_intervalIntegral (n := 1) hG a b) (γ 0)).mdifferentiableAt one_ne_zero)
    (hasMFDerivAt_curveVelocity (hγ.mdifferentiableAt one_ne_zero))
  refine (hc.unique hd).trans (intervalIntegral.integral_congr fun t _ ↦ ?_)
  exact congrArg (mvfderiv I (G t) (γ 0))
    (mfderiv_comp_fst_apply_one_zero (hγ.mdifferentiableAt one_ne_zero) t)

end Slice

end TauCeti.Manifold
