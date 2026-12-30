/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Tietze
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.MeasureTheory.Integral.BallRadius
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.Ball
import TauCeti.MeasureTheory.Integral.IntegrableOn
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Energy and Grönwall estimates on shrinking balls

Let `E` be a finite-dimensional real inner product space of dimension `n` with an additive Haar
measure `μ`, and let `w : ℝ → E → ℝ` be `C¹` jointly in `(t, x)` near the closure of the ball
in question. Combining the Reynolds transport
theorem on a moving ball (`TauCeti.hasDerivAt_setIntegral_ball_comp`) with the divergence theorem
on a ball (`TauCeti.setIntegral_ball_trace_fderiv`) yields an energy inequality for a nonnegative
density `w` on a ball `B = B(c, R (T - t))` shrinking at speed `R`: for a `C¹` vector field `b` with
`‖b‖ ≤ R` on the boundary sphere and `div b ≤ K` on `B`, the boundary terms have a sign and

`d/dt ∫_{B} w ≤ K ∫_{B} w + ∫_{B} |∂ₜw + Dw (b)|`.

Grönwall's inequality then bounds `∫_{B(c, R (T - t))} w t` by its value at an earlier time and the
integral of the transport residual `∂ₜw + Dw (b)`, assuming only that `w` is `C¹` and the
time-dependent drift `b` jointly continuous at every point of the closed cone swept by the balls,
with `b` also `C¹` in space there. The general case reduces to globally regular data: `w` agrees
near the compact cone with a globally `C¹` function (`IsCompact.exists_contDiff_eventuallyEq`),
and `b` with a globally continuous one by the Tietze extension theorem
(`ContinuousMap.exists_restrict_eq`), and the estimates only see values on the cone. This is the
`C¹` version of
the cone comparison in Evans's proof of the uniqueness of semiconcave weak solutions of the
Hamilton–Jacobi equation, where `b` is the mollified averaged drift and Evans's `w` (a smooth
function of the difference of two Lipschitz solutions) is only Lipschitz, so applying the estimate
to it requires a further regularization or approximation of `w`.

## Main statements

* `TauCeti.deriv_setIntegral_ball_shrinking_le`: the energy inequality on a shrinking ball.
* `TauCeti.setIntegral_ball_shrinking_le_mul_exp`: its integrated Grönwall form.

## Provenance

Adapted from `neg_sphereIntegral_flux_sub_le_zero`, `deriv_ballIntegral_shrinking_le` and
`ballIntegral_shrinking_le_mul_exp` of PDEAtlas (https://github.com/lean-dojo/PDEAtlas), commit
`3109340`, `PDE/Analysis/Calculus/TransportCone.lean` and
`PDE/Analysis/Calculus/TransportConeGronwall.lean`, Apache-2.0. Here the space is any
finite-dimensional real inner product space with any additive Haar measure instead of `ℝ^n`,
balls and spheres are integrated with Mathlib's `Measure.toSphere` as in
`TauCeti.setIntegral_ball_trace_fderiv`, the divergence is `LinearMap.trace` of the derivative,
and the moving-ball transport formula and Grönwall's inequality are
`TauCeti.hasDerivAt_setIntegral_ball_comp` and `TauCeti.le_mul_exp_of_le_add_mul_integral`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, §3.3.3(b), proof of Theorem 7, steps 4 to 6.
-/

public section

noncomputable section

open Set Function MeasureTheory Metric Filter Module
open scoped Topology RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- On the sphere of radius `r > 0` about `c`, a nonnegative density `w` and a field `b` with
`‖b‖ ≤ R` there have outward flux `r ^ (n - 1) ∫_S w ⟪b, θ⟫ dθ` at least `-R` times the flux of
`w`. -/
private theorem _root_.Continuous.neg_mul_le_mul_integral_toSphere_inner {w : E → ℝ} {b : E → E}
    (hw : Continuous w) (hb : Continuous b) (c : E) {r R : ℝ} (hr : 0 < r)
    (hw0 : ∀ x ∈ sphere c r, 0 ≤ w x) (hbR : ∀ x ∈ sphere c r, ‖b x‖ ≤ R) :
    -R * (r ^ (finrank ℝ E - 1) * ∫ θ : sphere (0 : E) 1, w (c + r • (θ : E)) ∂μ.toSphere) ≤
      r ^ (finrank ℝ E - 1) *
        ∫ θ : sphere (0 : E) 1, ⟪w (c + r • (θ : E)) • b (c + r • (θ : E)), θ⟫ ∂μ.toSphere := by
  have hmem (θ : sphere (0 : E) 1) : c + r • (θ : E) ∈ sphere c r := by
    simp [norm_smul, abs_of_pos hr, norm_eq_of_mem_sphere θ]
  have hle : ∫ θ : sphere (0 : E) 1, -R * w (c + r • (θ : E)) ∂μ.toSphere ≤
      ∫ θ : sphere (0 : E) 1, ⟪w (c + r • (θ : E)) • b (c + r • (θ : E)), θ⟫ ∂μ.toSphere := by
    refine integral_mono (Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (.of_compactSpace _)) (Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (.of_compactSpace _)) fun θ ↦ ?_
    have hinner := abs_real_inner_le_norm (b (c + r • (θ : E))) θ
    rw [norm_eq_of_mem_sphere θ, mul_one] at hinner
    have hlow : -R ≤ ⟪b (c + r • (θ : E)), θ⟫ :=
      neg_le.1 ((neg_le_abs _).trans (hinner.trans (hbR _ (hmem θ))))
    rw [real_inner_smul_left]
    nlinarith [mul_le_mul_of_nonneg_left hlow (hw0 _ (hmem θ))]
  rw [integral_const_mul] at hle
  nlinarith [mul_le_mul_of_nonneg_left hle (pow_nonneg hr.le (finrank ℝ E - 1))]

/-- The energy inequality on a shrinking ball, for `w` and `b` that are `C¹` everywhere. -/
private theorem deriv_setIntegral_ball_shrinking_le_of_contDiff {w : ℝ → E → ℝ}
    (hw : ContDiff ℝ 1 (uncurry w)) {b : E → E} (hb : ContDiff ℝ 1 b) (c : E) {R T t K : ℝ}
    (hr : 0 < R * (T - t)) (hw0 : ∀ x ∈ closedBall c (R * (T - t)), 0 ≤ w t x)
    (hbR : ∀ x ∈ sphere c (R * (T - t)), ‖b x‖ ≤ R)
    (hbK : ∀ x ∈ ball c (R * (T - t)), LinearMap.trace ℝ E (fderiv ℝ b x : E →ₗ[ℝ] E) ≤ K) :
    deriv (fun s ↦ ∫ x in ball c (R * (T - s)), w s x ∂μ) t ≤
      K * ∫ x in ball c (R * (T - t)), w t x ∂μ +
        ∫ x in ball c (R * (T - t)), |deriv (fun s ↦ w s x) t + fderiv ℝ (w t) x (b x)| ∂μ := by
  set r := R * (T - t)
  have hwt : ContDiff ℝ 1 (w t) := hw.uncurry_left t
  have hρ : HasDerivAt (fun s ↦ R * (T - s)) (-R) t := by
    simpa using ((hasDerivAt_id t).const_sub T).const_mul R
  rw [(hasDerivAt_setIntegral_ball_comp c (fun x _ ↦ hw.contDiffAt) hρ hr).deriv]
  simp only [smul_eq_mul]
  -- The time derivative of `w`, the residual and the divergence of `w b` are continuous.
  have hdt : Continuous fun x ↦ deriv (fun s ↦ w s x) t :=
    (continuous_iff_continuousAt.2 fun _ ↦
      (hw.contDiffAt.contDiffAt_deriv_fst (m := 0) (by simp)).continuousAt).comp
      (continuous_const.prodMk continuous_id)
  have hres : Continuous fun x ↦ deriv (fun s ↦ w s x) t + fderiv ℝ (w t) x (b x) :=
    hdt.add ((hwt.continuous_fderiv one_ne_zero).clm_apply hb.continuous)
  have hV : ContDiff ℝ 1 fun y ↦ w t y • b y := hwt.smul hb
  have hdiv : Continuous fun x ↦
      LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ w t y • b y) x : E →ₗ[ℝ] E) :=
    continuous_trace.comp (hV.continuous_fderiv one_ne_zero)
  -- Pointwise, `∂ₜw ≤ K w + |∂ₜw + Dw (b)| - div (w b)` on the ball.
  have hpoint : ∀ x ∈ ball c r, deriv (fun s ↦ w s x) t ≤ K * w t x +
      |deriv (fun s ↦ w s x) t + fderiv ℝ (w t) x (b x)| -
        LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ w t y • b y) x : E →ₗ[ℝ] E) := fun x hx ↦ by
    rw [trace_fderiv_smul (hwt.differentiable one_ne_zero x) (hb.differentiable one_ne_zero x)]
    have := mul_le_mul_of_nonneg_left (hbK x hx) (hw0 x (ball_subset_closedBall hx))
    have := le_abs_self (deriv (fun s ↦ w s x) t + fderiv ℝ (w t) x (b x))
    linarith
  have i₁ : IntegrableOn (fun x ↦ K * w t x) (ball c r) μ :=
    hwt.continuous.continuousOn.integrableOn_ball.const_mul K
  have i₂ : IntegrableOn (fun x ↦ |deriv (fun s ↦ w s x) t + fderiv ℝ (w t) x (b x)|)
      (ball c r) μ := hres.abs.continuousOn.integrableOn_ball
  have i₁₂ : IntegrableOn (fun x ↦ K * w t x +
      |deriv (fun s ↦ w s x) t + fderiv ℝ (w t) x (b x)|) (ball c r) μ := i₁.add i₂
  have i₃ : IntegrableOn (fun x ↦
      LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ w t y • b y) x : E →ₗ[ℝ] E)) (ball c r) μ :=
    hdiv.continuousOn.integrableOn_ball
  have hmono : ∫ x in ball c r, deriv (fun s ↦ w s x) t ∂μ ≤ ∫ x in ball c r, (K * w t x +
      |deriv (fun s ↦ w s x) t + fderiv ℝ (w t) x (b x)| -
        LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ w t y • b y) x : E →ₗ[ℝ] E)) ∂μ :=
    setIntegral_mono_on hdt.continuousOn.integrableOn_ball (i₁₂.sub i₃) measurableSet_ball hpoint
  rw [integral_sub i₁₂ i₃, integral_add i₁ i₂, integral_const_mul,
    setIntegral_ball_trace_fderiv (μ := μ) c hr.le fun x _ ↦ hV.contDiffAt] at hmono
  have hflux := hwt.continuous.neg_mul_le_mul_integral_toSphere_inner (μ := μ) hb.continuous c
    hr (fun x hx ↦ hw0 x (sphere_subset_closedBall hx)) hbR
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Two functions of time and space which agree near `(t, x)` have the same value, time
derivative and spatial derivative at `(t, x)`. -/
private theorem jet_eq_of_eventuallyEq {w w' : ℝ → E → ℝ} {t : ℝ} {x : E}
    (h : uncurry w' =ᶠ[𝓝 (t, x)] uncurry w) :
    w' t x = w t x ∧ deriv (fun s ↦ w' s x) t = deriv (fun s ↦ w s x) t ∧
      fderiv ℝ (w' t) x = fderiv ℝ (w t) x := by
  have hT : (fun s ↦ w' s x) =ᶠ[𝓝 t] fun s ↦ w s x :=
    h.comp_tendsto ((continuous_id.prodMk continuous_const).tendsto' t (t, x) rfl)
  have hX : w' t =ᶠ[𝓝 x] w t :=
    h.comp_tendsto ((continuous_const.prodMk continuous_id).tendsto' x (t, x) rfl)
  exact ⟨h.eq_of_nhds, hT.deriv_eq, hX.fderiv_eq⟩

/-- **The energy inequality on a shrinking ball.** Let `B = B(c, R (T - t))` have positive radius,
let `w : ℝ → E → ℝ` be `C¹` jointly in `(t, x)` at every point of `{t} × closure B`, and let
`b : E → E` be `C¹` at every point of `closure B`. If `w t ≥ 0` on the closed ball, `‖b‖ ≤ R` on
its boundary and `div b ≤ K` on it, then the derivative at `t` of `s ↦ ∫_{B(c, R (T - s))} w s`
is at most `K ∫_B w t + ∫_B |∂ₜw + Dw (b)|`. -/
theorem deriv_setIntegral_ball_shrinking_le {w : ℝ → E → ℝ} {b : E → E} (c : E) {R T t K : ℝ}
    (hr : 0 < R * (T - t))
    (hw : ∀ x ∈ closedBall c (R * (T - t)), ContDiffAt ℝ 1 (uncurry w) (t, x))
    (hb : ∀ x ∈ closedBall c (R * (T - t)), ContDiffAt ℝ 1 b x)
    (hw0 : ∀ x ∈ closedBall c (R * (T - t)), 0 ≤ w t x)
    (hbR : ∀ x ∈ sphere c (R * (T - t)), ‖b x‖ ≤ R)
    (hbK : ∀ x ∈ ball c (R * (T - t)), LinearMap.trace ℝ E (fderiv ℝ b x : E →ₗ[ℝ] E) ≤ K) :
    deriv (fun s ↦ ∫ x in ball c (R * (T - s)), w s x ∂μ) t ≤
      K * ∫ x in ball c (R * (T - t)), w t x ∂μ +
        ∫ x in ball c (R * (T - t)), |deriv (fun s ↦ w s x) t + fderiv ℝ (w t) x (b x)| ∂μ := by
  -- Replace `w` and `b` by globally `C¹` functions agreeing with them near the closed ball.
  have hK : IsCompact ({t} ×ˢ closedBall c (R * (T - t)) : Set (ℝ × E)) :=
    isCompact_singleton.prod (isCompact_closedBall c (R * (T - t)))
  obtain ⟨g, hg, -, hgw⟩ := hK.exists_contDiff_eventuallyEq 1 (f := uncurry w) fun p hp ↦ by
      obtain ⟨t', x⟩ := p
      obtain ⟨rfl, hx⟩ := hp
      exact hw x hx
  obtain ⟨b', hb', -, hbb⟩ :=
    (isCompact_closedBall c (R * (T - t))).exists_contDiff_eventuallyEq 1 hb
  have hg' : ContDiff ℝ 1 (uncurry (curry g)) := by simpa using hg
  have hj (x : E) (hx : x ∈ closedBall c (R * (T - t))) :=
    jet_eq_of_eventuallyEq (w' := curry g) (by simpa using hgw (t, x) ⟨rfl, hx⟩)
  have hρ : HasDerivAt (fun s ↦ R * (T - s)) (-R) t := by
    simpa using ((hasDerivAt_id t).const_sub T).const_mul R
  have h := deriv_setIntegral_ball_shrinking_le_of_contDiff (μ := μ) hg' hb' c hr
    (fun x hx ↦ by rw [(hj x hx).1]; exact hw0 x hx)
    (fun x hx ↦ by rw [(hbb x (sphere_subset_closedBall hx)).eq_of_nhds]; exact hbR x hx)
    (fun x hx ↦ by rw [(hbb x (ball_subset_closedBall hx)).fderiv_eq]; exact hbK x hx)
  rw [(hasDerivAt_setIntegral_ball_comp c (fun x _ ↦ hg'.contDiffAt) hρ hr).deriv] at h
  rw [(hasDerivAt_setIntegral_ball_comp c hw hρ hr).deriv]
  -- Every term only sees values near the closed ball, where the replacements agree.
  have hmem (θ : sphere (0 : E) 1) : c + (R * (T - t)) • (θ : E) ∈ closedBall c (R * (T - t)) :=
    sphere_subset_closedBall (by
      rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
        Real.norm_eq_abs, abs_of_pos hr])
  have e₁ : ∫ x in ball c (R * (T - t)), deriv (fun s ↦ curry g s x) t ∂μ =
      ∫ x in ball c (R * (T - t)), deriv (fun s ↦ w s x) t ∂μ :=
    setIntegral_congr_fun measurableSet_ball fun x hx ↦ (hj x (ball_subset_closedBall hx)).2.1
  have e₂ : ∫ θ : sphere (0 : E) 1, curry g t (c + (R * (T - t)) • (θ : E)) ∂μ.toSphere =
      ∫ θ : sphere (0 : E) 1, w t (c + (R * (T - t)) • (θ : E)) ∂μ.toSphere :=
    integral_congr_ae (.of_forall fun θ ↦ (hj _ (hmem θ)).1)
  have e₃ : ∫ x in ball c (R * (T - t)), curry g t x ∂μ = ∫ x in ball c (R * (T - t)), w t x ∂μ :=
    setIntegral_congr_fun measurableSet_ball fun x hx ↦ (hj x (ball_subset_closedBall hx)).1
  have e₄ : ∫ x in ball c (R * (T - t)),
      |deriv (fun s ↦ curry g s x) t + fderiv ℝ (curry g t) x (b' x)| ∂μ =
      ∫ x in ball c (R * (T - t)), |deriv (fun s ↦ w s x) t + fderiv ℝ (w t) x (b x)| ∂μ :=
    setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
      rw [(hj x (ball_subset_closedBall hx)).2.1, (hj x (ball_subset_closedBall hx)).2.2,
        (hbb x (ball_subset_closedBall hx)).eq_of_nhds]
  rwa [e₁, e₂, e₃, e₄] at h

omit [MeasurableSpace E] [BorelSpace E] in
/-- The closed cone `{(s, x) : s ∈ [a, d], x ∈ closedBall c (R (T - s))}` is compact. -/
private theorem isCompact_cone (c : E) (R T a d : ℝ) :
    IsCompact {p : ℝ × E | p.1 ∈ Icc a d ∧ p.2 ∈ closedBall c (R * (T - p.1))} := by
  refine ((isCompact_Icc (a := a) (b := d)).prod
    (isCompact_closedBall c (|R| * (|T| + |a| + |d|)))).of_isClosed_subset
    ((isClosed_Icc.preimage continuous_fst).inter (isClosed_le (continuous_snd.dist
      continuous_const) (continuous_const.mul (continuous_const.sub continuous_fst))))
    fun p hp ↦ ⟨hp.1, mem_closedBall.2 ((mem_closedBall.1 hp.2).trans ?_)⟩
  have h1 : |p.1| ≤ |a| + |d| := abs_le.2 ⟨by linarith [neg_abs_le a, hp.1.1, abs_nonneg d],
    by linarith [le_abs_self d, hp.1.2, abs_nonneg a]⟩
  calc R * (T - p.1) ≤ |R * (T - p.1)| := le_abs_self _
    _ = |R| * |T - p.1| := abs_mul _ _
    _ ≤ |R| * (|T| + |a| + |d|) := mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans (by linarith)) (abs_nonneg R)

/-- The integral of the residual `|∂ₜw + Dw (b)|` over the shrinking ball `B(c, R (T - s))` is
continuous in `s` on `[a, d]` when `w` is `C¹` and `b` is continuous at every point of the closed
cone over `[a, d]`. -/
private theorem continuousOn_integral_residual {w : ℝ → E → ℝ} {b : ℝ → E → E} (c : E)
    {R T a d : ℝ} (hr : ∀ s ∈ Icc a d, 0 < R * (T - s))
    (hw : ∀ s ∈ Icc a d, ∀ x ∈ closedBall c (R * (T - s)), ContDiffAt ℝ 1 (uncurry w) (s, x))
    (hb : ContinuousOn (uncurry b)
      {p : ℝ × E | p.1 ∈ Icc a d ∧ p.2 ∈ closedBall c (R * (T - p.1))}) :
    ContinuousOn (fun s ↦ ∫ x in ball c (R * (T - s)),
      |deriv (fun σ ↦ w σ x) s + fderiv ℝ (w s) x (b s x)| ∂μ) (Icc a d) := by
  set C := {p : ℝ × E | p.1 ∈ Icc a d ∧ p.2 ∈ closedBall c (R * (T - p.1))}
  have hC : IsCompact C := isCompact_cone c R T a d
  -- Extend `w` to a globally `C¹` function and `b` to a continuous one (Tietze).
  obtain ⟨g, hg, -, hgw⟩ := hC.exists_contDiff_eventuallyEq 1 fun p hp ↦ hw p.1 hp.1 p.2 hp.2
  obtain ⟨B, hB⟩ := ContinuousMap.exists_restrict_eq hC.isClosed ⟨C.domRestrict (uncurry b),
    hb.domRestrict⟩
  have hBb (p : ℝ × E) (hp : p ∈ C) : B p = uncurry b p := DFunLike.congr_fun hB ⟨p, hp⟩
  have hg' : ContDiff ℝ 1 (uncurry (curry g)) := by simpa using hg
  have hgc : Continuous fun p : ℝ × E ↦
      |deriv (fun σ ↦ curry g σ p.2) p.1 + fderiv ℝ (curry g p.1) p.2 (B p)| :=
    ((continuous_iff_continuousAt.2 fun _ ↦
      (hg'.contDiffAt.contDiffAt_deriv_fst (m := 0) (by simp)).continuousAt).add
      ((continuous_fderiv_slice_right hg').clm_apply B.continuous)).abs
  refine ContinuousOn.congr (fun s hs ↦ (hgc.continuousAt_setIntegral_ball
    (g := fun s x ↦ |deriv (fun σ ↦ curry g σ x) s + fderiv ℝ (curry g s) x (B (s, x))|)
    (c := fun _ ↦ c) (r := fun s ↦ R * (T - s)) continuousAt_const (by fun_prop)
    (Measure.addHaar_sphere_of_ne_zero μ c (hr s hs).ne')).continuousWithinAt) fun s hs ↦ ?_
  refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
  have hp : (s, x) ∈ C := ⟨hs, ball_subset_closedBall hx⟩
  obtain ⟨-, h₁, h₂⟩ := jet_eq_of_eventuallyEq (w' := curry g) (by simpa using hgw (s, x) hp)
  simp only [h₁, h₂, hBb (s, x) hp, uncurry_apply_pair]

/-- **Grönwall's inequality on a shrinking ball.** Let `w : ℝ → E → ℝ` be `C¹` jointly in `(s, x)`
and `b : ℝ → E → E` jointly continuous at every point of the closed cone
`{(s, x) : s ∈ [a, d], x ∈ closedBall c (R (T - s))}`, with `b s` also `C¹` in space at every
point of the slice of the cone at `s`. For `s ∈ [a, d]` let the ball `B(c, R (T - s))` have
positive radius, with `w s ≥ 0` on its closure, `‖b s‖ ≤ R` on its boundary and `div (b s) ≤ K`
on it, `K ≥ 0`. Then for `t ∈ [a, d]`,
`∫_{B(c, R (T - t))} w t` is at most
`(∫_{B(c, R (T - a))} w a + ∫_a^d ∫_{B(c, R (T - s))} |∂ₜw + Dw (b)| ds) e ^ (K (t - a))`. -/
theorem setIntegral_ball_shrinking_le_mul_exp {w : ℝ → E → ℝ} {b : ℝ → E → E} (c : E)
    {R T a d K : ℝ} (hK : 0 ≤ K) (hr : ∀ s ∈ Icc a d, 0 < R * (T - s))
    (hw : ∀ s ∈ Icc a d, ∀ x ∈ closedBall c (R * (T - s)), ContDiffAt ℝ 1 (uncurry w) (s, x))
    (hb : ContinuousOn (uncurry b)
      {p : ℝ × E | p.1 ∈ Icc a d ∧ p.2 ∈ closedBall c (R * (T - p.1))})
    (hb₁ : ∀ s ∈ Icc a d, ∀ x ∈ closedBall c (R * (T - s)), ContDiffAt ℝ 1 (b s) x)
    (hw0 : ∀ s ∈ Icc a d, ∀ x ∈ closedBall c (R * (T - s)), 0 ≤ w s x)
    (hbR : ∀ s ∈ Icc a d, ∀ x ∈ sphere c (R * (T - s)), ‖b s x‖ ≤ R)
    (hbK : ∀ s ∈ Icc a d, ∀ x ∈ ball c (R * (T - s)),
      LinearMap.trace ℝ E (fderiv ℝ (b s) x : E →ₗ[ℝ] E) ≤ K) {t : ℝ} (ht : t ∈ Icc a d) :
    ∫ x in ball c (R * (T - t)), w t x ∂μ ≤
      (∫ x in ball c (R * (T - a)), w a x ∂μ + ∫ s in a..d, ∫ x in ball c (R * (T - s)),
        |deriv (fun σ ↦ w σ x) s + fderiv ℝ (w s) x (b s x)| ∂μ) * Real.exp (K * (t - a)) := by
  set e : ℝ → ℝ := fun s ↦ ∫ x in ball c (R * (T - s)), w s x ∂μ
  set g : ℝ → ℝ := fun s ↦ ∫ x in ball c (R * (T - s)),
    |deriv (fun σ ↦ w σ x) s + fderiv ℝ (w s) x (b s x)| ∂μ
  have hg : ContinuousOn g (Icc a d) := continuousOn_integral_residual c hr hw hb
  have hρ (s : ℝ) : HasDerivAt (fun s ↦ R * (T - s)) (-R) s := by
    simpa using ((hasDerivAt_id s).const_sub T).const_mul R
  have hdiff (s : ℝ) (hs : s ∈ Icc a d) : DifferentiableAt ℝ e s :=
    (hasDerivAt_setIntegral_ball_comp c (hw s hs) (hρ s) (hr s hs)).differentiableAt
  have he : ContinuousOn e (Icc a d) := fun s hs ↦ (hdiff s hs).continuousAt.continuousWithinAt
  have hderiv (s : ℝ) (hs : s ∈ Icc a d) : deriv e s ≤ K * e s + g s :=
    deriv_setIntegral_ball_shrinking_le c (hr s hs) (hw s hs) (hb₁ s hs) (hw0 s hs) (hbR s hs)
      (hbK s hs)
  -- Integrate the differential inequality and apply Grönwall's inequality.
  have hint (τ : ℝ) (hτ : τ ∈ Icc a d) : e τ ≤ (e a + ∫ s in a..d, g s) + K * ∫ s in a..τ, e s := by
    have hsub : Icc a τ ⊆ Icc a d := Icc_subset_Icc_right hτ.2
    have hFTC : e τ - e a ≤ ∫ s in a..τ, (K * e s + g s) :=
      intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hτ.1 (he.mono hsub)
      (fun s hs ↦ (hdiff s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt.hasDerivWithinAt)
      (((he.mono hsub).const_mul K).add (hg.mono hsub)).integrableOn_Icc
      (fun s hs ↦ hderiv s (hsub (Ioo_subset_Icc_self hs)))
    rw [intervalIntegral.integral_add
      (((he.mono hsub).intervalIntegrable_of_Icc hτ.1).const_mul K)
      ((hg.mono hsub).intervalIntegrable_of_Icc hτ.1),
      intervalIntegral.integral_const_mul] at hFTC
    have hprefix := intervalIntegral.integral_mono_interval (μ := volume) le_rfl hτ.1 hτ.2
      (.of_forall fun s ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (hg.intervalIntegrable_of_Icc (hτ.1.trans hτ.2))
    linarith
  exact le_mul_exp_of_le_add_mul_integral he.integrableOn_Icc hK
    ((ae_restrict_mem measurableSet_Icc).mono hint) ht (hint t ht)

end TauCeti
