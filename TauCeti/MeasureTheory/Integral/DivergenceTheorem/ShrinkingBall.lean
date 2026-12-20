/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.Ball

/-!
# Reynolds transport and energy estimates on shrinking balls

Let `E` be a finite-dimensional real inner product space of dimension `n` with an additive Haar
measure `μ`, and let `f : ℝ → E → ℝ` be `C¹` jointly in `(t, x)`. The **Reynolds transport
theorem** on a moving ball says that for a radius `ρ` differentiable at `t` with `ρ t > 0`,

`d/dt ∫_{B(c, ρ t)} f t = ∫_{B(c, ρ t)} ∂ₜf t + ρ' t · ρ(t) ^ (n - 1) ∫_S f t (c + ρ(t) θ) dθ`,

the second term being the flux swept across the moving boundary, with the surface measure
`μ.toSphere` of the unit sphere `S`.

For a ball `B(c, R (T - t))` shrinking at speed `R` and a vector field `b` with `‖b‖ ≤ R` on its
boundary, the divergence theorem applied to `w b` turns this into an energy inequality for a
nonnegative density `w`: the boundary terms have a sign, and

`d/dt ∫_{B} w ≤ K ∫_{B} w + ∫_{B} |∂ₜw + Dw (b)|`

when `div b ≤ K` on the ball. Grönwall's inequality then bounds `∫_{B(c, R (T - t))} w t` by its
value at an earlier time and the integral of the transport residual `∂ₜw + Dw (b)`. This is the
cone comparison in Evans's proof of the uniqueness of semiconcave weak solutions of the
Hamilton–Jacobi equation, where `w` is a cutoff of the difference of two solutions and `b` the
mollified averaged drift.

## Main statements

* `TauCeti.hasDerivAt_setIntegral_ball_comp`: Reynolds transport on a ball of moving radius.
* `TauCeti.deriv_setIntegral_ball_shrinking_le`: the energy inequality on a shrinking ball.
* `TauCeti.setIntegral_ball_shrinking_le_mul_exp`: its integrated Grönwall form.

## Provenance

Adapted from `PDE.Analysis.hasDerivAt_ballIntegral_moving`, `neg_sphereIntegral_flux_sub_le_zero`,
`deriv_ballIntegral_shrinking_le` and `ballIntegral_shrinking_le_mul_exp` of PDEAtlas
(https://github.com/lean-dojo/PDEAtlas), commit `3109340`,
`PDE/Analysis/Calculus/MovingBall.lean`, `PDE/Analysis/Calculus/TransportCone.lean` and
`PDE/Analysis/Calculus/TransportConeGronwall.lean`, Apache-2.0. Here the space is any
finite-dimensional real inner product space with any additive Haar measure instead of `ℝ^n`,
balls and spheres are integrated with Mathlib's `Measure.toSphere` as in
`TauCeti.setIntegral_ball_trace_fderiv`, the divergence is `LinearMap.trace` of the derivative,
and the radial derivative of ball integrals and Grönwall's inequality are Tau Ceti's
`ContinuousOn.hasDerivAt_setIntegral_ball` and `TauCeti.le_mul_exp_of_le_add_mul_integral`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, App. C.4, Theorem 6, and §3.3.3(b), proof of Theorem 7,
  steps 4 to 6.
-/

public section

noncomputable section

open Set Function MeasureTheory Metric Filter Module
open scoped Topology RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Spheres of positive radius are null for an additive Haar measure, in every dimension. -/
private theorem measure_sphere_eq_zero (c : E) {r : ℝ} (hr : 0 < r) : μ (sphere c r) = 0 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · convert measure_empty (μ := μ)
    ext x
    simp [Subsingleton.elim x c, hr.ne]
  · exact Measure.addHaar_sphere μ c r

/-- For a jointly continuous `g`, the ball integral `∫_{B(c, r)} g s` is continuous in `(s, r)`
at every point with `r > 0`. -/
private theorem continuousAt_setIntegral_ball {g : ℝ → E → ℝ} (hg : Continuous (uncurry g))
    (c : E) {p : ℝ × ℝ} (hp : 0 < p.2) :
    ContinuousAt (fun q : ℝ × ℝ ↦ ∫ x in ball c q.2, g q.1 x ∂μ) p := by
  obtain ⟨s₀, r₀⟩ := p
  set K := closedBall c (r₀ + 1)
  have : IsFiniteMeasure (μ.restrict K) :=
    isFiniteMeasure_restrict.2 (isCompact_closedBall c _).measure_lt_top.ne
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall c (r₀ + 1))).exists_bound_of_continuousOn
      (hg.continuousOn (s := Icc (s₀ - 1) (s₀ + 1) ×ˢ K))
  have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝 (s₀, r₀), q.1 ∈ Icc (s₀ - 1) (s₀ + 1) ∧ q.2 < r₀ + 1 :=
    (continuous_fst.continuousAt.eventually (Icc_mem_nhds (by linarith) (by linarith))).and
      (continuous_snd.continuousAt.eventually (gt_mem_nhds (by simp)))
  -- On `K` the ball integral is the integral of an indicator, which converges off the null sphere.
  have heq : (fun q : ℝ × ℝ ↦ ∫ x in K, (ball c q.2).indicator (g q.1) x ∂μ) =ᶠ[𝓝 (s₀, r₀)]
      fun q ↦ ∫ x in ball c q.2, g q.1 x ∂μ := by
    filter_upwards [hnear] with q hq
    rw [setIntegral_indicator measurableSet_ball,
      inter_eq_right.2 (ball_subset_closedBall.trans (closedBall_subset_closedBall hq.2.le))]
  refine ContinuousAt.congr ?_ heq
  refine continuousAt_of_dominated (bound := fun _ ↦ M) ?_ ?_ (integrable_const M) ?_
  · exact .of_forall fun q ↦
      ((hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).indicator
        measurableSet_ball
  · filter_upwards [hnear] with q hq
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    exact (norm_indicator_le_norm_self _ _).trans (hM (q.1, x) ⟨hq.1, hx⟩)
  · have hnull : ∀ᵐ x ∂μ.restrict K, x ∉ sphere c r₀ :=
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (measure_sphere_eq_zero c hp))
    filter_upwards [hnull] with x hx
    have hgx : Continuous fun q : ℝ × ℝ ↦ g q.1 x :=
      hg.comp (continuous_fst.prodMk continuous_const)
    rcases lt_or_gt_of_ne (fun h : dist x c = r₀ ↦ hx (mem_sphere.2 h)) with h | h
    · refine hgx.continuousAt.congr ?_
      filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds h)] with q hq
      exact (indicator_of_mem (mem_ball.2 hq) _).symm
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds h)] with q hq
      exact (indicator_of_notMem (fun hb ↦ (mem_ball.1 hb).not_gt hq) _).symm

/-- The flux `r ^ (n - 1) ∫_S g s (c + r θ) dθ` of a jointly continuous `g` through the sphere of
radius `r` is continuous in `(s, r)`. -/
private theorem continuous_mul_integral_toSphere {g : ℝ → E → ℝ} (hg : Continuous (uncurry g))
    (c : E) :
    Continuous fun q : ℝ × ℝ ↦ q.2 ^ (finrank ℝ E - 1) *
      ∫ θ : sphere (0 : E) 1, g q.1 (c + q.2 • (θ : E)) ∂μ.toSphere := by
  refine (continuous_snd.pow _).mul ?_
  simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
    (μ := μ.toSphere) (f := fun (q : ℝ × ℝ) (θ : sphere (0 : E) 1) ↦ g q.1 (c + q.2 • (θ : E)))
    (hg.comp (f := fun p : (ℝ × ℝ) × sphere (0 : E) 1 ↦ (p.1.1, c + p.1.2 • (p.2 : E)))
      (by fun_prop)) isCompact_univ

/-- The time derivative of a ball integral of a jointly `C¹` density, at a fixed radius. -/
private theorem hasDerivAt_setIntegral_ball_left {f : ℝ → E → ℝ} (hf : ContDiff ℝ 1 (uncurry f))
    (c : E) (t r : ℝ) :
    HasDerivAt (fun s ↦ ∫ x in ball c r, f s x ∂μ)
      (∫ x in ball c r, fderiv ℝ (uncurry f) (t, x) (1, 0) ∂μ) t := by
  have hf' : Continuous fun p : ℝ × E ↦ fderiv ℝ (uncurry f) p (1, 0) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hslice (s : ℝ) : Continuous (f s) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_closedBall c r)).exists_bound_of_continuousOn
    (hf'.continuousOn (s := Icc (t - 1) (t + 1) ×ˢ closedBall c r))
  have : IsFiniteMeasure (μ.restrict (ball c r)) :=
    isFiniteMeasure_restrict.2 (measure_ball_lt_top (μ := μ)).ne
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.restrict (ball c r))
    (F := fun s x ↦ f s x) (F' := fun s x ↦ fderiv ℝ (uncurry f) (s, x) (1, 0))
    (bound := fun _ ↦ M) (Icc_mem_nhds (by linarith : t - 1 < t) (by linarith : t < t + 1))
    (.of_forall fun s ↦ (hslice s).aestronglyMeasurable)
    (((hslice t).continuousOn.integrableOn_compact (isCompact_closedBall c r)).mono_set
      ball_subset_closedBall)
    (hf'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable ?_
    (integrable_const M) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx s hs
    exact hM (s, x) ⟨hs, ball_subset_closedBall hx⟩
  · exact .of_forall fun x s _ ↦ hasDerivAt_slice_left (u := uncurry f)
      ((hf.differentiable one_ne_zero) (s, x))

/-- **Reynolds transport on a ball of moving radius.** Let `f : ℝ → E → ℝ` be `C¹` jointly in
`(t, x)` and let the radius `ρ` have derivative `ρ'` at `t`, with `ρ t > 0`. Then
`t ↦ ∫_{B(c, ρ t)} f t` has derivative
`∫_{B(c, ρ t)} ∂ₜf t + ρ' · ρ(t) ^ (n - 1) ∫_S f t (c + ρ(t) θ) dθ` at `t`, where `n` is the
dimension of `E` and `S` the unit sphere with the surface measure `μ.toSphere`. -/
theorem hasDerivAt_setIntegral_ball_comp {f : ℝ → E → ℝ} (hf : ContDiff ℝ 1 (uncurry f))
    (c : E) {ρ : ℝ → ℝ} {t ρ' : ℝ} (hρ : HasDerivAt ρ ρ' t) (hρt : 0 < ρ t) :
    HasDerivAt (fun s ↦ ∫ x in ball c (ρ s), f s x ∂μ)
      ((∫ x in ball c (ρ t), deriv (fun s ↦ f s x) t ∂μ) + ρ' * (ρ t ^ (finrank ℝ E - 1) *
        ∫ θ : sphere (0 : E) 1, f t (c + ρ t • (θ : E)) ∂μ.toSphere)) t := by
  have hft : Continuous (uncurry fun s x ↦ fderiv ℝ (uncurry f) (s, x) (1, 0)) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  let Φ : ℝ → ℝ → ℝ := fun s r ↦ ∫ x in ball c r, f s x ∂μ
  let L₁ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun s r ↦ ContinuousLinearMap.toSpanSingleton ℝ
    (∫ x in ball c r, fderiv ℝ (uncurry f) (s, x) (1, 0) ∂μ)
  let L₂ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun s r ↦ ContinuousLinearMap.toSpanSingleton ℝ
    (r ^ (finrank ℝ E - 1) * ∫ θ : sphere (0 : E) 1, f s (c + r • (θ : E)) ∂μ.toSphere)
  have hspan : Continuous fun a : ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ a :=
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous
  -- The partial derivatives of `Φ` in time and radius, and their continuity at `(t, ρ t)`.
  have h₁ : ∀ᶠ q in 𝓝 (t, ρ t), HasFDerivAt (Φ · q.2) (uncurry L₁ q) q.1 :=
    .of_forall fun q ↦ (hasDerivAt_setIntegral_ball_left hf c q.1 q.2).hasFDerivAt
  have h₂ : ∀ᶠ q in 𝓝 (t, ρ t), HasFDerivAt (Φ q.1 ·) (uncurry L₂ q) q.2 := by
    filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds hρt)] with q hq
    have hq1 : Continuous (f q.1) := hf.continuous.comp (continuous_const.prodMk continuous_id)
    have h := (hq1.continuousOn (s := closedBall c (q.2 + 1))).hasDerivAt_setIntegral_ball (μ := μ)
      (show q.2 ∈ Ioo 0 (q.2 + 1) from ⟨hq, by linarith⟩)
    rw [smul_eq_mul] at h
    exact h.hasFDerivAt
  have hc₁ : ContinuousAt (uncurry L₁) (t, ρ t) :=
    hspan.continuousAt.comp (continuousAt_setIntegral_ball hft c hρt)
  have hc₂ : ContinuousAt (uncurry L₂) (t, ρ t) :=
    (hspan.comp (continuous_mul_integral_toSphere (μ := μ) hf.continuous c)).continuousAt
  have h := (hasStrictFDerivAt_uncurry_coprod (f₁ := L₁) (f₂ := L₂) h₁ h₂ hc₁ hc₂).hasFDerivAt
    |>.comp_hasDerivAt (f := fun s ↦ (s, ρ s)) t ((hasDerivAt_id' t).prodMk hρ)
  simp only [ContinuousLinearMap.coprod_apply] at h
  refine h.congr_deriv ?_
  change L₁ t (ρ t) 1 + L₂ t (ρ t) ρ' = _
  simp only [L₁, L₂, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
  exact fderiv_apply_mk_one_zero (u := uncurry f) ((hf.differentiable one_ne_zero) (t, x))

/-- On the sphere of radius `r > 0` about `c`, a nonnegative density `w` and a field `b` with
`‖b‖ ≤ R` there have outward flux `r ^ (n - 1) ∫_S w ⟪b, θ⟫ dθ` at least `-R` times the flux of
`w`. -/
private theorem neg_mul_le_mul_integral_toSphere_inner {w : E → ℝ} {b : E → E}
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

/-- **The energy inequality on a shrinking ball.** Let `w : ℝ → E → ℝ` be `C¹` jointly in
`(t, x)` and `b : E → E` be `C¹`, and let `B = B(c, R (T - t))` have positive radius. If `w t ≥ 0`
on the closed ball, `‖b‖ ≤ R` on its boundary and `div b ≤ K` on it, then the derivative at `t`
of `s ↦ ∫_{B(c, R (T - s))} w s` is at most `K ∫_B w t + ∫_B |∂ₜw + Dw (b)|`. -/
theorem deriv_setIntegral_ball_shrinking_le {w : ℝ → E → ℝ} (hw : ContDiff ℝ 1 (uncurry w))
    {b : E → E} (hb : ContDiff ℝ 1 b) (c : E) {R T t K : ℝ} (hr : 0 < R * (T - t))
    (hw0 : ∀ x ∈ closedBall c (R * (T - t)), 0 ≤ w t x)
    (hbR : ∀ x ∈ sphere c (R * (T - t)), ‖b x‖ ≤ R)
    (hbK : ∀ x ∈ ball c (R * (T - t)), LinearMap.trace ℝ E (fderiv ℝ b x : E →ₗ[ℝ] E) ≤ K) :
    deriv (fun s ↦ ∫ x in ball c (R * (T - s)), w s x ∂μ) t ≤
      K * ∫ x in ball c (R * (T - t)), w t x ∂μ +
        ∫ x in ball c (R * (T - t)), |deriv (fun s ↦ w s x) t + fderiv ℝ (w t) x (b x)| ∂μ := by
  set r := R * (T - t)
  have hwt : ContDiff ℝ 1 (w t) := hw.comp (contDiff_const.prodMk contDiff_id)
  have hρ : HasDerivAt (fun s ↦ R * (T - s)) (-R) t := by
    simpa using ((hasDerivAt_id t).const_sub T).const_mul R
  rw [(hasDerivAt_setIntegral_ball_comp hw c hρ hr).deriv]
  -- The time derivative of `w`, the residual and the divergence of `w b` are continuous.
  have hdt : Continuous fun x ↦ deriv (fun s ↦ w s x) t := by
    refine ((hw.continuous_fderiv one_ne_zero).clm_apply
      (continuous_const (y := ((1 : ℝ), (0 : E))))).comp
        ((continuous_const (y := t)).prodMk continuous_id) |>.congr fun x ↦ ?_
    exact fderiv_apply_mk_one_zero (u := uncurry w) ((hw.differentiable one_ne_zero) (t, x))
  have hres : Continuous fun x ↦ deriv (fun s ↦ w s x) t + fderiv ℝ (w t) x (b x) :=
    hdt.add ((hwt.continuous_fderiv one_ne_zero).clm_apply hb.continuous)
  have hV : ContDiff ℝ 1 fun y ↦ w t y • b y := hwt.smul hb
  have hdiv : Continuous fun x ↦
      LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ w t y • b y) x : E →ₗ[ℝ] E) :=
    ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional.comp
      (hV.continuous_fderiv one_ne_zero)
  have hint {g : E → ℝ} (hg : Continuous g) : IntegrableOn g (ball c r) μ :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall c r)).mono_set
      ball_subset_closedBall
  -- Pointwise, `∂ₜw ≤ K w + |∂ₜw + Dw (b)| - div (w b)` on the ball.
  have hpoint : ∀ x ∈ ball c r, deriv (fun s ↦ w s x) t ≤ K * w t x +
      |deriv (fun s ↦ w s x) t + fderiv ℝ (w t) x (b x)| -
        LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ w t y • b y) x : E →ₗ[ℝ] E) := fun x hx ↦ by
    rw [trace_fderiv_smul (hwt.differentiable one_ne_zero x) (hb.differentiable one_ne_zero x)]
    have := mul_le_mul_of_nonneg_left (hbK x hx) (hw0 x (ball_subset_closedBall hx))
    have := le_abs_self (deriv (fun s ↦ w s x) t + fderiv ℝ (w t) x (b x))
    linarith
  have i₁ : IntegrableOn (fun x ↦ K * w t x) (ball c r) μ := (hint hwt.continuous).const_mul K
  have i₂ : IntegrableOn (fun x ↦ |deriv (fun s ↦ w s x) t + fderiv ℝ (w t) x (b x)|)
    (ball c r) μ := hint hres.abs
  have i₁₂ : IntegrableOn (fun x ↦ K * w t x +
      |deriv (fun s ↦ w s x) t + fderiv ℝ (w t) x (b x)|) (ball c r) μ := i₁.add i₂
  have hmono : ∫ x in ball c r, deriv (fun s ↦ w s x) t ∂μ ≤ ∫ x in ball c r, (K * w t x +
      |deriv (fun s ↦ w s x) t + fderiv ℝ (w t) x (b x)| -
        LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ w t y • b y) x : E →ₗ[ℝ] E)) ∂μ :=
    setIntegral_mono_on (hint hdt) (i₁₂.sub (hint hdiv)) measurableSet_ball hpoint
  rw [integral_sub i₁₂ (hint hdiv), integral_add i₁ i₂, integral_const_mul,
    setIntegral_ball_trace_fderiv (μ := μ) c hr.le fun x _ ↦ hV.contDiffAt] at hmono
  have hflux := neg_mul_le_mul_integral_toSphere_inner (μ := μ) hwt.continuous hb.continuous c
    hr (fun x hx ↦ hw0 x (sphere_subset_closedBall hx)) hbR
  linarith

/-- **Grönwall's inequality on a shrinking ball.** Let `w : ℝ → E → ℝ` and `b : ℝ → E → E` be
`C¹` jointly in `(s, x)`, and for `s ∈ [a, d]` let the ball `B(c, R (T - s))` have positive radius
at most `L`, with `w s ≥ 0` on its closure, `‖b s‖ ≤ R` on its boundary and `div (b s) ≤ K` on it,
`K ≥ 0`. Then for `t ∈ [a, d]`, `∫_{B(c, R (T - t))} w t` is at most
`(∫_{B(c, R (T - a))} w a + ∫_a^d ∫_{closedBall c L} |∂ₜw + Dw (b)|) e ^ (K (t - a))`. -/
theorem setIntegral_ball_shrinking_le_mul_exp {w : ℝ → E → ℝ} (hw : ContDiff ℝ 1 (uncurry w))
    {b : ℝ → E → E} (hb : ContDiff ℝ 1 (uncurry b)) (c : E) {R T a d L K : ℝ} (hK : 0 ≤ K)
    (hr : ∀ s ∈ Icc a d, 0 < R * (T - s)) (hrL : ∀ s ∈ Icc a d, R * (T - s) ≤ L)
    (hw0 : ∀ s ∈ Icc a d, ∀ x ∈ closedBall c (R * (T - s)), 0 ≤ w s x)
    (hbR : ∀ s ∈ Icc a d, ∀ x ∈ sphere c (R * (T - s)), ‖b s x‖ ≤ R)
    (hbK : ∀ s ∈ Icc a d, ∀ x ∈ ball c (R * (T - s)),
      LinearMap.trace ℝ E (fderiv ℝ (b s) x : E →ₗ[ℝ] E) ≤ K) {t : ℝ} (ht : t ∈ Icc a d) :
    ∫ x in ball c (R * (T - t)), w t x ∂μ ≤
      (∫ x in ball c (R * (T - a)), w a x ∂μ + ∫ s in a..d, ∫ x in closedBall c L,
        |deriv (fun σ ↦ w σ x) s + fderiv ℝ (w s) x (b s x)| ∂μ) * Real.exp (K * (t - a)) := by
  set e : ℝ → ℝ := fun s ↦ ∫ x in ball c (R * (T - s)), w s x ∂μ
  -- The residual is the derivative of `w` in the direction `(1, b)`, so it is continuous.
  have hres (s : ℝ) (x : E) : deriv (fun σ ↦ w σ x) s + fderiv ℝ (w s) x (b s x) =
      fderiv ℝ (uncurry w) (s, x) (1, b s x) := by
    rw [fderiv_uncurry_apply ((hw.differentiable one_ne_zero) (s, x))]
    simp
  set g : ℝ → ℝ := fun s ↦ ∫ x in closedBall c L,
    |deriv (fun σ ↦ w σ x) s + fderiv ℝ (w s) x (b s x)| ∂μ
  have hgc : Continuous fun p : ℝ × E ↦
      |deriv (fun σ ↦ w σ p.2) p.1 + fderiv ℝ (w p.1) p.2 (b p.1 p.2)| := by
    simp_rw [hres]
    exact ((hw.continuous_fderiv one_ne_zero).clm_apply
      (continuous_const.prodMk hb.continuous)).abs
  have hg : Continuous g :=
    continuous_parametric_integral_of_continuous (f := fun s x ↦
      |deriv (fun σ ↦ w σ x) s + fderiv ℝ (w s) x (b s x)|) hgc (isCompact_closedBall c L)
  have hρ (s : ℝ) : HasDerivAt (fun s ↦ R * (T - s)) (-R) s := by
    simpa using ((hasDerivAt_id s).const_sub T).const_mul R
  have hdiff (s : ℝ) (hs : s ∈ Icc a d) : DifferentiableAt ℝ e s :=
    (hasDerivAt_setIntegral_ball_comp hw c (hρ s) (hr s hs)).differentiableAt
  have he : ContinuousOn e (Icc a d) := fun s hs ↦ (hdiff s hs).continuousAt.continuousWithinAt
  have hderiv (s : ℝ) (hs : s ∈ Icc a d) : deriv e s ≤ K * e s + g s := by
    refine (deriv_setIntegral_ball_shrinking_le hw (hb.comp (contDiff_const.prodMk contDiff_id))
      c (hr s hs) (hw0 s hs) (hbR s hs) (hbK s hs)).trans (add_le_add le_rfl ?_)
    refine setIntegral_mono_set ((hgc.comp (continuous_const.prodMk continuous_id)).continuousOn
      |>.integrableOn_compact (isCompact_closedBall c L)) (.of_forall fun _ ↦ abs_nonneg _) ?_
    exact .of_forall fun x hx ↦ closedBall_subset_closedBall (hrL s hs) (ball_subset_closedBall hx)
  -- Integrate the differential inequality and apply Grönwall's inequality.
  have hint (τ : ℝ) (hτ : τ ∈ Icc a d) : e τ ≤ (e a + ∫ s in a..d, g s) + K * ∫ s in a..τ, e s := by
    have hsub : Icc a τ ⊆ Icc a d := Icc_subset_Icc_right hτ.2
    have hFTC : e τ - e a ≤ ∫ s in a..τ, (K * e s + g s) :=
      intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hτ.1 (he.mono hsub)
      (fun s hs ↦ (hdiff s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt.hasDerivWithinAt)
      (((he.mono hsub).const_mul K).add hg.continuousOn).integrableOn_Icc
      (fun s hs ↦ hderiv s (hsub (Ioo_subset_Icc_self hs)))
    rw [intervalIntegral.integral_add
      (((he.mono hsub).intervalIntegrable_of_Icc hτ.1).const_mul K) (hg.intervalIntegrable a τ),
      intervalIntegral.integral_const_mul] at hFTC
    have hprefix := intervalIntegral.integral_mono_interval (μ := volume) le_rfl hτ.1 hτ.2
      (.of_forall fun s ↦ integral_nonneg fun _ ↦ abs_nonneg _) (hg.intervalIntegrable a d)
    linarith
  exact le_mul_exp_of_le_add_mul_integral he.integrableOn_Icc hK
    ((ae_restrict_mem measurableSet_Icc).mono hint) ht (hint t ht)

end TauCeti
