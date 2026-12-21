/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.Ball

/-!
# Energy and Grönwall estimates on shrinking balls

Let `E` be a finite-dimensional real inner product space of dimension `n` with an additive Haar
measure `μ`, and let `w : ℝ → E → ℝ` be `C¹` jointly in `(t, x)`. Combining the Reynolds transport
theorem on a moving ball (`ContDiff.hasDerivAt_setIntegral_ball_comp`) with the divergence theorem
on a ball (`TauCeti.setIntegral_ball_trace_fderiv`) yields an energy inequality for a nonnegative
density `w` on a ball `B = B(c, R (T - t))` shrinking at speed `R`: for a `C¹` vector field `b` with
`‖b‖ ≤ R` on the boundary sphere and `div b ≤ K` on `B`, the boundary terms have a sign and

`d/dt ∫_{B} w ≤ K ∫_{B} w + ∫_{B} |∂ₜw + Dw (b)|`.

Grönwall's inequality then bounds `∫_{B(c, R (T - t))} w t` by its value at an earlier time and the
integral of the transport residual `∂ₜw + Dw (b)`, assuming only that the time-dependent drift `b`
is jointly continuous and `C¹` in space at each time in the interval. This is the cone comparison
in Evans's proof of the uniqueness of semiconcave weak solutions of the Hamilton–Jacobi equation,
where `w` is a cutoff of the difference of two solutions and `b` the mollified averaged drift.

## Main statements

* `ContDiff.deriv_setIntegral_ball_shrinking_le`: the energy inequality on a shrinking ball.
* `ContDiff.setIntegral_ball_shrinking_le_mul_exp`: its integrated Grönwall form.

## Provenance

Adapted from `neg_sphereIntegral_flux_sub_le_zero`, `deriv_ballIntegral_shrinking_le` and
`ballIntegral_shrinking_le_mul_exp` of PDEAtlas (https://github.com/lean-dojo/PDEAtlas), commit
`3109340`, `PDE/Analysis/Calculus/TransportCone.lean` and
`PDE/Analysis/Calculus/TransportConeGronwall.lean`, Apache-2.0. Here the space is any
finite-dimensional real inner product space with any additive Haar measure instead of `ℝ^n`,
balls and spheres are integrated with Mathlib's `Measure.toSphere` as in
`TauCeti.setIntegral_ball_trace_fderiv`, the divergence is `LinearMap.trace` of the derivative,
and the moving-ball transport formula and Grönwall's inequality are
`ContDiff.hasDerivAt_setIntegral_ball_comp` and `TauCeti.le_mul_exp_of_le_add_mul_integral`.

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

/-- **The energy inequality on a shrinking ball.** Let `w : ℝ → E → ℝ` be `C¹` jointly in
`(t, x)` and `b : E → E` be `C¹`, and let `B = B(c, R (T - t))` have positive radius. If `w t ≥ 0`
on the closed ball, `‖b‖ ≤ R` on its boundary and `div b ≤ K` on it, then the derivative at `t`
of `s ↦ ∫_{B(c, R (T - s))} w s` is at most `K ∫_B w t + ∫_B |∂ₜw + Dw (b)|`. -/
theorem _root_.ContDiff.deriv_setIntegral_ball_shrinking_le {w : ℝ → E → ℝ}
    (hw : ContDiff ℝ 1 (uncurry w)) {b : E → E} (hb : ContDiff ℝ 1 b) (c : E) {R T t K : ℝ}
    (hr : 0 < R * (T - t)) (hw0 : ∀ x ∈ closedBall c (R * (T - t)), 0 ≤ w t x)
    (hbR : ∀ x ∈ sphere c (R * (T - t)), ‖b x‖ ≤ R)
    (hbK : ∀ x ∈ ball c (R * (T - t)), LinearMap.trace ℝ E (fderiv ℝ b x : E →ₗ[ℝ] E) ≤ K) :
    deriv (fun s ↦ ∫ x in ball c (R * (T - s)), w s x ∂μ) t ≤
      K * ∫ x in ball c (R * (T - t)), w t x ∂μ +
        ∫ x in ball c (R * (T - t)), |deriv (fun s ↦ w s x) t + fderiv ℝ (w t) x (b x)| ∂μ := by
  set r := R * (T - t)
  have hwt : ContDiff ℝ 1 (w t) := hw.comp (contDiff_const.prodMk contDiff_id)
  have hρ : HasDerivAt (fun s ↦ R * (T - s)) (-R) t := by
    simpa using ((hasDerivAt_id t).const_sub T).const_mul R
  rw [(hw.hasDerivAt_setIntegral_ball_comp c hρ hr).deriv]
  simp only [smul_eq_mul]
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
  have hflux := hwt.continuous.neg_mul_le_mul_integral_toSphere_inner (μ := μ) hb.continuous c
    hr (fun x hx ↦ hw0 x (sphere_subset_closedBall hx)) hbR
  linarith

/-- **Grönwall's inequality on a shrinking ball.** Let `w : ℝ → E → ℝ` be `C¹` jointly in `(s, x)`,
and let `b : ℝ → E → E` be jointly continuous and `C¹` in space at each `s ∈ [a, d]`. For
`s ∈ [a, d]` let the ball `B(c, R (T - s))` have positive radius at most `L`, with `w s ≥ 0` on
its closure, `‖b s‖ ≤ R` on its boundary and `div (b s) ≤ K` on it, `K ≥ 0`. Then for `t ∈ [a, d]`,
`∫_{B(c, R (T - t))} w t` is at most
`(∫_{B(c, R (T - a))} w a + ∫_a^d ∫_{closedBall c L} |∂ₜw + Dw (b)|) e ^ (K (t - a))`. -/
theorem _root_.ContDiff.setIntegral_ball_shrinking_le_mul_exp {w : ℝ → E → ℝ}
    (hw : ContDiff ℝ 1 (uncurry w)) {b : ℝ → E → E} (hb : Continuous (uncurry b))
    (c : E) {R T a d L K : ℝ} (hK : 0 ≤ K)
    (hb₁ : ∀ s ∈ Icc a d, ContDiff ℝ 1 (b s))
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
      (continuous_const.prodMk hb)).abs
  have hg : Continuous g :=
    continuous_parametric_integral_of_continuous (f := fun s x ↦
      |deriv (fun σ ↦ w σ x) s + fderiv ℝ (w s) x (b s x)|) hgc (isCompact_closedBall c L)
  have hρ (s : ℝ) : HasDerivAt (fun s ↦ R * (T - s)) (-R) s := by
    simpa using ((hasDerivAt_id s).const_sub T).const_mul R
  have hdiff (s : ℝ) (hs : s ∈ Icc a d) : DifferentiableAt ℝ e s :=
    (hw.hasDerivAt_setIntegral_ball_comp c (hρ s) (hr s hs)).differentiableAt
  have he : ContinuousOn e (Icc a d) := fun s hs ↦ (hdiff s hs).continuousAt.continuousWithinAt
  have hderiv (s : ℝ) (hs : s ∈ Icc a d) : deriv e s ≤ K * e s + g s := by
    refine (hw.deriv_setIntegral_ball_shrinking_le (hb₁ s hs)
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
