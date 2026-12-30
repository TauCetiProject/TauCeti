/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Resurgence.Continuable
public import TauCeti.Analysis.Complex.Summability.Convolution
import Mathlib.Analysis.Complex.HasPrimitives
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Convolution of a continuable germ with an entire function

The convolution `(ϕ ∗ ψ)(ξ) = ∫₀^ξ ϕ(η) ψ(ξ - η) dη` (`TauCeti.borelConv`) of an entire function `ϕ`
with a function `ψ` holomorphic on a disc about `0` continues analytically along every path that
starts in the disc and along which `ψ` continues. Hence the convolution of an entire function with
an `Ω`-continuable germ (`TauCeti.IsOmegaContinuable`) is again `Ω`-continuable, for every set `Ω`:
an entire factor creates no new singular points. For two germs with singular points this fails,
since sums of singular points can become singular.

If `ψ_t` is the continuation of `ψ` along the path `c`, then the continuation of the convolution at
`c t` is, near `c t`, the sum of an entire function and of the integral of `ψ_t(η) ϕ(ξ - η)` over
the segment from `c t` to `ξ`.

## Main results

* `TauCeti.ContinuesAlong.borelConv_of_differentiable`: for `ϕ` entire and `ψ` holomorphic on a
  disc about `0`, if `ψ` continues along a path that starts in the disc, then so does the
  convolution of `ϕ` and `ψ`.
* `TauCeti.isOmegaContinuable_borelConv_of_differentiable`: the convolution of an entire function
  with an `Ω`-continuable germ is `Ω`-continuable.

## References

* E. Delabaere, *Divergent Series, Summability and Resurgence III: Resurgent Methods and the First
  Painlevé Equation*, Lecture Notes in Mathematics 2155, Springer, 2016, Definition 3.7 and
  Theorem 3.2, p. 39 (the general convolution theorem, of which this is the case where one factor
  has no singular points).
-/

public section

open Complex Filter MeasureTheory Metric Set unitInterval
open scoped Topology

namespace TauCeti

variable {ϕ p q : ℂ → ℂ} {a b d ξ x : ℂ} {r : ℝ}

/-- The integral of `p(η) ϕ(ξ - η)` over the segment from `a` to `b`. -/
private noncomputable def segmentConv (ϕ p : ℂ → ℂ) (a b ξ : ℂ) : ℂ :=
  (b - a) * ∫ t in (0 : ℝ)..1, p (a + t * (b - a)) * ϕ (ξ - (a + t * (b - a)))

/-- The convolution is the integral over the segment from `0` to `ξ`. -/
private theorem borelConv_eq_segmentConv (ϕ ψ : ℂ → ℂ) (ξ : ℂ) :
    borelConv ϕ ψ ξ = segmentConv ϕ ψ 0 ξ ξ := by
  rw [borelConv_comm, borelConv_def, segmentConv, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [sub_zero, zero_add, sub_mul, one_mul]

/-- For a point `a` of a disc and `0 ≤ t ≤ 1`, the segment from `a` to a point of the disc stays in
the disc. -/
private theorem add_ofReal_mul_sub_mem_ball (ha : a ∈ ball x r) (hb : b ∈ ball x r) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : a + t * (b - a) ∈ ball x r := by
  simpa using (convex_ball x r).add_smul_sub_mem ha hb ht

/-- **Change of base point.** By Cauchy's theorem in a disc on which `p` is holomorphic, the
integral from `a` to `d` is the sum of those from `a` to `b` and from `b` to `d`. -/
private theorem segmentConv_add_segmentConv (hϕ : Differentiable ℂ ϕ)
    (hp : DifferentiableOn ℂ p (ball x r)) (ha : a ∈ ball x r) (hb : b ∈ ball x r)
    (hd : d ∈ ball x r) (ξ : ℂ) :
    segmentConv ϕ p a b ξ + segmentConv ϕ p b d ξ = segmentConv ϕ p a d ξ := by
  have hk : DifferentiableOn ℂ (fun η ↦ p η * ϕ (ξ - η)) (ball x r) :=
    hp.mul (hϕ.comp (by fun_prop)).differentiableOn
  obtain ⟨K, hK⟩ := hk.isExactOn_ball
  -- The integral over a segment in the disc is a difference of values of a primitive `K`.
  have key {u v : ℂ} (hu : u ∈ ball x r) (hv : v ∈ ball x r) :
      segmentConv ϕ p u v ξ = K v - K u := by
    have h := intervalIntegral.integral_unitInterval_deriv_eq_sub (z₀ := u) (z₁ := v - u)
      (f := K) (f' := fun η ↦ p η * ϕ (ξ - η))
      (hk.continuousOn.comp (by fun_prop) fun t ht ↦ by
        simpa using add_ofReal_mul_sub_mem_ball hu hv ht)
      (fun t ht ↦ hK _ (by simpa using add_ofReal_mul_sub_mem_ball hu hv ht))
    simpa only [segmentConv, real_smul, smul_eq_mul, add_sub_cancel] using h
  rw [key ha hb, key hb hd, key ha hd]
  ring

/-- The integral of `p(η) ϕ(ξ - η)` over the segment from `a` to `e ξ` is differentiable in `ξ`, for
an analytic endpoint `e ξ` in a disc about `a` on which `p` is holomorphic. -/
private theorem differentiableAt_segmentConv (hϕ : Differentiable ℂ ϕ)
    (hp : DifferentiableOn ℂ p (ball x r)) (ha : a ∈ ball x r) {e : ℂ → ℂ}
    (he : AnalyticAt ℂ e ξ) (heξ : e ξ ∈ ball x r) :
    DifferentiableAt ℂ (fun ζ ↦ segmentConv ϕ p a (e ζ) ζ) ξ := by
  -- The integrand is jointly analytic in the parameter and the integration variable.
  have hker : ∀ t ∈ uIcc (0 : ℝ) 1, AnalyticAt ℂ (fun w : ℂ × ℂ ↦
      p (a + w.2 * (e w.1 - a)) * ϕ (w.1 - (a + w.2 * (e w.1 - a)))) (ξ, (t : ℂ)) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hγ : AnalyticAt ℂ (fun w : ℂ × ℂ ↦ a + w.2 * (e w.1 - a)) (ξ, (t : ℂ)) :=
      analyticAt_const.add (analyticAt_snd.mul
        ((he.comp_of_eq analyticAt_fst rfl).sub analyticAt_const))
    exact ((hp.analyticAt (isOpen_ball.mem_nhds
      (add_ofReal_mul_sub_mem_ball ha heξ ht))).comp_of_eq hγ rfl).mul
        ((hϕ.analyticAt _).comp_of_eq (analyticAt_fst.sub hγ) rfl)
  have h := (hasDerivAt_intervalIntegral_smul_of_analyticAt (g := fun _ ↦ 1) hker
    intervalIntegrable_const).differentiableAt
  simp only [one_smul] at h
  exact (he.differentiableAt.sub_const a).mul h

/-- Near `a`, the integral over the segment from `a` to `ξ` depends only on the germ of `p`
at `a`. -/
private theorem segmentConv_eventuallyEq (ϕ : ℂ → ℂ) (h : p =ᶠ[𝓝 a] q) :
    (fun ξ ↦ segmentConv ϕ p a ξ ξ) =ᶠ[𝓝 a] fun ξ ↦ segmentConv ϕ q a ξ ξ := by
  obtain ⟨ε, hε, hball⟩ := eventually_nhds_iff_ball.1 h
  filter_upwards [ball_mem_nhds a hε] with ξ hξ
  rw [segmentConv, segmentConv]
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp only [hball _ (add_ofReal_mul_sub_mem_ball (mem_ball_self hε) hξ ht)]

/-- The germs that continue the convolution: `F` is a germ at `a` of a sum of an entire function and
of the integral of `p(η) ϕ(ξ - η)` over the segment from `a` to `ξ`. -/
private def IsConvGerm (ϕ p : ℂ → ℂ) (a : ℂ) (F : ℂ → ℂ) : Prop :=
  ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ F =ᶠ[𝓝 a] fun ξ ↦ H ξ + segmentConv ϕ p a ξ ξ

private theorem IsConvGerm.analyticAt {F : ℂ → ℂ} (hF : IsConvGerm ϕ p a F)
    (hϕ : Differentiable ℂ ϕ) (hp : AnalyticAt ℂ p a) : AnalyticAt ℂ F a := by
  obtain ⟨H, hH, hFH⟩ := hF
  obtain ⟨r, hr, hpr⟩ := hp.exists_ball_analyticOnNhd
  refine AnalyticAt.congr ((hH.analyticAt a).add ?_) hFH.symm
  have hd : DifferentiableOn ℂ (fun ξ ↦ segmentConv ϕ p a ξ ξ) (ball a r) := fun ξ hξ ↦
    (differentiableAt_segmentConv hϕ hpr.differentiableOn (mem_ball_self hr) analyticAt_id
      hξ).differentiableWithinAt
  exact hd.analyticAt (ball_mem_nhds a hr)

private theorem IsConvGerm.congr {F : ℂ → ℂ} (hF : IsConvGerm ϕ p a F) (h : p =ᶠ[𝓝 a] q) :
    IsConvGerm ϕ q a F := by
  obtain ⟨H, hH, hFH⟩ := hF
  refine ⟨H, hH, hFH.trans ?_⟩
  filter_upwards [segmentConv_eventuallyEq ϕ h] with ξ hξ
  rw [hξ]

/-- If `p` is holomorphic on a disc and `a`, `b` lie in it, then an entire function plus the
integral from `a` to `ξ` is also a germ of the required form at `b`. -/
private theorem isConvGerm_add_segmentConv (hϕ : Differentiable ℂ ϕ)
    (hp : DifferentiableOn ℂ p (ball x r)) (ha : a ∈ ball x r) (hb : b ∈ ball x r) {H : ℂ → ℂ}
    (hH : Differentiable ℂ H) : IsConvGerm ϕ p b fun ξ ↦ H ξ + segmentConv ϕ p a ξ ξ := by
  refine ⟨fun ξ ↦ H ξ + segmentConv ϕ p a b ξ,
    hH.add fun ξ ↦ differentiableAt_segmentConv hϕ hp ha analyticAt_const hb, ?_⟩
  filter_upwards [isOpen_ball.mem_nhds hb] with ξ hξ
  rw [add_assoc, segmentConv_add_segmentConv hϕ hp ha hb hξ]

/-- **Convolution with an entire function along a path.** Let `ϕ` be entire and `ψ` holomorphic on
the disc `|ξ| < r`. If `ψ` continues analytically along a path that starts in this disc, then so
does the convolution of `ϕ` and `ψ`. -/
theorem ContinuesAlong.borelConv_of_differentiable {ψ : ℂ → ℂ} {c : I → ℂ}
    (hψc : ContinuesAlong ψ c) (hϕ : Differentiable ℂ ϕ) (hψ : DifferentiableOn ℂ ψ (ball 0 r))
    (hc0 : c 0 ∈ ball (0 : ℂ) r) : ContinuesAlong (borelConv ϕ ψ) c := by
  obtain ⟨f, hf, hf0⟩ := continuesAlong_iff_exists.1 hψc
  have hc : Continuous c := continuousOn_univ.1 hf.continuousOn
  have hr : 0 < r := pos_of_mem_ball hc0
  have h0 : IsConvGerm ϕ (f 0) (c 0) (borelConv ϕ ψ) := by
    have h := isConvGerm_add_segmentConv hϕ hψ (mem_ball_self hr) hc0 (differentiable_const 0)
    simp only [zero_add, ← borelConv_eq_segmentConv] at h
    exact h.congr hf0.symm
  have hext (t : I) : ∃ V ∈ 𝓝 t, ∀ u ∈ V, ∀ G, IsConvGerm ϕ (f u) (c u) G →
      ∃ G', G' =ᶠ[𝓝 (c u)] G ∧ ∀ u' ∈ V, IsConvGerm ϕ (f u') (c u') G' := by
    -- For `u` near `t` the element `f u` is the germ at `c u` of `f t`, which is holomorphic on a
    -- disc about `c t`; so the integral of `f t` from `c u` works at all these points.
    obtain ⟨ρ, hρ, hfρ⟩ := (hf.analyticAt t (mem_univ t)).exists_ball_analyticOnNhd
    have hloc := hf.locallyEq t (mem_univ t)
    rw [nhdsWithin_univ] at hloc
    refine ⟨{u | c u ∈ ball (c t) ρ ∧ f u =ᶠ[𝓝 (c u)] f t},
      inter_mem (hc.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hρ)) hloc,
      fun u ⟨hu, hfu⟩ G hG ↦ ?_⟩
    obtain ⟨H, hH, hGH⟩ := hG.congr hfu
    exact ⟨_, hGH.symm, fun u' ⟨hu', hfu'⟩ ↦
      (isConvGerm_add_segmentConv hϕ hfρ.differentiableOn hu hu' hH).congr hfu'.symm⟩
  obtain ⟨F, hF, hF0, -⟩ := exists_isAnalyticContinuationAlong_of_forall_exists_nhds_parameter
    (P := fun t ↦ IsConvGerm ϕ (f t) (c t))
    (fun t _ hG ↦ hG.analyticAt hϕ (hf.analyticAt t (mem_univ t))) hext hc h0
  exact continuesAlong_iff_exists.2 ⟨F, hF, hF0⟩

/-- **Entire germs act on continuable germs.** The convolution of an entire function `ϕ` with an
`Ω`-continuable germ `ψ` is `Ω`-continuable, for every set `Ω`. -/
theorem isOmegaContinuable_borelConv_of_differentiable {Ω : Set ℂ} {ϕ ψ : ℂ → ℂ}
    (hϕ : Differentiable ℂ ϕ) (hψ : IsOmegaContinuable Ω ψ) :
    IsOmegaContinuable Ω (borelConv ϕ ψ) := by
  obtain ⟨r, hr, hdisj, hd, hcont⟩ := isOmegaContinuable_iff.1 hψ
  refine isOmegaContinuable_iff.2 ⟨r, hr, hdisj, fun ξ hξ ↦ ?_, fun c hc hc0 hcΩ ↦
    (hcont c hc hc0 hcΩ).borelConv_of_differentiable hϕ hd hc0⟩
  rw [funext (borelConv_eq_segmentConv ϕ ψ)]
  exact (differentiableAt_segmentConv hϕ hd (mem_ball_self hr) analyticAt_id
    hξ).differentiableWithinAt

end TauCeti
