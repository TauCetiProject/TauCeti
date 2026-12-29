/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# Landau's theorem for integrals of real powers

Let `w ≥ 0` and `g > 0` on a measure space, and suppose that `F s = ∫ w * g ^ s` converges for `s`
in a nonempty open interval. Landau's theorem says that the integral converges as far as `F`
continues analytically along the real axis, and that it equals the continuation there. In
particular the end points of the interval of convergence are singularities of `F`.

With `X = log g`, the function `F` is the moment-generating function of `X` for the measure of
density `w`. The theorem is therefore first proved for moment-generating functions: an analytic
continuation of `mgf X μ` along a real interval forces `exp (t * X)` to be integrable for all `t`
in that interval.

## Main results

* `TauCeti.subset_interior_integrableExpSet_of_analyticOnNhd` and
  `TauCeti.eqOn_mgf_of_analyticOnNhd`: **Landau's theorem** for moment-generating functions.
* `TauCeti.integrable_mul_rpow_and_integral_eq_of_analyticOnNhd`: Landau's theorem for
  `∫ w * g ^ s` and a real-analytic continuation.
* `TauCeti.integrable_mul_rpow_and_integral_eq_of_analyticAt`: Landau's theorem for `∫ w * g ^ s`
  and a holomorphic continuation to a neighbourhood of a real interval.

## Proof

Let `t` be an interior point of the integrability domain of `X`, and let `|h|` be less than the
radius of convergence of the Taylor series of `F` at `t`. The terms of even degree of that series
at `h` are the integrals of the nonnegative functions `(h X) ^ (2 n) / (2 n)! * exp (t X)`, whose
sum is `cosh (h X) exp (t X)`. Since the series converges this sum is integrable, and it dominates
`exp ((t + h) X) / 2`. No information on the terms of odd degree is needed, so `X` may be unbounded
on both sides.

`TauCeti.Analysis.LaplaceTransform.Landau` treats the transform `∫ exp (-s u) f u` over the half
line for `f` that is only eventually nonnegative. There the variable is bounded below, and the
Taylor series is evaluated on one side only.

## References

* E. Landau, *Über einen Satz von Tschebyschef*, Math. Ann. 61 (1905), 527–550.
* D. V. Widder, *The Laplace Transform*, Chapter II, Theorem 5b, for Laplace transforms of
  nonnegative functions.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Topology ENNReal Nat

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {F : ℝ → ℝ} {I : Set ℝ}

/-! ### Moment-generating functions -/

/-- If the Taylor series of `mgf X μ` at an interior point `t` of the integrability domain
represents some function on a ball around `t`, then that ball is contained in the domain. -/
private theorem eball_subset_integrableExpSet {t : ℝ} {r : ℝ≥0∞}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} (ht : t ∈ interior (integrableExpSet X μ))
    (hF : HasFPowerSeriesOnBall F p t r) (hFX : mgf X μ =ᶠ[𝓝 t] F) :
    eball t r ⊆ integrableExpSet X μ := by
  intro s hs
  obtain ⟨h, rfl⟩ : ∃ h, s = t + h := ⟨s - t, by ring⟩
  have hint (n : ℕ) : Integrable (fun ω ↦ X ω ^ n * Real.exp (t * X ω)) μ :=
    integrable_pow_mul_exp_of_mem_interior_integrableExpSet ht n
  -- The Taylor coefficients of `F` at `t` are `∫ X ^ n exp (t X) / n!`.
  obtain rfl := hF.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
    (hasFPowerSeriesAt_mgf ht) hFX.symm
  have hsum := (hF.hasSum (y := h) (by simpa [eDist_eq_eNorm_sub] using hs)).summable
  have heven := hsum.comp_injective (mul_right_injective₀ (two_ne_zero (α := ℕ)))
  -- Sum the terms of even degree under the integral.
  have hcosh : Integrable (fun ω ↦ Real.cosh (h * X ω) * Real.exp (t * X ω)) μ := by
    refine integrable_of_hasSum_of_summable_integral_norm
      (G := fun n ω ↦ h ^ (2 * n) / (2 * n)! * (X ω ^ (2 * n) * Real.exp (t * X ω)))
      (fun n ↦ (hint _).const_mul _) (heven.congr fun n ↦ ?_) (.of_forall fun ω ↦ ?_)
    · have hnn (ω : Ω) :
          0 ≤ h ^ (2 * n) / (2 * n)! * (X ω ^ (2 * n) * Real.exp (t * X ω)) := by
        have := (even_two_mul n).pow_nonneg h
        have := (even_two_mul n).pow_nonneg (X ω)
        positivity
      simp only [Real.norm_of_nonneg (hnn _), integral_const_mul, Function.comp_apply,
        FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
      ring
    · convert (Real.hasSum_cosh (h * X ω)).mul_right (Real.exp (t * X ω)) using 2 with n
      rw [mul_pow]
      ring
  refine (hcosh.const_mul 2).mono'
    ((aemeasurable_of_mem_interior_integrableExpSet ht).const_mul _).exp.aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)
  calc ‖Real.exp ((t + h) * X ω)‖ = Real.exp (h * X ω) * Real.exp (t * X ω) := by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
        ring_nf
    _ ≤ 2 * Real.cosh (h * X ω) * Real.exp (t * X ω) := by
        gcongr
        exact Real.exp_le_two_mul_cosh _
    _ = 2 * (Real.cosh (h * X ω) * Real.exp (t * X ω)) := by ring

/-- The points at which `F` continues `mgf X μ` are relatively closed in every set on which `F` is
analytic. -/
private theorem mem_interior_inter_setOf_eventuallyEq_of_mem_closure {t : ℝ} (hF : AnalyticAt ℝ F t)
    (ht : t ∈ closure (interior (integrableExpSet X μ) ∩ {s | mgf X μ =ᶠ[𝓝 s] F})) :
    t ∈ interior (integrableExpSet X μ) ∩ {s | mgf X μ =ᶠ[𝓝 s] F} := by
  obtain ⟨p, r, hp⟩ := hF
  -- Expand `F` at a point `s` closer to `t` than half the radius of convergence at `t`.
  obtain ⟨s, ⟨hs, hsF⟩, hst⟩ := EMetric.mem_closure_iff.1 ht (r / 2) (ENNReal.half_pos hp.r_pos.ne')
  have hst' : (‖s - t‖₊ : ℝ≥0∞) < r / 2 := by
    rwa [edist_comm, eDist_eq_eNorm_sub, eNorm_eq_nnNorm] at hst
  have hq := hp.changeOrigin (y := s - t) (hst'.trans_le ENNReal.half_le_self)
  rw [add_sub_cancel] at hq
  have hts : t ∈ eball s (r - ‖s - t‖₊) := by
    rw [mem_eball', eDist_eq_eNorm_sub, eNorm_eq_nnNorm]
    refine lt_tsub_iff_right.2 ?_
    calc _ < r / 2 + r / 2 := ENNReal.add_lt_add hst' hst'
      _ = r := ENNReal.add_halves r
  have hsub : eball s (r - ‖s - t‖₊) ⊆ interior (integrableExpSet X μ) :=
    interior_maximal (eball_subset_integrableExpSet hs hq hsF) isOpen_eball
  refine ⟨hsub hts, ?_⟩
  exact ((analyticOnNhd_mgf.mono hsub).eqOn_of_preconnected_of_eventuallyEq hq.analyticOnNhd
    (convex_eball s _).isPreconnected (mem_eball_self hq.r_pos) hsF).eventuallyEq_of_mem
      (isOpen_eball.mem_nhds hts)

private theorem subset_interior_inter_setOf_eventuallyEq (hI : IsPreconnected I)
    (hF : AnalyticOnNhd ℝ F I) {t₀ : ℝ} (ht₀I : t₀ ∈ I)
    (ht₀ : t₀ ∈ interior (integrableExpSet X μ)) (h : mgf X μ =ᶠ[𝓝 t₀] F) :
    I ⊆ interior (integrableExpSet X μ) ∩ {s | mgf X μ =ᶠ[𝓝 s] F} :=
  hI.subset_of_closure_inter_subset (isOpen_interior.inter isOpen_setOfPred_eventually_nhds)
    ⟨t₀, ht₀I, ht₀, h⟩ fun _ ht ↦
      mem_interior_inter_setOf_eventuallyEq_of_mem_closure (hF _ ht.2) ht.1

/-- **Landau's theorem for moment-generating functions**, convergence. If a real-analytic function
`F` on an interval `I` agrees with `mgf X μ` near a point of `I` interior to the integrability
domain, then `exp (t * X)` is integrable for every `t ∈ I`, and `I` lies in the interior of the
integrability domain. -/
theorem subset_interior_integrableExpSet_of_analyticOnNhd (hI : IsPreconnected I)
    (hF : AnalyticOnNhd ℝ F I) {t₀ : ℝ} (ht₀I : t₀ ∈ I)
    (ht₀ : t₀ ∈ interior (integrableExpSet X μ)) (h : mgf X μ =ᶠ[𝓝 t₀] F) :
    I ⊆ interior (integrableExpSet X μ) := fun _ ht ↦
  (subset_interior_inter_setOf_eventuallyEq hI hF ht₀I ht₀ h ht).1

/-- **Landau's theorem for moment-generating functions**, the value. If a real-analytic function
`F` on an interval `I` agrees with `mgf X μ` near a point of `I` interior to the integrability
domain, then `F = mgf X μ` on `I`. -/
theorem eqOn_mgf_of_analyticOnNhd (hI : IsPreconnected I) (hF : AnalyticOnNhd ℝ F I) {t₀ : ℝ}
    (ht₀I : t₀ ∈ I) (ht₀ : t₀ ∈ interior (integrableExpSet X μ)) (h : mgf X μ =ᶠ[𝓝 t₀] F) :
    EqOn (mgf X μ) F I := fun _ ht ↦
  (subset_interior_inter_setOf_eventuallyEq hI hF ht₀I ht₀ h ht).2.eq_of_nhds

/-! ### Integrals of real powers -/

variable {w g : Ω → ℝ} {a b s : ℝ}

private theorem ae_smul_exp_mul_log_eq (hg : ∀ᵐ x ∂μ, 0 < g x) (w : Ω → ℝ) (s : ℝ) :
    (fun x ↦ w x • Real.exp (s * Real.log (g x))) =ᵐ[μ] fun x ↦ w x * g x ^ s := by
  filter_upwards [hg] with x hx
  rw [smul_eq_mul, Real.rpow_def_of_pos hx, mul_comm s]

/-- Two of the functions `w * g ^ s` determine `w`, so `w` is almost everywhere
measurable if they are. -/
private theorem aemeasurable_of_integrable_mul_rpow (hg : ∀ᵐ x ∂μ, 0 < g x) (hab : a < b)
    (hint : ∀ s ∈ Ioo a b, Integrable (fun x ↦ w x * g x ^ s) μ) : AEMeasurable w μ := by
  obtain ⟨s, has, hsb⟩ := exists_between hab
  obtain ⟨t, hst, htb⟩ := exists_between hsb
  have hs := (hint s ⟨has, hsb⟩).aemeasurable
  have ht := (hint t ⟨has.trans hst, htb⟩).aemeasurable
  refine (hs.mul ((ht.div hs).pow_const (-s / (t - s)))).congr ?_
  filter_upwards [hg] with x hx
  rcases eq_or_ne (w x) 0 with hwx | hwx
  · simp [hwx]
  have hquot : w x * g x ^ t / (w x * g x ^ s) = g x ^ (t - s) := by
    rw [mul_div_mul_left _ _ hwx, Real.rpow_sub hx]
  have hpow : (g x ^ (t - s)) ^ (-s / (t - s)) = (g x ^ s)⁻¹ := by
    rw [← Real.rpow_mul hx.le, mul_div_cancel₀ _ (sub_pos.2 hst).ne', Real.rpow_neg hx.le]
  simp only [Pi.mul_apply, Pi.div_apply, hquot, hpow]
  exact mul_inv_cancel_right₀ (Real.rpow_pos_of_pos hx s).ne' (w x)

/-- **Landau's theorem** for a real-analytic continuation. Let `w ≥ 0` and `g > 0` almost
everywhere, and suppose that `∫ w * g ^ s` converges to `F s` for `s` in a nonempty open interval
`(a, b)`. If `F` is real-analytic on an interval `I` that contains `(a, b)`, then the integral
converges to `F s` for every `s ∈ I`. -/
theorem integrable_mul_rpow_and_integral_eq_of_analyticOnNhd (hw0 : 0 ≤ᵐ[μ] w)
    (hg : ∀ᵐ x ∂μ, 0 < g x) (hab : a < b) (hI : IsPreconnected I) (habI : Ioo a b ⊆ I)
    (hF : AnalyticOnNhd ℝ F I)
    (hint : ∀ s ∈ Ioo a b, Integrable (fun x ↦ w x * g x ^ s) μ)
    (hFs : ∀ s ∈ Ioo a b, ∫ x, w x * g x ^ s ∂μ = F s) (hs : s ∈ I) :
    Integrable (fun x ↦ w x * g x ^ s) μ ∧ ∫ x, w x * g x ^ s ∂μ = F s := by
  have hw : AEMeasurable w μ := aemeasurable_of_integrable_mul_rpow hg hab hint
  -- The integral is the moment-generating function of `log g` for the measure of density `w`.
  set ν := μ.withDensity fun x ↦ ENNReal.ofReal (w x)
  have hν (s : ℝ) : s ∈ integrableExpSet (fun x ↦ Real.log (g x)) ν ↔
      Integrable (fun x ↦ w x * g x ^ s) μ :=
    (TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hw hw0).trans
      (integrable_congr (ae_smul_exp_mul_log_eq hg w s))
  have hmgf (s : ℝ) : mgf (fun x ↦ Real.log (g x)) ν s = ∫ x, w x * g x ^ s ∂μ :=
    (TauCeti.MeasureTheory.integral_withDensity_ofReal hw hw0 _).trans
      (integral_congr_ae (ae_smul_exp_mul_log_eq hg w s))
  obtain ⟨t₀, ht₀⟩ := nonempty_Ioo.2 hab
  have hint₀ : t₀ ∈ interior (integrableExpSet (fun x ↦ Real.log (g x)) ν) :=
    interior_maximal (fun s hs ↦ (hν s).2 (hint s hs)) isOpen_Ioo ht₀
  have heq : mgf (fun x ↦ Real.log (g x)) ν =ᶠ[𝓝 t₀] F := by
    filter_upwards [isOpen_Ioo.mem_nhds ht₀] with s hs
    rw [hmgf, hFs s hs]
  refine ⟨(hν s).1 (interior_subset ?_), ?_⟩
  · exact subset_interior_integrableExpSet_of_analyticOnNhd hI hF (habI ht₀) hint₀ heq hs
  · rw [← hmgf]
    exact eqOn_mgf_of_analyticOnNhd hI hF (habI ht₀) hint₀ heq hs

/-- **Landau's theorem** for a holomorphic continuation. Let `w ≥ 0` and `g > 0` almost everywhere,
and suppose that `∫ w * g ^ s` converges to `F s` for real `s` in a nonempty open interval
`(a, b)`. If `F : ℂ → ℂ` is holomorphic near every point of a real interval `I` that contains
`(a, b)`, for instance `I = [a', b)` with `a' < a`, then the integral converges to `F s` for every
`s ∈ I`. -/
theorem integrable_mul_rpow_and_integral_eq_of_analyticAt {F : ℂ → ℂ} (hw0 : 0 ≤ᵐ[μ] w)
    (hg : ∀ᵐ x ∂μ, 0 < g x) (hab : a < b) (hI : IsPreconnected I)
    (habI : Ioo a b ⊆ I) (hF : ∀ s ∈ I, AnalyticAt ℂ F s)
    (hint : ∀ s ∈ Ioo a b, Integrable (fun x ↦ w x * g x ^ s) μ)
    (hFs : ∀ s ∈ Ioo a b, ((∫ x, w x * g x ^ s ∂μ : ℝ) : ℂ) = F s) (hs : s ∈ I) :
    Integrable (fun x ↦ w x * g x ^ s) μ ∧ ((∫ x, w x * g x ^ s ∂μ : ℝ) : ℂ) = F s := by
  -- Apply the real-analytic form to `Re F`; the function `Im F` vanishes on `I`.
  have h := integrable_mul_rpow_and_integral_eq_of_analyticOnNhd (F := fun s ↦ (F s).re) hw0 hg
    hab hI habI (fun s hs ↦ (hF s hs).re_ofReal) hint
    (fun s hs ↦ by rw [← hFs s hs, Complex.ofReal_re]) hs
  obtain ⟨t₀, ht₀⟩ := nonempty_Ioo.2 hab
  have him : EqOn (fun s : ℝ ↦ (F s).im) 0 I :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun s hs ↦ (hF s hs).im_ofReal)
      analyticOnNhd_const hI (habI ht₀) <| by
        filter_upwards [isOpen_Ioo.mem_nhds ht₀] with s hs
        rw [← hFs s hs, Complex.ofReal_im, Pi.zero_apply]
  exact ⟨h.1, Complex.ext (by rw [Complex.ofReal_re, h.2])
    (by simpa using (him hs).symm)⟩

end TauCeti
