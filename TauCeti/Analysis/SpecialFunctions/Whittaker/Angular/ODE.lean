/-
Copyright (c) 2027 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Whittaker.Angular.Endpoint
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Integrability.Rpow

/-!
# The angular Whittaker integral and its time equation

Compact domination permits two time derivatives under the integral. The interior
total derivative has zero boundary contribution, giving the equation for both signs.
See Duke, Imamoglu, and Toth, *Geometric invariants for real quadratic fields*,
Annals of Mathematics 184 (2016), Appendix A, p. 984.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace Complex

/-- The interval integral of the angular Whittaker kernel from zero to π. -/
noncomputable def whittakerAngularIntegral (ε μ s : ℂ) (t : ℝ) : ℂ :=
  ∫ θ in 0..Real.pi, whittakerAngularKernel ε μ s t θ

/-- The angular integral is the interval integral of the angular Whittaker kernel. -/
theorem whittakerAngularIntegral_def (ε μ s : ℂ) (t : ℝ) :
    whittakerAngularIntegral ε μ s t =
      ∫ θ in 0..Real.pi, whittakerAngularKernel ε μ s t θ := (rfl)

end Complex

namespace Complex

open TauCeti

/-- The angular Whittaker kernel and its first two time derivatives are integrable
on the full angular interval for positive time and positive real part of s. -/
theorem intervalIntegrable_iteratedDeriv_whittakerAngularKernel {ε μ s : ℂ} {t : ℝ}
    (hs : 0 < s.re) (ht : 0 < t) {n : ℕ} (hn : n ≤ 2) :
    IntervalIntegrable (fun θ ↦ iteratedDeriv n (fun v ↦ whittakerAngularKernel ε μ s v θ) t)
      volume 0 Real.pi := by
  obtain ⟨C, _, hB⟩ := exists_norm_iteratedDeriv_whittakerAngularKernel_le_on_Icc
    (ε := ε) (μ := μ) (s := s) (b := t) ht
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_nonneg]
  have hdom := (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_nonneg).mp
    ((intervalIntegrable_abs_sin_rpow (p := s.re - 1)
        (by linarith) 0 Real.pi).const_mul C)
  refine hdom.mono' ?_ ?_
  · exact (continuousOn_iteratedDeriv_whittakerAngularKernel ht hn).aestronglyMeasurable
      measurableSet_Ioo
  · exact (ae_restrict_mem measurableSet_Ioo).mono fun θ hθ ↦
      hB t ⟨le_rfl, le_rfl⟩ θ hθ n hn

private noncomputable def angularIntegralOrder (ε μ s : ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  ∫ θ in Ioo 0 Real.pi, iteratedDeriv n (fun v ↦ whittakerAngularKernel ε μ s v θ) t

private theorem angularIntegralOrder_zero (ε μ s : ℂ) :
    angularIntegralOrder ε μ s 0 = whittakerAngularIntegral ε μ s := by
  funext t
  rw [angularIntegralOrder, whittakerAngularIntegral_def,
    TauCeti.intervalIntegral.integral_eq_integral_Ioo_of_le Real.pi_nonneg]
  simp only [iteratedDeriv_zero]

private theorem hasDerivAt_angularIntegralOrder {ε μ s : ℂ} {t : ℝ}
    (hs : 0 < s.re) (ht : 0 < t) {n : ℕ} (hn : n < 2) :
    HasDerivAt (angularIntegralOrder ε μ s n) (angularIntegralOrder ε μ s (n + 1) t) t := by
  let F (i : ℕ) (v θ : ℝ) := iteratedDeriv i (fun u ↦ whittakerAngularKernel ε μ s u θ) v
  let m := volume.restrict (Ioo 0 Real.pi)
  let J := Ioo (t / 2) (2 * t)
  have hJ : J ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have hJ' : ∀ᶠ v in 𝓝 t, v ∈ J := hJ
  have hJpos {v} (hv : v ∈ J) : 0 < v := lt_trans (by linarith) hv.1
  have hmeas (i : ℕ) (hi : i ≤ 2) {v : ℝ} (hv : 0 < v) : AEStronglyMeasurable (F i v) m :=
    (continuousOn_iteratedDeriv_whittakerAngularKernel hv hi).aestronglyMeasurable
      measurableSet_Ioo
  have hfin : Integrable (F n t) m :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_nonneg).mp
      (intervalIntegrable_iteratedDeriv_whittakerAngularKernel hs ht hn.le)
  obtain ⟨C, _, hB⟩ := exists_norm_iteratedDeriv_whittakerAngularKernel_le_on_Icc
    (ε := ε) (μ := μ) (s := s) (a := t / 2) (b := 2 * t) (by linarith)
  have hint : Integrable (fun θ : ℝ ↦ C * |Real.sin θ| ^ (s.re - 1)) m :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_nonneg).mp
      ((intervalIntegrable_abs_sin_rpow (p := s.re - 1)
        (by linarith) 0 Real.pi).const_mul C)
  have hAE : ∀ᵐ θ ∂m, θ ∈ Ioo 0 Real.pi := ae_restrict_mem measurableSet_Ioo
  -- Express both set integrals over restricted volume for dominated differentiation.
  change HasDerivAt (fun v ↦ ∫ θ, F n v θ ∂m) (∫ θ, F (n + 1) t θ ∂m) t
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F n) (F' := F (n + 1)) hJ
    (hJ'.mono fun _ hv ↦ hmeas n hn.le (hJpos hv)) hfin
    (hmeas (n + 1) (by omega) ht)
    (hAE.mono fun θ hθ v hv ↦ hB v ⟨hv.1.le, hv.2.le⟩ θ hθ (n + 1) (by omega))
    hint (hAE.mono fun _ hθ _ hv ↦
      hasDerivAt_iteratedDeriv_whittakerAngularKernel (hJpos hv) hθ hn)).2

/-- At positive time and for positive real part of s, the angular Whittaker integral
has time derivative given by the interval integral of the kernel's time derivative. -/
theorem hasDerivAt_whittakerAngularIntegral {ε μ s : ℂ} {t : ℝ}
    (hs : 0 < s.re) (ht : 0 < t) :
    HasDerivAt (whittakerAngularIntegral ε μ s)
      (∫ θ in 0..Real.pi, deriv (fun v ↦ whittakerAngularKernel ε μ s v θ) t) t := by
  rw [← angularIntegralOrder_zero ε μ s,
    TauCeti.intervalIntegral.integral_eq_integral_Ioo_of_le Real.pi_nonneg]
  simpa only [angularIntegralOrder, iteratedDeriv_succ, iteratedDeriv_zero] using
    hasDerivAt_angularIntegralOrder (ε := ε) (μ := μ) hs ht (n := 0) (by decide)

/-- At positive time and for positive real part of s, the first time derivative of the angular
Whittaker integral has derivative given by the interval integral of the kernel's second time
derivative. -/
theorem hasDerivAt_deriv_whittakerAngularIntegral {ε μ s : ℂ} {t : ℝ}
    (hs : 0 < s.re) (ht : 0 < t) :
    HasDerivAt (deriv (whittakerAngularIntegral ε μ s))
      (∫ θ in 0..Real.pi, deriv (deriv fun v ↦ whittakerAngularKernel ε μ s v θ) t) t := by
  have hEq : deriv (whittakerAngularIntegral ε μ s) =ᶠ[𝓝 t] angularIntegralOrder ε μ s 1 :=
    (eventually_gt_nhds ht).mono fun _ hv ↦ by
      rw [(hasDerivAt_whittakerAngularIntegral hs hv).deriv,
        TauCeti.intervalIntegral.integral_eq_integral_Ioo_of_le Real.pi_nonneg]
      simp only [angularIntegralOrder, iteratedDeriv_succ, iteratedDeriv_zero]
  rw [TauCeti.intervalIntegral.integral_eq_integral_Ioo_of_le Real.pi_nonneg]
  simpa only [angularIntegralOrder, iteratedDeriv_succ, iteratedDeriv_zero] using
    (hasDerivAt_angularIntegralOrder hs ht (n := 1) (by decide)).congr_of_eventuallyEq hEq

/-- For a sign ε with ε² = 1, positive time t, and positive real part of s, the angular
Whittaker integral satisfies the equation f'' + (1 − s(s − 1)/t²) f = 0. -/
theorem whittakerAngularIntegral_ode {ε μ s : ℂ} {t : ℝ}
    (hε : ε ^ 2 = 1) (hs : 0 < s.re) (ht : 0 < t) :
    deriv (deriv (whittakerAngularIntegral ε μ s)) t +
      (1 - s * (s - 1) / (t : ℂ) ^ 2) * whittakerAngularIntegral ε μ s t = 0 := by
  let c : ℂ := 1 - s * (s - 1) / (t : ℂ) ^ 2
  let a : ℂ := 2 * ε * I / t
  let F (n : ℕ) (θ : ℝ) := iteratedDeriv n (fun v ↦ whittakerAngularKernel ε μ s v θ) t
  have ht₂ : deriv (deriv (whittakerAngularIntegral ε μ s)) t =
      ∫ θ in 0..Real.pi, F 2 θ := by
    simpa only [F, iteratedDeriv_succ, iteratedDeriv_zero] using
      (hasDerivAt_deriv_whittakerAngularIntegral (ε := ε) (μ := μ) hs ht).deriv
  have hd (θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi) :
      HasDerivAt (fun y ↦ a * whittakerAngularNumerator ε μ s t y) (F 2 θ + c * F 0 θ) θ := by
    simpa only [F, iteratedDeriv_succ, iteratedDeriv_zero] using
      hasDerivAt_const_mul_whittakerAngularNumerator hε ht hθ
  have hlim₀ := tendsto_whittakerAngularNumerator_of_sin_eq_zero (ε := ε) (μ := μ) (t := t)
    hs Real.sin_zero (l := 𝓝[>] (0 : ℝ)) nhdsWithin_le_nhds
  have hlimπ := tendsto_whittakerAngularNumerator_of_sin_eq_zero (ε := ε) (μ := μ) (t := t)
    hs Real.sin_pi (l := 𝓝[<] Real.pi) nhdsWithin_le_nhds
  have h₀ : IntervalIntegrable (F 0) volume 0 Real.pi :=
    intervalIntegrable_iteratedDeriv_whittakerAngularKernel hs ht (by decide)
  have h₂ : IntervalIntegrable (F 2) volume 0 Real.pi :=
    intervalIntegrable_iteratedDeriv_whittakerAngularKernel hs ht (by decide)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto Real.pi_pos hd
    (h₂.add (h₀.const_mul c))
    (by simpa only [mul_zero] using tendsto_const_nhds.mul hlim₀)
    (by simpa only [mul_zero] using tendsto_const_nhds.mul hlimπ)
  rw [intervalIntegral.integral_add h₂ (h₀.const_mul c),
    intervalIntegral.integral_const_mul, sub_self] at hFTC
  rw [ht₂, whittakerAngularIntegral_def]
  simpa only [F, c, iteratedDeriv_zero] using hFTC

end Complex
