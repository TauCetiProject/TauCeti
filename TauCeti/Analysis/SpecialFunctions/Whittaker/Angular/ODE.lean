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
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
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

namespace TauCeti

/-- The angular Whittaker integral from zero to π. -/
noncomputable def whittakerAngularIntegral (ε μ s : ℂ) (t : ℝ) : ℂ :=
  ∫ θ in 0..Real.pi, whittakerAngularKernel ε μ s t θ

/-- The angular integral is the interval integral of the angular Whittaker kernel. -/
theorem whittakerAngularIntegral_def (ε μ s : ℂ) (t : ℝ) :
    whittakerAngularIntegral ε μ s t =
      ∫ θ in 0..Real.pi, whittakerAngularKernel ε μ s t θ := (rfl)

/-- The angular Whittaker kernel and its first two time derivatives are integrable
on the full angular interval for positive time and positive real part of s. -/
theorem intervalIntegrable_iteratedDeriv_whittakerAngularKernel {ε μ s : ℂ} {t : ℝ}
    (hs : 0 < s.re) (ht : 0 < t) {n : ℕ} (hn : n ≤ 2) :
    IntervalIntegrable (fun θ ↦ iteratedDeriv n (fun v ↦ whittakerAngularKernel ε μ s v θ) t)
      volume 0 Real.pi := by
  obtain ⟨C, _, hB⟩ := exists_norm_iteratedDeriv_whittakerAngularKernel_le_on_Icc
    (ε := ε) (μ := μ) (b := t) ht hs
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
    (ε := ε) (μ := μ) (a := t / 2) (b := 2 * t) (by linarith) hs
  have hint : Integrable (fun θ : ℝ ↦ C * |Real.sin θ| ^ (s.re - 1)) m :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_nonneg).mp
      ((intervalIntegrable_abs_sin_rpow (p := s.re - 1)
        (by linarith) 0 Real.pi).const_mul C)
  have hAE : ∀ᵐ θ ∂m, θ ∈ Ioo 0 Real.pi := ae_restrict_mem measurableSet_Ioo
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F n) (F' := F (n + 1)) hJ
    (hJ'.mono fun _ hv ↦ hmeas n hn.le (hJpos hv)) hfin
    (hmeas (n + 1) (by omega) ht)
    (hAE.mono fun θ hθ v hv ↦ hB v ⟨hv.1.le, hv.2.le⟩ θ hθ (n + 1) (by omega))
    hint (hAE.mono fun _ hθ _ hv ↦
      hasDerivAt_iteratedDeriv_whittakerAngularKernel (hJpos hv) hθ hn)).2

/-- For positive time and positive real part of s, time derivatives of orders zero
through two of the angular Whittaker integral are computed under the integral. -/
theorem iteratedDeriv_whittakerAngularIntegral {ε μ s : ℂ} {t : ℝ}
    (hs : 0 < s.re) (ht : 0 < t) {n : ℕ} (hn : n ≤ 2) :
    iteratedDeriv n (whittakerAngularIntegral ε μ s) t =
      ∫ θ in 0..Real.pi, iteratedDeriv n (fun v ↦ whittakerAngularKernel ε μ s v θ) t := by
  rw [TauCeti.intervalIntegral.integral_eq_integral_Ioo_of_le Real.pi_nonneg,
    ← angularIntegralOrder_zero ε μ s]
  exact TauCeti.iteratedDeriv_eqOn_of_derivative_tower (F := angularIntegralOrder ε μ s)
    isOpen_Ioi (fun k hk _ hv ↦ hasDerivAt_angularIntegralOrder hs hv (hk.trans_le hn)) ht

/-- For either sign and positive time, the angular Whittaker integral with positive real
part of s satisfies the equation f'' + (1 − s(s − 1)/t²) f = 0. -/
theorem whittaker_integration_by_parts {ε μ s : ℂ} {t : ℝ}
    (hε : ε ^ 2 = 1) (hs : 0 < s.re) (ht : 0 < t) :
    deriv (deriv (whittakerAngularIntegral ε μ s)) t +
      (1 - s * (s - 1) / (t : ℂ) ^ 2) * whittakerAngularIntegral ε μ s t = 0 := by
  let c : ℂ := 1 - s * (s - 1) / (t : ℂ) ^ 2
  let a : ℂ := 2 * ε * I / t
  let F (n : ℕ) (θ : ℝ) := iteratedDeriv n (fun v ↦ whittakerAngularKernel ε μ s v θ) t
  have ht₂ : deriv (deriv (whittakerAngularIntegral ε μ s)) t =
      ∫ θ in 0..Real.pi, F 2 θ := by
    simpa only [F, iteratedDeriv_succ, iteratedDeriv_zero] using
      iteratedDeriv_whittakerAngularIntegral (ε := ε) (μ := μ) hs ht (n := 2) (by decide)
  have hd (θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi) :
      HasDerivAt (fun y ↦ a * whittakerAngularPrimitive ε μ s t y) (F 2 θ + c * F 0 θ) θ := by
    simpa only [F, iteratedDeriv_succ, iteratedDeriv_zero] using
      hasDerivAt_const_mul_whittakerAngularPrimitive hε ht hθ
  have hlim₀ := tendsto_whittakerAngularPrimitive_of_eventually_mem_Ioo (ε := ε) (μ := μ)
    hs ht Real.sin_zero nhdsWithin_le_nhds (Ioo_mem_nhdsGT Real.pi_pos)
  have hlimπ := tendsto_whittakerAngularPrimitive_of_eventually_mem_Ioo (ε := ε) (μ := μ)
    hs ht Real.sin_pi nhdsWithin_le_nhds (Ioo_mem_nhdsLT Real.pi_pos)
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

end TauCeti
