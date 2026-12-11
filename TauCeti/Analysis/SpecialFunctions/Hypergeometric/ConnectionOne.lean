/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import TauCeti.Analysis.Complex.IntegerCompl
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.EulerTransformation
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.SolutionPairs.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# The Gauss hypergeometric connection formula at one

On the intersection of the unit disks about zero and one, DLMF 15.8.4 expresses the
regularized Gauss series at `z` in terms of two regularized series at `1 - z`.
The formula holds even when the parameter excess `c - a - b` is an integer.

The proof uses the solution pair and its Wronskian (DLMF 15.10.4–5). Gauss's summation
theorem determines the first coefficient when the parameter excess has real part in
`(0, 1)`. Eliminating the second solution by taking a determinant at two arguments
gives an identity entire in `c`. Euler's transformation then exchanges the solutions
and determines the second coefficient. See Olver, *Asymptotics and Special Functions*,
Chapter 5, §10, and <https://dlmf.nist.gov/15.8.E4>.
-/

public section

open Filter Metric Set
open scoped Real Topology

namespace Complex

noncomputable section

private def connectionLens : Set ℂ := ball 0 1 ∩ ball 1 1

private theorem mem_connectionLens {z : ℂ} :
    z ∈ connectionLens ↔ ‖z‖ < 1 ∧ ‖1 - z‖ < 1 := by
  simp [connectionLens, mem_ball, dist_eq_norm, norm_sub_rev z 1]

private theorem isOpen_connectionLens : IsOpen connectionLens :=
  isOpen_ball.inter isOpen_ball

private theorem one_sub_mem_slitPlane_of_mem_connectionLens {z : ℂ} (hz : z ∈ connectionLens) :
    1 - z ∈ slitPlane :=
  one_sub_mem_slitPlane_of_norm_lt_one (mem_connectionLens.mp hz).1

private def connectionFirst (a b c z : ℂ) : ℂ :=
  regularizedGaussHGFun a b (a + b - c + 1) (1 - z)

private def connectionSecond (a b c z : ℂ) : ℂ :=
  (1 - z) ^ (c - a - b) * regularizedGaussHGFun (c - a) (c - b) (c - a - b + 1) (1 - z)

private def connectionLhs (a b c z : ℂ) : ℂ :=
  (sin (π * (c - a - b)) / π) * regularizedGaussHGFun a b c z

private def connectionFirstCoeff (a b c : ℂ) : ℂ :=
  (Gamma (c - a) * Gamma (c - b))⁻¹

private theorem exists_connection_coefficients (a b c : ℂ) (hc : ∀ n : ℤ, c - a - b ≠ n) :
    ∃ A B : ℂ, ∀ z ∈ connectionLens,
      connectionLhs a b c z = A * connectionFirst a b c z + B * connectionSecond a b c z := by
  have hpc : IsPreconnected connectionLens :=
    ((convex_ball (0 : ℂ) 1).inter (convex_ball 1 1)).isPreconnected
  obtain ⟨A, B, h⟩ :=
    IsOpen.exists_eq_mul_add_mul_regularizedGaussHGFun_one_sub_of_hypergeometricEquation
      (a := a) (b := b) (c := c) (w := regularizedGaussHGFun a b c) isOpen_connectionLens hpc
      (fun _ hz ↦ ⟨one_sub_mem_slitPlane_of_mem_connectionLens hz, (mem_connectionLens.mp hz).2⟩) hc
      ((analyticOnNhd_regularizedGaussHGFun a b c).differentiableOn.mono inter_subset_left)
      (fun z hz ↦ by
        simpa only [Function.iterate_succ_apply, Function.iterate_zero_apply] using
          regularizedGaussHGFun_ode a b c (mem_connectionLens.mp hz).1)
  refine ⟨sin (π * (c - a - b)) / π * A, sin (π * (c - a - b)) / π * B, ?_⟩
  intro z hz
  simp only [connectionLhs, connectionFirst, connectionSecond, h z hz, mul_add, mul_assoc]

private theorem tendsto_connectionLens_ofReal :
    Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[<] 1) (𝓝[connectionLens] (1 : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [ContinuousWithinAt, ofReal_one] using
      (continuous_ofReal.continuousAt (x := (1 : ℝ))).continuousWithinAt
  · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with x hx
    rw [mem_connectionLens]
    simp only [norm_real, ← ofReal_one, ← ofReal_sub, Real.norm_eq_abs]
    exact ⟨abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩,
      abs_lt.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩

private theorem connection_first_coeff_of_re {a b c A B : ℂ}
    (h₀ : 0 < (c - a - b).re) (hΓ : Gamma (1 - (c - a - b)) ≠ 0)
    (h : ∀ z ∈ connectionLens, connectionLhs a b c z =
      A * connectionFirst a b c z + B * connectionSecond a b c z) :
    A = connectionFirstCoeff a b c := by
  let δ := c - a - b
  have hδpos : 0 < δ.re := h₀
  have hδ : δ ≠ 0 := ne_of_apply_ne re (by simpa only [zero_re] using hδpos.ne')
  have harg : Tendsto (fun z : ℂ ↦ 1 - z) (𝓝[connectionLens] (1 : ℂ)) (𝓝 0) := by
    have hc : ContinuousWithinAt (fun z : ℂ ↦ 1 - z) connectionLens 1 :=
      (continuous_const.sub continuous_id).continuousWithinAt
    simpa [ContinuousWithinAt] using hc
  have hF := (tendsto_regularizedGaussHGFun_nhdsWithin_ball_one (a := a) (b := b) (c := c)
    (by simp only [sub_re, add_re] at h₀ ⊢; linarith)).mono_left
      (nhdsWithin_mono 1 (inter_subset_left : connectionLens ⊆ ball 0 1))
  have hG₀ := analyticAt_regularizedGaussHGFun a b (a + b - c + 1) (z := 0) (by simp)
  have hH₀ := analyticAt_regularizedGaussHGFun (c - a) (c - b) (δ + 1) (z := 0) (by simp)
  have hG := hG₀.continuousAt.tendsto.comp harg
  have hH := hH₀.continuousAt.tendsto.comp harg
  have hpow : Tendsto (fun z : ℂ ↦ (1 - z) ^ δ) (𝓝[connectionLens] (1 : ℂ)) (𝓝 0) := by
    simpa only [Function.comp_def, zero_cpow hδ] using
      (continuousAt_cpow_const_of_re_pos (z := 0) (Or.inl (by simp)) hδpos).tendsto.comp harg
  have hEq := eventuallyEq_nhdsWithin_of_eqOn (a := (1 : ℂ)) h
  have : (𝓝[connectionLens] (1 : ℂ)).NeBot := tendsto_connectionLens_ofReal.neBot
  have hl := hF.const_mul (sin (π * δ) / π)
  have hr := (hG.const_mul A).add ((hpow.mul hH).const_mul B)
  have hlim := tendsto_nhds_unique (hl.congr' hEq) hr
  have hsub : a + b - c + 1 = 1 - δ := by dsimp [δ]; ring
  rw [zero_mul, mul_zero, add_zero, regularizedGaussHGFun_zero, hsub] at hlim
  have hΓδ : Gamma δ ≠ 0 := Gamma_ne_zero (ne_neg_natCast_of_re_pos h₀)
  apply mul_left_injective₀ (inv_ne_zero hΓ)
  calc
    _ = _ := hlim.symm
    _ = _ := by
      rw [← inv_Gamma_mul_inv_Gamma_one_sub]
      simp only [connectionFirstCoeff, div_eq_mul_inv]
      linear_combination ((Gamma (1 - δ))⁻¹ * (Gamma (c - a) * Gamma (c - b))⁻¹) *
        inv_mul_cancel₀ hΓδ

private theorem eventually_connection_excess (a b : ℂ) :
    ∀ᶠ c : ℂ in 𝓝 (a + b + 1 / 2), 0 < (c - a - b).re ∧ (c - a - b).re < 1 := by
  have hcont : Continuous (fun c : ℂ ↦ (c - a - b).re) := by fun_prop
  have hopen : IsOpen {c : ℂ | 0 < (c - a - b).re ∧ (c - a - b).re < 1} :=
    (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)
  apply hopen.eventually_mem
  have he : a + b + 1 / 2 - a - b = (1 / 2 : ℂ) := by ring
  rw [mem_ofPred_eq, he]
  norm_num [div_re]

private theorem analyticAt_connectionFirst (a b : ℂ) {c z : ℂ} (hz : ‖1 - z‖ < 1) :
    AnalyticAt ℂ (fun d ↦ connectionFirst a b d z) c :=
  AnalyticAt.regularizedGaussHGFun analyticAt_const analyticAt_const (by fun_prop)
    analyticAt_const hz

private theorem analyticAt_connectionSecond (a b : ℂ) {c z : ℂ} (hn : 1 - z ≠ 0)
    (hz : ‖1 - z‖ < 1) :
    AnalyticAt ℂ (fun d ↦ connectionSecond a b d z) c :=
  (AnalyticAt.const_cpow (by fun_prop) (Or.inl hn)).mul
      (AnalyticAt.regularizedGaussHGFun (by fun_prop) (by fun_prop) (by fun_prop)
        analyticAt_const hz)

private theorem analyticAt_connectionLhs (a b : ℂ) {c z : ℂ} (hz : ‖z‖ < 1) :
    AnalyticAt ℂ (fun d ↦ connectionLhs a b d z) c :=
  (by fun_prop : AnalyticAt ℂ (fun d : ℂ ↦ sin (π * (d - a - b)) / π) c).mul
    (AnalyticAt.regularizedGaussHGFun analyticAt_const analyticAt_const analyticAt_id
      analyticAt_const hz)

private theorem analyticAt_connectionFirstCoeff (a b c : ℂ) :
    AnalyticAt ℂ (fun d ↦ connectionFirstCoeff a b d) c := by
  have hΓ := differentiable_one_div_Gamma.analyticAt
  have ha := (hΓ (c - a)).comp_sub a
  have hb := (hΓ (c - b)).comp_sub b
  rw [sub_add_cancel] at ha hb
  simpa only [connectionFirstCoeff, mul_inv, one_div] using ha.fun_mul hb

private theorem connection_first_determinant (a b c : ℂ) {z w : ℂ}
    (hz : z ∈ connectionLens) (hw : w ∈ connectionLens) :
    connectionLhs a b c z * connectionSecond a b c w -
        connectionLhs a b c w * connectionSecond a b c z =
      connectionFirstCoeff a b c * (connectionFirst a b c z * connectionSecond a b c w -
        connectionFirst a b c w * connectionSecond a b c z) := by
  have hz' := mem_connectionLens.mp hz
  have hw' := mem_connectionLens.mp hw
  have hsz {d : ℂ} : AnalyticAt ℂ (fun d ↦ connectionSecond a b d z) d :=
    analyticAt_connectionSecond a b
      (slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_connectionLens hz)) hz'.2
  have hsw {d : ℂ} : AnalyticAt ℂ (fun d ↦ connectionSecond a b d w) d :=
    analyticAt_connectionSecond a b
      (slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_connectionLens hw)) hw'.2
  have hf (d : ℂ) : AnalyticAt ℂ (fun d ↦
      connectionLhs a b d z * connectionSecond a b d w -
        connectionLhs a b d w * connectionSecond a b d z) d :=
    ((analyticAt_connectionLhs a b hz'.1).mul hsw).sub
      ((analyticAt_connectionLhs a b hw'.1).mul hsz)
  have hg (d : ℂ) : AnalyticAt ℂ (fun d ↦ connectionFirstCoeff a b d *
      (connectionFirst a b d z * connectionSecond a b d w -
        connectionFirst a b d w * connectionSecond a b d z)) d :=
    (analyticAt_connectionFirstCoeff a b d).mul
      (((analyticAt_connectionFirst a b hz'.2).mul hsw).sub
        ((analyticAt_connectionFirst a b hw'.2).mul hsz))
  refine congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun d _ ↦ hf d) (fun d _ ↦ hg d)
    (z₀ := a + b + 1 / 2) ?_) c
  filter_upwards [eventually_connection_excess a b] with d hd
  have hne (n : ℤ) : d - a - b ≠ n := by
    intro hn
    have hn' : (0 : ℝ) < n ∧ (n : ℝ) < 1 := by simpa [hn] using hd
    have hpos : 0 < n := by exact_mod_cast hn'.1
    have hlt : n < 1 := by exact_mod_cast hn'.2
    omega
  obtain ⟨A, B, h⟩ := exists_connection_coefficients a b d hne
  have hpos : 0 < (1 - (d - a - b)).re := by
    rw [sub_re, one_re]
    exact sub_pos.mpr hd.2
  have hΓ := Gamma_ne_zero (ne_neg_natCast_of_re_pos hpos)
  have hA := connection_first_coeff_of_re hd.1 hΓ h
  rw [h z hz, h w hw, hA]
  ring

private theorem connection_first_coeff {a b c A B : ℂ} (hc : ∀ n : ℤ, c - a - b ≠ n)
    (h : ∀ z ∈ connectionLens, connectionLhs a b c z =
      A * connectionFirst a b c z + B * connectionSecond a b c z) :
    A = connectionFirstCoeff a b c := by
  let z : ℂ := 1 / 2
  have hz : z ∈ connectionLens := by
    rw [mem_connectionLens]
    have hhalf : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num [norm_div]
    simpa only [z, (by ring : (1 : ℂ) - 1 / 2 = 1 / 2)] using And.intro hhalf hhalf
  let f := connectionFirst a b c
  let g := connectionSecond a b c
  have hW : f z * deriv g z - deriv f z * g z ≠ 0 :=
    (wronskian_regularizedGaussHGFun_one_sub_ne_zero_iff a b
      (one_sub_mem_slitPlane_of_mem_connectionLens hz)
      (mem_connectionLens.mp hz).2).mpr hc
  have hf : DifferentiableAt ℂ f z :=
    DifferentiableAt.regularizedGaussHGFun (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (mem_connectionLens.mp hz).2
  have hg : DifferentiableAt ℂ g z :=
    ((differentiableOn_one_sub_cpow_mul_regularizedGaussHGFun_one_sub a b c).mono
      (fun _ hw ↦ ⟨one_sub_mem_slitPlane_of_mem_connectionLens hw, (mem_connectionLens.mp hw).2⟩)
      z hz).differentiableAt (isOpen_connectionLens.mem_nhds hz)
  have hder := (hg.hasDerivAt.const_mul (f z)).sub (hf.hasDerivAt.mul_const (g z))
  by_contra hA
  have hev : (fun w ↦ f z * g w - f w * g z) =ᶠ[𝓝 z] fun _ ↦ 0 := by
    filter_upwards [isOpen_connectionLens.eventually_mem hz] with w hw
    have hd := connection_first_determinant a b c hz hw
    rw [h z hz, h w hw] at hd
    refine (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hA)
    linear_combination hd
  exact hW ((hder.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const z (0 : ℂ)))

private theorem connection_swap {a b c : ℂ} {z : ℂ} (hz : ‖z‖ < 1) :
    connectionLhs (c - a) (c - b) c z =
      -((1 - z) ^ (-(c - a - b))) * connectionLhs a b c z ∧
    connectionFirst (c - a) (c - b) c z =
      (1 - z) ^ (-(c - a - b)) * connectionSecond a b c z ∧
    connectionSecond (c - a) (c - b) c z =
      (1 - z) ^ (-(c - a - b)) * connectionFirst a b c z := by
  have hn : 1 - z ≠ 0 := slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm_lt_one hz)
  have hcp : (1 - z) ^ (-(c - a - b)) * (1 - z) ^ (c - a - b) = 1 := by
    rw [← cpow_add _ _ hn, neg_add_cancel, cpow_zero]
  have he : a - (c - b) = -(c - a - b) := by ring
  have h₁ : c - a + (c - b) - c + 1 = c - a - b + 1 := by ring
  have h₂ : -(c - a - b) + 1 = a + b - c + 1 := by ring
  simp only [connectionLhs, connectionFirst, connectionSecond, he, h₁, h₂, mul_neg, sin_neg,
    neg_div, sub_sub_cancel]
  constructor
  · rw [regularizedGaussHGFun_euler a b c hz]
    linear_combination (sin (π * (c - a - b)) / π *
      regularizedGaussHGFun (c - a) (c - b) c z) * hcp
  · rw [← mul_assoc, hcp, one_mul]
    exact ⟨rfl, trivial⟩

private theorem connection_one_of_excess_not_int {a b c : ℂ} (hc : ∀ n : ℤ, c - a - b ≠ n)
    {z : ℂ} (hz : z ∈ connectionLens) :
    connectionLhs a b c z = connectionFirstCoeff a b c * connectionFirst a b c z -
      (Gamma a * Gamma b)⁻¹ * connectionSecond a b c z := by
  obtain ⟨A, B, h⟩ := exists_connection_coefficients a b c hc
  have hA := connection_first_coeff hc h
  have hc' : ∀ n : ℤ, c - (c - a) - (c - b) ≠ n := by
    intro n hn
    apply hc (-n)
    push_cast
    linear_combination -hn
  have hB := connection_first_coeff (a := c - a) (b := c - b) (c := c) (A := -B) (B := -A) hc'
    (fun w hw ↦ by
      obtain ⟨hL, hF, hS⟩ := connection_swap (a := a) (b := b) (c := c) (mem_connectionLens.mp hw).1
      rw [hL, hF, hS, h w hw]
      ring)
  simp only [connectionFirstCoeff, sub_sub_cancel] at hB
  rw [h z hz, hA, ← hB]
  ring

/-- **Connection formula at one** (DLMF 15.8.4) for the regularized Gauss series on the
intersection of the two convergence disks, for all complex parameters. -/
theorem regularizedGaussHGFun_connection_one (a b c : ℂ) {z : ℂ}
    (hz : ‖z‖ < 1) (h₁z : ‖1 - z‖ < 1) :
    (sin (π * (c - a - b)) / π) * regularizedGaussHGFun a b c z =
      regularizedGaussHGFun a b (a + b - c + 1) (1 - z) / (Gamma (c - a) * Gamma (c - b)) -
        (1 - z) ^ (c - a - b) * regularizedGaussHGFun (c - a) (c - b) (c - a - b + 1) (1 - z) /
          (Gamma a * Gamma b) := by
  have hlens := mem_connectionLens.mpr ⟨hz, h₁z⟩
  have hg (d : ℂ) : AnalyticAt ℂ (fun d ↦ connectionFirstCoeff a b d * connectionFirst a b d z -
      (Gamma a * Gamma b)⁻¹ * connectionSecond a b d z) d :=
    ((analyticAt_connectionFirstCoeff a b d).mul (analyticAt_connectionFirst a b h₁z)).sub
      (analyticAt_const.mul (analyticAt_connectionSecond a b
        (slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_connectionLens hlens)) h₁z))
  have hf : Continuous (fun d ↦ connectionLhs a b d z) :=
    continuous_iff_continuousAt.mpr fun _ ↦ (analyticAt_connectionLhs a b hz).continuousAt
  have hg' := continuous_iff_continuousAt.mpr fun d ↦ (hg d).continuousAt
  have hshift : Continuous (fun d : ℂ ↦ d + a + b) := by fun_prop
  have h := congrFun (eq_of_forall_ne_intCast (hf.comp hshift) (hg'.comp hshift) (fun d hd ↦ by
      have hcancel : d + a + b - a - b = d := by ring
      exact connection_one_of_excess_not_int (by simpa only [hcancel] using hd) hlens)) (c - a - b)
  have hc : c - a - b + a + b = c := by ring
  simp only [Function.comp_apply, hc] at h
  simpa [connectionLhs, connectionFirst, connectionSecond, connectionFirstCoeff, div_eq_mul_inv,
    mul_comm, mul_left_comm] using h

end

end Complex
