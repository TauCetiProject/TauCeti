/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.PaleyWiener
public import Mathlib.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Paley–Wiener reconstruction from Fourier support

A square-integrable trace whose `L²` Fourier transform is supported in a bounded interval
has an absolutely convergent inverse Fourier integral. The restriction of this integral to
the real axis agrees with the trace. For an entire function, the real-axis identity determines
the function everywhere.
-/

public section

noncomputable section

open Complex FourierTransform MeasureTheory Set
open scoped FourierTransform Real Interval

namespace TauCeti

private theorem inverse_fourier_eq_paleyWienerFunction {t : ℝ} (ht : 0 ≤ t)
    (g : Lp ℂ 2 (volume : Measure ℝ))
    (h : ∀ᵐ ξ ∂volume, t < 2 * π * |ξ| → g ξ = 0) :
    let φ : ℝ → ℂ := fun s ↦ ((2 * π)⁻¹ : ℝ) • g ((2 * π)⁻¹ * s)
    MemLp φ 2 (volume.restrict (Ioc (-t) t)) ∧
      ∀ x : ℝ, 𝓕⁻ (fun ξ ↦ g ξ) x = paleyWienerFunction t φ x := by
  let c : ℝ := 2 * π
  have hc : 0 < c := Real.two_pi_pos
  let φ : ℝ → ℂ := fun s ↦ c⁻¹ • g (c⁻¹ * s)
  -- Keep the rescaled density named in the membership and reconstruction goals.
  change MemLp φ 2 (volume.restrict (Ioc (-t) t)) ∧
    ∀ x : ℝ, 𝓕⁻ (fun ξ ↦ g ξ) x = paleyWienerFunction t φ x
  have hs : MemLp φ 2 ∧ ∀ᵐ s ∂volume, t < |s| → φ s = 0 :=
    (Lp.memLp g).memLp_scaled_density_and_ae_zero hc h
  obtain ⟨hφ, hzero⟩ := hs
  refine ⟨hφ.restrict _, fun x ↦ ?_⟩
  rw [Real.fourierInv_eq', paleyWienerFunction_def,
    intervalIntegral.integral_of_le (neg_le_self ht),
    ← integral_indicator measurableSet_Ioc]
  let K : ℝ → ℂ := fun ξ ↦ exp ((↑(2 * π * (ξ * x))) * I) • g ξ
  have hK : (fun ξ : ℝ ↦ exp ((↑(2 * π * inner ℝ ξ x)) * I) • g ξ) = K := by
    funext ξ
    simp only [Real.inner_apply, K]
  rw [hK]
  have he : (∫ s : ℝ, (c⁻¹ : ℝ) • K (c⁻¹ * s)) = ∫ s : ℝ, K s := by
    rw [integral_smul, Measure.integral_comp_mul_left _ _]
    rw [inv_inv, abs_of_pos hc, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  rw [← he]
  apply integral_congr_ae
  filter_upwards [hzero, Measure.ae_ne volume (-t)] with s hs hne
  have hcomp : (c⁻¹ : ℝ) • K (c⁻¹ * s) = φ s * exp (I * s * x) := by
    dsimp only [K, φ]
    have hm : 2 * π * (c⁻¹ * s * x) = s * x := by
      dsimp only [c] at hc ⊢
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    rw [hm]
    simp only [Complex.real_smul, smul_eq_mul, ofReal_mul]
    rw [show (s : ℂ) * (x : ℂ) * I = I * s * x by ring]
    ring
  rw [hcomp]
  by_cases hmem : s ∈ Ioc (-t) t
  · rw [indicator_of_mem hmem]
  · rw [indicator_of_notMem hmem, hs, zero_mul]
    by_contra! hh
    exact hmem ⟨lt_of_le_of_ne (abs_le.mp hh).1 hne.symm, (abs_le.mp hh).2⟩

/-- An entire function with square-integrable real trace is the Paley–Wiener transform of an
`L²(-t,t)` density whenever its `L²` Fourier transform vanishes outside the frequency band. -/
theorem exists_paleyWienerFunction_of_ae_fourier_support {t : ℝ} (ht : 0 ≤ t)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hL : MemLp (fun x : ℝ ↦ F x) 2 (volume : Measure ℝ))
    (hs : ∀ᵐ ξ ∂volume, t < 2 * π * |ξ| →
      (𝓕 (hL.toLp (fun x : ℝ ↦ F x)) : Lp ℂ 2 (volume : Measure ℝ)) ξ = 0) :
    ∃ φ : ℝ → ℂ, MemLp φ 2 (volume.restrict (Ioc (-t) t)) ∧ paleyWienerFunction t φ = F := by
  let g : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (hL.toLp _)
  have hi := Lp.integrable_of_ae_bandlimited g (by simpa only [Real.norm_eq_abs] using hs)
  have hg := hi.coeFn_fourierInv_toLp (Lp.memLp g)
  have hinv : 𝓕⁻ g = hL.toLp _ := by
    simpa only [g] using fourierInv_fourier_eq (hL.toLp _)
  rw [Lp.toLp_coeFn, hinv] at hg
  obtain ⟨hφ, he⟩ := inverse_fourier_eq_paleyWienerFunction ht g hs
  let φ : ℝ → ℂ := fun s ↦ ((2 * π)⁻¹ : ℝ) • g ((2 * π)⁻¹ * s)
  refine ⟨φ, hφ, (differentiable_paleyWienerFunction t φ).eq_of_ofReal_eq hF ?_⟩
  have ha : (fun x : ℝ ↦ paleyWienerFunction t φ x) =ᵐ[volume] fun x : ℝ ↦ F x := by
    filter_upwards [hg, hL.coeFn_toLp] with x hx hfx
    exact (he x).symm.trans (hx.symm.trans hfx)
  have hd := (differentiable_paleyWienerFunction t φ).continuous.comp continuous_ofReal
  exact congrFun (Measure.eq_of_ae_eq ha hd (hF.continuous.comp continuous_ofReal))

end TauCeti
