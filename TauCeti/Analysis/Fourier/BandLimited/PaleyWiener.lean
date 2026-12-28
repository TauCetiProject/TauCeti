/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BandLimited
public import TauCeti.Analysis.Fourier.PaleyWiener.Space
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Band-limited signals as Paley–Wiener functions

A signal band-limited to `[-B, B]` in ordinary frequency (`TauCeti.IsBandLimited B`) is the
restriction to the real line of an entire function in the Paley–Wiener space `PW_{2πB}`, whose
members are written `F(z) = ∫_{-2πB}^{2πB} φ(s) e^{isz} ds` with `φ ∈ L²(-2πB, 2πB)` in angular
frequency. The substitution `s = 2πξ` passes between the spectrum `G` of the signal and the
Paley–Wiener density `φ(s) = (2π)⁻¹ G(s / 2π)`
(`TauCeti.fourierInv_eq_paleyWienerFunction`), and every member of `PW_{2πB}` arises in this way.

This identification carries the theory of `PW_t` over to band-limited signals: in particular every
band-limited signal extends to an entire function of exponential type at most `2πB`
(`TauCeti.IsBandLimited.exists_differentiable_eq_and_norm_le`).

## Main results

* `TauCeti.isBandLimited_iff_exists_mem_paleyWienerSpace`: for `B ≥ 0`, a signal is band-limited
  to `[-B, B]` exactly when it is the real restriction of a member of `PW_{2πB}`.
* `TauCeti.IsBandLimited.exists_differentiable_eq_and_norm_le`: a band-limited signal is the
  restriction to the real line of an entire function of exponential type at most `2πB`.
-/

public section

noncomputable section

open MeasureTheory Set Complex
open scoped Real FourierTransform

namespace TauCeti

variable {B : ℝ} {f : ℝ → ℂ}

/-- **Band-limited signals are Paley–Wiener functions.** For `B ≥ 0`, a signal is band-limited
to `[-B, B]` exactly when it is the restriction to the real line of a function of the
Paley–Wiener space `PW_{2πB}`. A spectrum `G` corresponds to the density `s ↦ (2π)⁻¹ G(s / 2π)`
(`TauCeti.fourierInv_eq_paleyWienerFunction`). -/
theorem isBandLimited_iff_exists_mem_paleyWienerSpace (hB : 0 ≤ B) :
    IsBandLimited B f ↔ ∃ F ∈ paleyWienerSpace (2 * π * B) (by positivity), ∀ x : ℝ, f x = F x := by
  have hc : (0 : ℝ) < 2 * π := Real.two_pi_pos
  have ht : 0 ≤ 2 * π * B := by positivity
  have hae {G : ℝ → ℂ} (hs : ∀ ξ, B < |ξ| → G ξ = 0) :
      ∀ᵐ ξ ∂volume, 2 * π * B < 2 * π * |ξ| → G ξ = 0 :=
    .of_forall fun ξ hξ ↦ hs ξ (lt_of_mul_lt_mul_left hξ hc.le)
  constructor
  · intro hf
    obtain ⟨G, hG, hs, rfl⟩ := isBandLimited_iff.mp hf
    exact ⟨_, (mem_paleyWienerSpace_iff ht).mpr ⟨_,
      (hG.memLp_scaled_density_and_ae_zero hc (hae hs)).1.restrict _, rfl⟩,
      fourierInv_eq_paleyWienerFunction (hae hs)⟩
  · rintro ⟨F, hF, hfF⟩
    obtain ⟨φ, hφ, rfl⟩ := (mem_paleyWienerSpace_iff ht).mp hF
    -- The spectrum is the density, extended by zero and rescaled to ordinary frequency.
    let ψ : ℝ → ℂ := (Ioc (-(2 * π * B)) (2 * π * B)).indicator φ
    have hψ : MemLp ψ 2 :=
      (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr hφ
    let G : ℝ → ℂ := fun ξ ↦ (2 * π : ℝ) • ψ (2 * π * ξ)
    have hG : MemLp G 2 := by
      simpa only [G, ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_mk0, smul_eq_mul,
        Pi.smul_def] using
        (hψ.comp_continuousLinearEquiv (ContinuousLinearEquiv.smulLeft
          (Units.mk0 (2 * π) hc.ne'))).const_smul (2 * π : ℝ)
    have hs : ∀ ξ, B < |ξ| → G ξ = 0 := fun ξ hξ ↦ by
      have hnot : 2 * π * ξ ∉ Ioc (-(2 * π * B)) (2 * π * B) := fun hmem ↦ by
        have h := abs_le.mpr ⟨hmem.1.le, hmem.2⟩
        rw [abs_mul, abs_of_pos hc] at h
        exact (mul_lt_mul_of_pos_left hξ hc).not_ge h
      simp [G, ψ, indicator_of_notMem hnot]
    refine isBandLimited_iff.mpr ⟨G, hG, hs, funext fun x ↦ ?_⟩
    have hdens : (fun s ↦ ((2 * π)⁻¹ : ℝ) • G ((2 * π)⁻¹ * s)) = ψ := by
      funext s
      simp only [G, mul_inv_cancel_left₀ hc.ne', smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    rw [hfF x, fourierInv_eq_paleyWienerFunction (hae hs) x, hdens,
      ← paleyWienerFunction_eq_paleyWienerFunction_indicator ht le_rfl]

/-- A band-limited signal is the restriction to the real line of an entire function of
exponential type at most `2πB`: `|F(z)| ≤ C e^{2πB |Im z|}` for some constant `C`. -/
theorem IsBandLimited.exists_differentiable_eq_and_norm_le (hf : IsBandLimited B f) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, f x = F x) ∧
      ∃ C : ℝ, ∀ z : ℂ, ‖F z‖ ≤ C * Real.exp (2 * π * B * |z.im|) := by
  rcases le_or_gt 0 B with hB | hB
  · obtain ⟨F, hF, hfF⟩ := (isBandLimited_iff_exists_mem_paleyWienerSpace hB).mp hf
    obtain ⟨φ, -, rfl⟩ := (mem_paleyWienerSpace_iff (by positivity)).mp hF
    exact ⟨_, differentiable_paleyWienerFunction _ φ, hfF, _,
      norm_paleyWienerFunction_le (by positivity) φ⟩
  · refine ⟨0, differentiable_const 0, fun x ↦ ?_, 0, fun z ↦ by simp⟩
    simp [hf.eq_zero_of_nonpos hB.le]

end TauCeti
