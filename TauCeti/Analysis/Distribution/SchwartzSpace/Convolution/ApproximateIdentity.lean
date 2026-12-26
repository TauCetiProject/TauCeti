/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.Convolution
public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.Continuous

/-!
# Approximate identities in Schwartz space

Let `φ` be a complex-valued Schwartz function with `∫ φ = 1` on an `n`-dimensional real inner
product space. For every Schwartz function `f` with values in a complex Banach space, the
convolutions of `x ↦ |c ^ n| φ (c • x)` with `f` converge to `f` in the topology of Schwartz space
as `|c| → ∞` (`SchwartzMap.tendsto_convolution_dilate`).

Convergence in Schwartz space, rather than only in `Lᵖ`, allows passage to the limit inside a
separately continuous bilinear form on Schwartz functions. In the proof of the `T(1)` theorem this
recovers the form at `f` from its values at the averages of `f` at the scales `2 ^ J`, as `J → ∞`.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton Univ. Press (1993), Ch. VII §3 (the `T(1)` theorem).
-/

public section

open scoped SchwartzMap Topology
open FourierTransform ContinuousLinearMap
open Filter (Tendsto tendsto_inv₀_cobounded)

namespace SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Approximate identities in Schwartz space.** Let `φ` be a complex-valued Schwartz function with
`∫ φ = 1`, and let the scales `c a ≠ 0` tend to infinity in absolute value along `l`. For every
Schwartz function `f` with values in a complex Banach space, the convolutions of
`x ↦ |c a ^ dim E| φ (c a • x)` with `f` converge to `f` along `l`, in the topology of Schwartz
space. -/
theorem tendsto_convolution_dilate [CompleteSpace F] {φ : 𝓢(E, ℂ)} (hφ : ∫ x, φ x = 1)
    (f : 𝓢(E, F)) {α : Type*} {l : Filter α} {c : α → ℝ} (hc : ∀ a, c a ≠ 0)
    (hcl : Tendsto c l (Bornology.cobounded ℝ)) :
    Tendsto (fun a ↦ convolution (lsmul ℂ ℂ)
      (|c a ^ Module.finrank ℝ E| • φ.dilate (hc a)) f) l (𝓝 f) := by
  have h0 : 𝓕 φ 0 = 1 := by rw [fourier_coe, Real.fourier_apply_zero, hφ]
  -- On the Fourier side this is multiplication by `𝓕 φ (c⁻¹ •)`, a cutoff equal to `1` at `0`.
  have h := ((fourierInvCLM ℂ 𝓢(E, F)).continuous.tendsto _).comp
    ((tendsto_smulLeftCLM_comp_smul (𝓕 f) h0).comp (tendsto_inv₀_cobounded.comp hcl))
  rw [fourierInvCLM_apply, fourierInv_fourier_eq] at h
  refine h.congr fun a ↦ ?_
  rw [← fourierInv_fourier_eq (F := 𝓢(E, F)) (convolution _ _ f), fourier_convolution]
  simp only [Function.comp_apply, fourierInvCLM_apply]
  congr 1
  ext ξ
  rw [smulLeftCLM_apply_apply (by fun_prop), pairing_apply_apply, lsmul_apply, fourier_smul,
    smul_apply, fourier_dilate_apply, smul_inv_smul₀ (abs_ne_zero.2 (pow_ne_zero _ (hc a)))]

end SchwartzMap
