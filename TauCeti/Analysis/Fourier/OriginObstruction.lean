/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import TauCeti.Analysis.Fourier.Inversion
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.Continuous

/-!
# Joint approximation in `Lᵖ ∩ 𝓕⁻¹(L¹)` near the origin

On a finite-dimensional real inner product space `V` and for a complex Banach space `E`, a
function `u : V → E` in the inverse Fourier image of `L¹` has an integrable datum `v` with
`u = 𝓕⁻ v` almost everywhere, unique up to almost-everywhere equality, and is measured by the
joint norm `‖u‖_p + ‖v‖₁`. This file shows that, for `E` nonzero, two natural classes are not
jointly dense for this norm: functions continuous at a point and vanishing there (for every
exponent `p`), and inverse transforms of data vanishing at the origin (for `p = 1`).

* **Spatial functions vanishing at a point.** If `u` is continuous at `x` and almost everywhere
  `𝓕⁻ v` with `v` integrable, then `‖u x - 𝓕⁻ g x‖ ≤ ‖v - g‖₁` for every `g`
  (`ContinuousAt.enorm_sub_fourierInv_apply_le_eLpNorm_sub`). The value at `x` is thus
  controlled by the `L¹` distance of the Fourier data alone, and vanishing at `x` is preserved
  under `L¹` convergence of the Fourier data: a joint limit of functions continuous at `x` and
  vanishing there has `𝓕⁻ g x = 0`, whatever the exponent `p`
  (`TauCeti.fourierInv_apply_eq_zero_of_tendsto_eLpNorm_sub`). At the origin `𝓕⁻ g 0 = ∫ g`.
* **Inverse transforms of data vanishing at the origin, in `L¹`.** If `f` and `𝓕⁻ f` are
  integrable and `f` is continuous at the origin, Fourier inversion gives `∫ 𝓕⁻ f = f 0`
  (`MeasureTheory.Integrable.integral_fourierInv_eq`). So every inverse transform of a datum which
  is continuous at the origin and vanishes there has integral zero
  (`ContinuousAt.integral_fourierInv_eq_zero`), and since the integral is continuous on `L¹`, so
  does every `L¹` limit of such inverse transforms
  (`TauCeti.integral_eq_zero_of_tendsto_eLpNorm_fourierInv_sub`).

These general facts live in `TauCeti.Analysis.Fourier.Continuous` and
`TauCeti.Analysis.Fourier.Inversion`. The unit Gaussian `ξ ↦ exp (-π ‖ξ‖²) x₀` lies in every `Lᵖ`
(`TauCeti.memLp_gaussian_pi_smul`) and is its own inverse Fourier transform
(`TauCeti.fourierInv_gaussian_pi_smul`). Its value at the origin and its integral both equal `x₀`.
Hence for `x₀ ≠ 0` it is a joint limit of neither class: not of the first at any exponent
(`TauCeti.not_tendsto_eLpNorm_sub_gaussian_pi_smul_of_apply_eq_zero`), and not of the second in
`L¹` (`TauCeti.not_tendsto_eLpNorm_fourierInv_sub_gaussian_pi_smul`).
-/

public section

open MeasureTheory Filter Topology Complex
open scoped FourierTransform

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace TauCeti

/-- **Functions vanishing at the origin do not jointly approximate the Gaussian.** If `u i` are
continuous at the origin, vanish there and are almost everywhere the inverse Fourier transforms of
`v i`, then the data `v i` do not converge in `L¹` to the unit Gaussian
`ξ ↦ exp (-π ‖ξ‖²) x₀`, `x₀ ≠ 0`. -/
theorem not_tendsto_eLpNorm_sub_gaussian_pi_smul_of_apply_eq_zero [CompleteSpace E] {ι : Type*}
    {l : Filter ι} [l.NeBot] {u v : ι → V → E} {x₀ : E} (hx₀ : x₀ ≠ 0)
    (hu : ∀ i, ContinuousAt (u i) 0) (hu0 : ∀ i, u i 0 = 0)
    (huv : ∀ i, u i =ᵐ[volume] 𝓕⁻ (v i)) :
    ¬Tendsto (fun i => eLpNorm (v i - fun ξ => cexp (-Real.pi * ‖ξ‖ ^ 2) • x₀) 1 volume) l
      (𝓝 0) := fun h => hx₀ <| by
  have h0 := fourierInv_apply_eq_zero_of_tendsto_eLpNorm_sub hu hu0 huv h
  rw [fourierInv_gaussian_pi_smul] at h0
  simpa using h0

/-- **Inverse transforms of data vanishing at the origin do not approximate the Gaussian in
`L¹`.** If `ψ i` are continuous at the origin and vanish there, then `𝓕⁻ (ψ i)` does not converge
in `L¹` to the unit Gaussian `ξ ↦ exp (-π ‖ξ‖²) x₀`, `x₀ ≠ 0`. -/
theorem not_tendsto_eLpNorm_fourierInv_sub_gaussian_pi_smul [CompleteSpace E] {ι : Type*}
    {l : Filter ι} [l.NeBot] {ψ : ι → V → E} {x₀ : E} (hx₀ : x₀ ≠ 0)
    (hc : ∀ i, ContinuousAt (ψ i) 0) (h0 : ∀ i, ψ i 0 = 0) :
    ¬Tendsto (fun i => eLpNorm (𝓕⁻ (ψ i) - fun ξ => cexp (-Real.pi * ‖ξ‖ ^ 2) • x₀) 1 volume)
      l (𝓝 0) := fun h => hx₀ <| by
  rw [← integral_gaussian_pi_smul (V := V) x₀]
  exact integral_eq_zero_of_tendsto_eLpNorm_fourierInv_sub hc h0 h

end TauCeti
