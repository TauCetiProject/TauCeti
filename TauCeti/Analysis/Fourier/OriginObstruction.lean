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
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous

/-!
# Joint approximation in `Lᵖ ∩ 𝓕⁻¹(L¹)` near the origin

On a finite-dimensional real inner product space `V` and for a complex Banach space `E`, a
function `u : V → E` in the inverse Fourier image of `L¹` has an integrable datum `v` with
`u = 𝓕⁻ v` almost everywhere, unique up to almost-everywhere equality, and is measured by the
joint norm `‖u‖_p + ‖v‖₁`. This file shows that, for `E` nonzero, two natural classes are not
jointly dense for this norm: continuous functions vanishing at a point (for every exponent `p`),
and inverse transforms of data vanishing at the origin (for `p = 1`).

* **Spatial functions vanishing at a point.** If a continuous `u` is almost everywhere `𝓕⁻ v`
  with `v` integrable, then `u = 𝓕⁻ v` everywhere, so `‖u x - 𝓕⁻ g x‖ ≤ ‖v - g‖₁` for every
  `g` (`TauCeti.enorm_sub_fourierInv_apply_le_eLpNorm_sub`). The value at a point is thus
  controlled by the `L¹` distance of the Fourier data alone, and vanishing at `x` is preserved
  under `L¹` convergence of the Fourier data: a joint limit of continuous functions vanishing at
  `x` has `𝓕⁻ g x = 0`, whatever the exponent `p`
  (`TauCeti.fourierInv_apply_eq_zero_of_tendsto_eLpNorm_sub`). At the origin `𝓕⁻ g 0 = ∫ g`.
* **Inverse transforms of data vanishing at the origin, in `L¹`.** If `f` and `𝓕⁻ f` are
  integrable and `f` is continuous at the origin, Fourier inversion gives `∫ 𝓕⁻ f = f 0`
  (`MeasureTheory.Integrable.integral_fourierInv_eq`). So every inverse transform of a datum which
  is continuous at the origin and vanishes there has integral zero
  (`TauCeti.integral_fourierInv_eq_zero`), and since the integral is continuous on `L¹`, so does
  every `L¹` limit of such inverse transforms
  (`TauCeti.integral_eq_zero_of_tendsto_eLpNorm_fourierInv_sub`).

The unit Gaussian `ξ ↦ exp (-π ‖ξ‖²) x₀` lies in every `Lᵖ` (`TauCeti.memLp_gaussian_pi_smul`)
and is its own inverse Fourier transform (`TauCeti.fourierInv_gaussian_pi_smul`). Its value at
the origin and its integral both equal `x₀`. Hence for `x₀ ≠ 0` it is a joint limit of neither
class: not of the first at any exponent
(`TauCeti.not_tendsto_eLpNorm_sub_gaussian_pi_smul_of_apply_eq_zero`), and not of the second in
`L¹` (`TauCeti.not_tendsto_eLpNorm_fourierInv_sub_gaussian_pi_smul`).
-/

public section

open MeasureTheory Filter Topology Complex
open scoped ENNReal FourierTransform SchwartzMap

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace TauCeti

/-- **Inverse Fourier transforms of data vanishing at the origin have integral zero.** If `f` is
continuous at the origin and vanishes there, then `∫ 𝓕⁻ f = 0`. No integrability or completeness
is assumed: if `f` is not integrable then `𝓕⁻ f = 0`, and if `𝓕⁻ f` is not integrable or `E` is
not complete, the integral is zero by convention. -/
theorem integral_fourierInv_eq_zero {f : V → E} (hc : ContinuousAt f 0) (h0 : f 0 = 0) :
    ∫ x, 𝓕⁻ f x = 0 := by
  by_cases hE : CompleteSpace E
  swap
  · exact integral_of_not_completeSpace hE
  by_cases hf : Integrable f
  · by_cases h'f : Integrable (𝓕⁻ f)
    · rw [hf.integral_fourierInv_eq h'f hc, h0]
    · exact integral_undef h'f
  · simp [Real.fourierInv_eq_zero_of_not_integrable hf]

/-- **`L¹` limits of inverse transforms of data vanishing at the origin have integral zero.** If
`ψ i` is continuous at the origin and vanishes there for every `i`, and `𝓕⁻ (ψ i) → f` in `L¹`,
then `∫ f = 0`. In particular such inverse transforms do not approximate, in `L¹`, any function
whose integral is nonzero. -/
theorem integral_eq_zero_of_tendsto_eLpNorm_fourierInv_sub {ι : Type*}
    {l : Filter ι} [l.NeBot] {ψ : ι → V → E} {f : V → E} (hc : ∀ i, ContinuousAt (ψ i) 0)
    (h0 : ∀ i, ψ i 0 = 0) (h : Tendsto (fun i => eLpNorm (𝓕⁻ (ψ i) - f) 1 volume) l (𝓝 0)) :
    ∫ x, f x = 0 := by
  by_cases hf : Integrable f
  swap
  · exact integral_undef hf
  -- Eventually `𝓕⁻ (ψ i) - f` has finite `L¹` norm, so `𝓕⁻ (ψ i)` is integrable.
  have hint : ∀ᶠ i in l, Integrable (𝓕⁻ (ψ i)) := by
    filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with i hi
    have hsub : Integrable (𝓕⁻ (ψ i) - f) :=
      memLp_one_iff_integrable.1 (memLp_iff.2 (hi.trans ENNReal.one_lt_top))
    simpa using hsub.add hf
  have hlim := tendsto_integral_of_L1' f hint h
  simp only [integral_fourierInv_eq_zero (hc _) (h0 _)] at hlim
  exact (tendsto_nhds_unique tendsto_const_nhds hlim).symm

/-! ### Values of continuous functions in the inverse Fourier image -/

/-- **The value at a point is controlled by the Fourier data.** If a continuous `u` is almost
everywhere the inverse Fourier transform of `v`, then for every `g` and every point `x`,
`‖u x - 𝓕⁻ g x‖ₑ ≤ ‖v - g‖₁`. -/
theorem enorm_sub_fourierInv_apply_le_eLpNorm_sub {u v : V → E} (hu : Continuous u)
    (huv : u =ᵐ[volume] 𝓕⁻ v) (g : V → E) (x : V) :
    ‖u x - 𝓕⁻ g x‖ₑ ≤ eLpNorm (v - g) 1 volume := by
  by_cases hvg : eLpNorm (v - g) 1 volume = ∞
  · simp [hvg]
  have hvg' : Integrable (v - g) :=
    memLp_one_iff_integrable.1 (memLp_iff.2 (lt_top_iff_ne_top.2 hvg))
  by_cases hv : Integrable v
  · have hg : Integrable g := by simpa using hv.sub hvg'
    rw [(Continuous.ae_eq_iff_eq volume hu hv.continuous_fourierInv).1 huv,
      Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg, ← Pi.sub_apply,
      ← hv.fourier_sub hg]
    exact enorm_fourier_apply_le_eLpNorm_one _ _
  · -- Otherwise `g` is not integrable either, and both inverse transforms vanish.
    have hg : ¬Integrable g := fun hg => hv (by simpa using hvg'.add hg)
    rw [Real.fourierInv_eq_zero_of_not_integrable hv] at huv
    have hu0 : u = 0 := (Continuous.ae_eq_iff_eq volume hu continuous_zero).1 huv
    simp [hu0, Real.fourierInv_eq_zero_of_not_integrable hg]

/-- **Vanishing at a point is preserved under convergence of the Fourier data.** Let `u i` be
continuous functions vanishing at `x`, each almost everywhere the inverse Fourier transform of
`v i`. If `v i → g` in `L¹`, then `𝓕⁻ g x = 0`. No convergence of `u i` is needed, so for a nonzero
complex Banach target this obstructs joint approximation in `Lᵖ ∩ 𝓕⁻¹(L¹)` for every exponent `p`.
At the origin the conclusion reads `∫ g = 0`. -/
theorem fourierInv_apply_eq_zero_of_tendsto_eLpNorm_sub {ι : Type*} {l : Filter ι} [l.NeBot]
    {u v : ι → V → E} {g : V → E} {x : V} (hu : ∀ i, Continuous (u i)) (hux : ∀ i, u i x = 0)
    (huv : ∀ i, u i =ᵐ[volume] 𝓕⁻ (v i))
    (h : Tendsto (fun i => eLpNorm (v i - g) 1 volume) l (𝓝 0)) : 𝓕⁻ g x = 0 := by
  have hle : ‖𝓕⁻ g x‖ₑ ≤ 0 := ge_of_tendsto' h fun i => by
    simpa [hux i] using enorm_sub_fourierInv_apply_le_eLpNorm_sub (hu i) (huv i) g x
  simpa using hle

/-! ### The unit Gaussian -/

/-- **The unit Gaussian is its own inverse Fourier transform**, also with values in a complex
Banach space: `𝓕⁻ (ξ ↦ exp (-π ‖ξ‖²) x₀) = ξ ↦ exp (-π ‖ξ‖²) x₀`. -/
theorem fourierInv_gaussian_pi_smul [CompleteSpace E] (x₀ : E) :
    𝓕⁻ (fun ξ : V => cexp (-Real.pi * ‖ξ‖ ^ 2) • x₀) =
      fun ξ => cexp (-Real.pi * ‖ξ‖ ^ 2) • x₀ := by
  ext x
  have h := congrArg (fun φ : 𝓢(V, ℂ) => φ (-x)) (SchwartzMap.fourier_gaussian_pi (V := V))
  simp only [SchwartzMap.fourier_coe, SchwartzMap.coe_gaussian, SchwartzMap.gaussian_apply,
    norm_neg] at h
  rw [Real.fourierInv_eq_fourier_neg, fourier_smul_const, h]

/-- The unit Gaussian `ξ ↦ exp (-π ‖ξ‖²) x₀` lies in every `Lᵖ`. -/
theorem memLp_gaussian_pi_smul (x₀ : E) (p : ℝ≥0∞) :
    MemLp (fun ξ : V => cexp (-Real.pi * ‖ξ‖ ^ 2) • x₀) p volume := by
  have hπ : 0 < ((Real.pi : ℝ) : ℂ).re := by simpa using Real.pi_pos
  refine ((SchwartzMap.gaussian hπ : 𝓢(V, ℂ)).memLp p volume).of_le_mul (c := ‖x₀‖)
    (by fun_prop) (.of_forall fun ξ => ?_)
  rw [norm_smul, SchwartzMap.gaussian_apply, mul_comm]

/-- The integral of the unit Gaussian `ξ ↦ exp (-π ‖ξ‖²) x₀` is `x₀`. -/
theorem integral_gaussian_pi_smul [CompleteSpace E] (x₀ : E) :
    ∫ ξ : V, cexp (-Real.pi * ‖ξ‖ ^ 2) • x₀ = x₀ := by
  rw [← Real.fourierInv_apply_zero, fourierInv_gaussian_pi_smul]
  simp

/-- **Continuous functions vanishing at the origin do not jointly approximate the Gaussian.** If
`u i` are continuous, vanish at the origin and are almost everywhere the inverse Fourier
transforms of `v i`, then the data `v i` do not converge in `L¹` to the unit Gaussian
`ξ ↦ exp (-π ‖ξ‖²) x₀`, `x₀ ≠ 0`. -/
theorem not_tendsto_eLpNorm_sub_gaussian_pi_smul_of_apply_eq_zero [CompleteSpace E] {ι : Type*}
    {l : Filter ι} [l.NeBot] {u v : ι → V → E} {x₀ : E} (hx₀ : x₀ ≠ 0)
    (hu : ∀ i, Continuous (u i)) (hu0 : ∀ i, u i 0 = 0) (huv : ∀ i, u i =ᵐ[volume] 𝓕⁻ (v i)) :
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
