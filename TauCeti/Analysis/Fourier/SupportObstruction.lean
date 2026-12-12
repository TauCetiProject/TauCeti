/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.Continuous

/-!
# Obstructions to Fourier approximation with support away from zero

The joint norm on `Lᵖ ∩ 𝓕⁻¹(L¹)` controls both the `Lᵖ` error of a function and the `L¹` error
of its Fourier datum. Requiring approximating tests to vanish near the origin imposes two
different restrictions.

* An inverse Fourier transform of a Schwartz test vanishing at zero has integral zero.
  Consequently its `L¹` distance from an integrable function `f` is at least `‖∫ f‖`.
  Any `L¹` limit of these inverse transforms must have integral zero.
* A spatial Schwartz test vanishing at zero has Fourier-data distance from an integrable
  datum `v` at least `‖𝓕⁻ v 0‖`. Thus convergence of the data in `L¹` forces the limiting
  inverse transform to vanish at zero, regardless of the spatial exponent.

The Gaussian `exp (-π ‖x‖²)` has integral one and value one at zero and is its own Fourier
transform. It gives a joint error of at least one for either restricted class: for inverse
transforms at `p = 1`, and for spatial tests at every exponent. The estimates hold for all
Schwartz tests vanishing at zero, hence in particular for compactly supported smooth tests
whose support avoids zero.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §2.4 (approximation in the inverse Fourier image of `L¹`).
-/

public section

open MeasureTheory Filter
open scoped ENNReal FourierTransform Topology SchwartzMap

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

namespace SchwartzMap

/-- Inverse transforms of Schwartz tests vanishing at zero stay at `L¹` distance at least
`‖∫ f‖` from any function `f`. -/
theorem eNorm_integral_le_eLpNorm_sub_fourierInv (ψ : 𝓢(V, E)) (f : V → E)
    (hψ : ψ 0 = 0) :
    ‖∫ x, f x‖ₑ ≤ eLpNorm (f - ⇑(𝓕⁻ ψ : 𝓢(V, E))) 1 volume := by
  by_cases hf : Integrable f
  · have hi := (𝓕⁻ ψ).integrable (μ := volume)
    have heq : ∫ x, (f - ⇑(𝓕⁻ ψ : 𝓢(V, E))) x = ∫ x, f x := by
      rw [integral_sub' hf hi]
      simp_rw [SchwartzMap.fourierInv_apply_eq_fourier_neg]
      rw [integral_neg_eq_self, ψ.integral_fourier_eq, hψ, sub_zero]
    rw [← heq, eLpNorm_one_eq_lintegral_eNorm (hf.sub hi).aestronglyMeasurable]
    exact eNorm_integral_le_lintegral_eNorm _
  · simp [integral_undef hf]

/-- A spatial Schwartz test vanishing at zero has Fourier-data distance from `v` at least
`‖𝓕⁻ v 0‖`. In particular such tests cannot approximate a function nonzero at zero in the
norm of its `L¹` Fourier datum. -/
theorem eNorm_fourierInv_apply_zero_le_eLpNorm_sub_fourier (φ : 𝓢(V, E)) (v : V → E)
    (hφ : φ 0 = 0) :
    ‖𝓕⁻ v 0‖ₑ ≤ eLpNorm (v - ⇑(𝓕 φ : 𝓢(V, E))) 1 volume := by
  by_cases hv : Integrable v
  · have hi := (𝓕 φ).integrable (μ := volume)
    have heq : ∫ ξ, (v - ⇑(𝓕 φ : 𝓢(V, E))) ξ = 𝓕⁻ v 0 := by
      rw [integral_sub' hv hi, φ.integral_fourier_eq, hφ, sub_zero]
      simp [Real.fourierInv_eq]
    rw [← heq, eLpNorm_one_eq_lintegral_eNorm (hv.sub hi).aestronglyMeasurable]
    exact eNorm_integral_le_lintegral_eNorm _
  · simp [Real.fourierInv_eq, integral_undef hv]

end SchwartzMap

namespace TauCeti

/-- An `L¹` limit of inverse transforms of Schwartz tests vanishing at zero has integral zero.
The tests need not have compact support. -/
theorem integral_eq_zero_of_tendsto_eLpNorm_sub_fourierInv {f : V → E}
    {ι : Type*} {l : Filter ι} [l.NeBot] {ψ : ι → 𝓢(V, E)} (hψ : ∀ i, ψ i 0 = 0)
    (hlim : Tendsto (fun i ↦ eLpNorm (f - ⇑(𝓕⁻ (ψ i) : 𝓢(V, E))) 1 volume) l (𝓝 0)) :
    ∫ x, f x = 0 := by
  have h := ge_of_tendsto hlim (.of_forall fun i ↦
    (ψ i).eNorm_integral_le_eLpNorm_sub_fourierInv f (hψ i))
  exact eNorm_eq_zero.mp (nonpos_iff_eq_zero.mp h)

/-- If the Fourier data of spatial Schwartz tests vanishing at zero converge in `L¹`, the
inverse transform of their limit vanishes at zero. -/
theorem fourierInv_apply_zero_eq_zero_of_tendsto_eLpNorm_sub_fourier {v : V → E}
    {ι : Type*} {l : Filter ι} [l.NeBot] {φ : ι → 𝓢(V, E)} (hφ : ∀ i, φ i 0 = 0)
    (hlim : Tendsto (fun i ↦ eLpNorm (v - ⇑(𝓕 (φ i) : 𝓢(V, E))) 1 volume) l (𝓝 0)) :
    𝓕⁻ v 0 = 0 := by
  have h := ge_of_tendsto hlim (.of_forall fun i ↦
    (φ i).eNorm_fourierInv_apply_zero_le_eLpNorm_sub_fourier v (hφ i))
  exact eNorm_eq_zero.mp (nonpos_iff_eq_zero.mp h)

end TauCeti

namespace SchwartzMap

/-- The unit Gaussian cannot be approximated in the joint `L¹ ∩ 𝓕⁻¹(L¹)` norm by inverse
transforms of tests vanishing at zero: their spatial `L¹` error alone is at least one. -/
theorem one_le_eLpNorm_gaussian_sub_fourierInv (ψ : 𝓢(V, ℂ))
    (hψ : ψ 0 = 0) :
    1 ≤ eLpNorm ((gaussian (b := Real.pi) (by simpa using Real.pi_pos) : V → ℂ) -
      ⇑(𝓕⁻ ψ : 𝓢(V, ℂ))) 1 volume := by
  let g : 𝓢(V, ℂ) := gaussian (b := Real.pi) (by simpa using Real.pi_pos)
  have hg : ∫ x, g x = 1 := by
    rw [coe_gaussian,
      GaussianFourier.integral_cexp_neg_mul_sq_norm (by simpa using Real.pi_pos)]
    simp only [div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), Complex.one_cpow]
  simpa only [hg, eNorm_one] using
    ψ.eNorm_integral_le_eLpNorm_sub_fourierInv g hψ

/-- At every exponent, the joint error in approximating the unit Gaussian by a spatial test
vanishing at zero is at least one. The Fourier-data error already has this lower bound. -/
theorem one_le_eLpNorm_gaussian_sub_fourier_add_eLpNorm_sub (φ : 𝓢(V, ℂ))
    (hφ : φ 0 = 0) (p : ℝ≥0∞) :
    1 ≤ eLpNorm ((gaussian (b := Real.pi) (by simpa using Real.pi_pos) : V → ℂ) -
        ⇑(𝓕 φ : 𝓢(V, ℂ))) 1 volume +
      eLpNorm ((gaussian (b := Real.pi) (by simpa using Real.pi_pos) : V → ℂ) - ⇑φ) p volume := by
  let g : 𝓢(V, ℂ) := gaussian (b := Real.pi) (by simpa using Real.pi_pos)
  have hg : 𝓕⁻ (g : V → ℂ) 0 = 1 := by
    rw [← fourierInv_coe, fourierInv_gaussian]
    simp only [div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), Complex.one_cpow,
      norm_zero, Complex.ofReal_zero, zero_pow two_ne_zero, mul_zero, zero_div, Complex.exp_zero,
      mul_one]
  have h := φ.eNorm_fourierInv_apply_zero_le_eLpNorm_sub_fourier g hφ
  rw [hg, eNorm_one] at h
  exact h.trans le_self_add

end SchwartzMap
