/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import TauCeti.Analysis.PositiveDefinite.Kernel.Stationary
public import TauCeti.Probability.Determinantal.PointProcess
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Fourier.Continuous

/-!
# Stationary determinantal kernels and the Gaussian model

A *stationary kernel* `(x, y) ↦ C₀ (x - y)` (`TauCeti.stationaryKernel`) has the constant
diagonal `C₀ 0`; so a determinantal point process whose kernel is stationary has intensity
`C₀(0)` times the reference measure.

The Gaussian covariance `ρ exp (-(‖x‖ / α)²)` (`TauCeti.gaussianCovariance`), with amplitude `ρ`,
on a real inner product space of dimension `d` has, for `α > 0`, the Fourier transform (in
Mathlib's convention `e^{-2πi⟨x, ξ⟩}`) `ρ (√π α)^d exp (-(π α ‖ξ‖)²)`. When `ρ ≥ 0` this is the
spectral density of the covariance, and when the Gaussian covariance is the kernel of a
determinantal point process, `ρ` is its intensity.

## Main declarations

* `TauCeti.IsDeterminantal.intensity_stationary`: a determinantal point process with stationary
  kernel `C₀ (x - y)` with respect to `μ` has intensity measure `Re C₀(0) • μ`.
* `TauCeti.gaussianCovariance`: the Gaussian covariance `ρ exp (-(‖x‖ / α)²)`, with its value
  `ρ` (the amplitude) at the origin.
* `TauCeti.fourier_gaussianCovariance`: its Fourier transform is
  `ρ (√π α)^d exp (-(π α ‖ξ‖)²)`.

## References

* F. Lavancier, J. Møller and E. Rubak, *Determinantal point process models and statistical
  inference*, J. R. Stat. Soc. Ser. B 77 (2015), 853–877, (3.1), p. 861, and Table 2, p. 863.
* F. Baccelli, B. Błaszczyszyn and M. Karray, *Random Measures, Point Processes, and Stochastic
  Geometry*, Inria, 2024 (hal-02460214v2), Example 5.6.11, p. 281.
-/

public section

open MeasureTheory Complex
open scoped FourierTransform Real

namespace TauCeti

/-- **The intensity of a determinantal point process with a stationary kernel**: if `N` is
determinantal with the stationary kernel `C₀ (x - y)` with respect to a σ-finite measure `μ`, its
intensity measure is `Re C₀(0) • μ`, where `Re C₀(0)` is read through `ENNReal.ofReal` (so a
negative real part gives the zero measure). -/
theorem IsDeterminantal.intensity_stationary {Ω S 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
    [TopologicalSpace S] [MeasurableSpace S] [AddGroup S] [R1Space S] [SigmaCompactSpace S]
    [OpensMeasurableSpace S] {P : Measure Ω} {N : Ω → PointMeasure S} {C₀ : S → 𝕜}
    {μ : Measure S} [SigmaFinite μ] (h : IsDeterminantal P N (stationaryKernel C₀) μ) :
    Measure.intensity P (fun ω ↦ (N ω : Measure S)) =
      ENNReal.ofReal (RCLike.re (C₀ 0)) • μ := by
  rw [h.intensity_eq_withDensity]
  simp only [stationaryKernel_apply, sub_self, withDensity_const]

/-! ### The Gaussian covariance -/

section Gaussian

variable {V : Type*}

/-- The **Gaussian covariance** `ρ exp (-(‖x‖ / α)²)` with amplitude `ρ` and scale `α`. -/
noncomputable def gaussianCovariance [Norm V] (ρ α : ℝ) (x : V) : ℂ :=
  ρ * Real.exp (-(‖x‖ / α) ^ 2)

/-- The Gaussian covariance is `ρ exp (-(‖x‖ / α)²)`. -/
theorem gaussianCovariance_def [Norm V] (ρ α : ℝ) (x : V) :
    gaussianCovariance ρ α x = ρ * Real.exp (-(‖x‖ / α) ^ 2) :=
  (rfl)

/-- The Gaussian covariance at the origin is the amplitude `ρ`. -/
@[simp]
theorem gaussianCovariance_zero [SeminormedAddGroup V] (ρ α : ℝ) :
    gaussianCovariance ρ α (0 : V) = ρ := by
  simp [gaussianCovariance_def]

/-- **The Fourier transform of the Gaussian covariance**: for `α > 0`, the Fourier transform of
the Gaussian covariance `ρ exp (-(‖x‖ / α)²)` on a real inner product space of dimension `d` is
`ρ (√π α)^d exp (-(π α ‖ξ‖)²)`; for `ρ ≥ 0` this is the Gaussian spectral density. -/
theorem fourier_gaussianCovariance [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (ρ : ℝ) {α : ℝ} (hα : 0 < α)
    (ξ : V) :
    𝓕 (gaussianCovariance ρ α : V → ℂ) ξ =
      ρ * (√π * α) ^ Module.finrank ℝ V * Real.exp (-(π * α * ‖ξ‖) ^ 2) := by
  set b : ℝ := α⁻¹ ^ 2
  have hb : 0 < (b : ℂ).re := by
    rw [Complex.ofReal_re]
    positivity
  -- The Gaussian covariance is `ρ` times Mathlib's Gaussian `exp (-b ‖x‖²)`, `b = α⁻²`.
  have hfun : gaussianCovariance ρ α = (ρ : ℂ) • fun v : V ↦ cexp (-b * ‖v‖ ^ 2) := by
    funext v
    rw [gaussianCovariance_def, Complex.ofReal_exp, Pi.smul_apply, smul_eq_mul]
    congr 2
    push_cast [b]
    ring
  -- `(π / b) ^ (d / 2) = (√π α) ^ d`, as complex and real powers of a positive real.
  have hpow : ((π : ℂ) / b) ^ (Module.finrank ℝ V / 2 : ℂ) =
      ((√π * α) ^ Module.finrank ℝ V : ℝ) := by
    have hπb : (π : ℂ) / b = ((√π * α) ^ 2 : ℝ) := by
      rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]
      push_cast [b]
      field_simp
    have hd : (Module.finrank ℝ V / 2 : ℂ) = ((Module.finrank ℝ V / 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hπb, hd, ← Complex.ofReal_cpow (by positivity),
      Real.rpow_div_two_eq_sqrt _ (by positivity), Real.sqrt_sq (by positivity),
      Real.rpow_natCast]
  rw [hfun, Real.fourier_const_smul, Pi.smul_apply, smul_eq_mul,
    fourier_gaussian_innerProductSpace hb, hpow, Complex.ofReal_exp, mul_assoc]
  push_cast
  congr 3
  push_cast [b]
  field_simp

end Gaussian

end TauCeti
