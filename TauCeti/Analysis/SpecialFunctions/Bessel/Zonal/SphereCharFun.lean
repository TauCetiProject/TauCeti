/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Zonal.Sphere
import TauCeti.Analysis.SpecialFunctions.Bessel.J.Normalized
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic

/-!
# The characteristic function of the uniform law on a sphere

The function `Ω_d(t) = TauCeti.sphereCharFun d t` is the characteristic function of the uniform law
on the unit sphere of `ℝ^d`, `d ≥ 1`, at a vector of norm `|t|`. It is the zonal Bessel function
`Ω_d(λ, r)` at real arguments with `λ r = t`, where it is real. The first cases are `Ω_1 = cos`,
`Ω_2 = J₀` and `Ω_3 = sinc`. In dimension `0` the sphere is empty and `Ω_0 = 0`.

Averages over spheres of characteristic functions are integrals of `Ω_d`: the characteristic
function of a mixture of uniform laws on centred spheres is a mixture of the functions `Ω_d(r ·)`,
and the mean of the characteristic function of a finite measure `μ` over the sphere of radius `|r|`
is `∫ Ω_d(r ‖ω‖) dμ(ω)`.

## Main definitions

* `TauCeti.sphereCharFun d t`: the function `Ω_d(t)`.

## Main results

* `TauCeti.ofReal_sphereCharFun`, `TauCeti.besselZonal_ofReal`: the relation to the zonal Bessel
  function, `Ω_d(s, t) = Ω_d(s t)` for real `s` and `t`.
* `TauCeti.sphereCharFun_apply_zero`, `TauCeti.sphereCharFun_zero`, `TauCeti.sphereCharFun_one`,
  `TauCeti.ofReal_sphereCharFun_two`, `TauCeti.sphereCharFun_three`: `Ω_d(0) = 1` for `d ≥ 1`,
  `Ω_0 = 0`, `Ω_1 = cos`, `Ω_2 = J₀`, `Ω_3 = sinc`.
* `TauCeti.sphereCharFun_neg`, `TauCeti.sphereCharFun_abs`, `TauCeti.abs_sphereCharFun_le_one`,
  `TauCeti.contDiff_sphereCharFun`, `TauCeti.continuous_sphereCharFun`: `Ω_d` is even, bounded by
  `1` and real analytic.
* `TauCeti.charFun_map_coe_uniformSphereMeasure`: `Ω_d(‖x‖)` is the characteristic function of the
  uniform law on the unit sphere.
* `TauCeti.charFun_map_smul_prod_uniformSphereMeasure`: the characteristic function of a mixture of
  centred spheres.
* `TauCeti.integral_charFun_smul_uniformSphereMeasure`: the spherical means of a characteristic
  function.

## References

* A. E. Gelfand, P. J. Diggle, M. Fuentes and P. Guttorp (eds.), *Handbook of Spatial Statistics*,
  CRC Press, 2010, (2.10), p. 21.
* M. L. Stein, *Interpolation of Spatial Data*, Springer, 1999, (26), p. 43.
-/

public section

noncomputable section

open Complex MeasureTheory Metric
open TauCeti.Probability (uniformSphereMeasure)
open scoped ContDiff InnerProductSpace

namespace TauCeti

/-- The characteristic function `Ω_d(t)` of the uniform law on the unit sphere of `ℝ^d`, `d ≥ 1`,
at a vector of norm `|t|`: the real part of the zonal Bessel function `Ω_d(1, t)`, which is real.
For `d = 0` it is `0`. -/
def sphereCharFun (d : ℕ) (t : ℝ) : ℝ :=
  (besselZonal d 1 t).re

/-- The defining formula `Ω_d(t) = Re Ω_d(1, t)`. -/
theorem sphereCharFun_def (d : ℕ) (t : ℝ) : sphereCharFun d t = (besselZonal d 1 t).re := by
  rw [sphereCharFun]

/-- The zonal Bessel function `Ω_d(1, t)` is real, and equal to `Ω_d(t)`. -/
theorem ofReal_sphereCharFun (d : ℕ) (t : ℝ) : (sphereCharFun d t : ℂ) = besselZonal d 1 t := by
  refine Complex.ext (by rw [ofReal_re, sphereCharFun_def]) ?_
  have hG : Gamma ((d : ℂ) / 2) = (Real.Gamma ((d : ℝ) / 2) : ℂ) := by
    simpa using Gamma_ofReal ((d : ℝ) / 2)
  have hF := regularizedHGFun_zero_singleton_ofReal_im ((d : ℝ) / 2) (-t ^ 2 / 4)
  push_cast at hF
  rw [ofReal_im, besselZonal_eq_gamma_mul_regularizedHGFun, one_mul, hG, im_ofReal_mul, hF,
    mul_zero]

/-- At real arguments the zonal Bessel function is `Ω_d(s, t) = Ω_d(s t)`. -/
theorem besselZonal_ofReal (d : ℕ) (s t : ℝ) : besselZonal d s t = sphereCharFun d (s * t) := by
  rw [ofReal_sphereCharFun, besselZonal_mul_right, one_mul]

/-- `Ω_d(0) = 1` for `d ≥ 1`. -/
@[simp]
theorem sphereCharFun_apply_zero {d : ℕ} (hd : 1 ≤ d) : sphereCharFun d 0 = 1 := by
  simp [sphereCharFun_def, hd]

/-- `Ω_0 = 0`, since the unit sphere of `ℝ^0` is empty. -/
@[simp]
theorem sphereCharFun_zero (t : ℝ) : sphereCharFun 0 t = 0 := by
  simp [sphereCharFun_def]

/-- `Ω_1 = cos`. -/
@[simp]
theorem sphereCharFun_one (t : ℝ) : sphereCharFun 1 t = Real.cos t := by
  simp [sphereCharFun_def, ← ofReal_cos]

/-- `Ω_2 = J₀`. -/
theorem ofReal_sphereCharFun_two (t : ℝ) : (sphereCharFun 2 t : ℂ) = besselJ 0 t := by
  have h := cpow_mul_besselJNormalized 0 t
  rw [cpow_zero, zero_add, Gamma_one, one_mul, one_mul] at h
  rw [ofReal_sphereCharFun, ← h, ← besselJNormalized_natCast_div_two_sub_one]
  simp

/-- `Ω_3 = sinc`: `Ω_3(t) = sin t / t` for `t ≠ 0`, and `Ω_3(0) = 1`. -/
theorem sphereCharFun_three (t : ℝ) : sphereCharFun 3 t = Real.sinc t := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have h := besselJNormalized_natCast_div_two_sub_one 3 1 t
  rw [one_mul, show ((3 : ℕ) / 2 - 1 : ℂ) = 2⁻¹ by norm_num,
    besselJNormalized_one_half (ofReal_ne_zero.2 ht), ← ofReal_sphereCharFun] at h
  rw [Real.sinc_of_ne_zero ht]
  exact_mod_cast h.symm

/-- `Ω_d` is even. -/
@[simp]
theorem sphereCharFun_neg (d : ℕ) (t : ℝ) : sphereCharFun d (-t) = sphereCharFun d t := by
  simp [sphereCharFun_def]

/-- `Ω_d(|t|) = Ω_d(t)`. -/
@[simp]
theorem sphereCharFun_abs (d : ℕ) (t : ℝ) : sphereCharFun d |t| = sphereCharFun d t := by
  simp [sphereCharFun_def]

/-- `|Ω_d| ≤ 1`. -/
theorem abs_sphereCharFun_le_one (d : ℕ) (t : ℝ) : |sphereCharFun d t| ≤ 1 := by
  rw [← Real.norm_eq_abs, ← norm_real, ofReal_sphereCharFun]
  exact norm_besselZonal_le_one d one_im t

/-- `Ω_d` is real analytic. -/
theorem contDiff_sphereCharFun (d : ℕ) : ContDiff ℝ ω (sphereCharFun d) := by
  rw [funext (sphereCharFun_def d)]
  exact reCLM.contDiff.comp (contDiff_besselZonal d 1)

/-- `Ω_d` is continuous. -/
@[continuity, fun_prop]
theorem continuous_sphereCharFun (d : ℕ) : Continuous (sphereCharFun d) :=
  (contDiff_sphereCharFun d).continuous

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The mean of `e^{i r ⟪v, ξ⟫}` over the unit sphere is `Ω_n(r ‖v‖)`, `n = dim E`. -/
theorem integral_cexp_inner_smul_uniformSphereMeasure (r : ℝ) (v : E) :
    ∫ ξ : sphere (0 : E) 1, cexp (⟪v, r • (ξ : E)⟫_ℝ * I) ∂uniformSphereMeasure E =
      sphereCharFun (Module.finrank ℝ E) (r * ‖v‖) := by
  rw [← besselZonal_ofReal, besselZonal_finrank_eq_integral_uniformSphereMeasure]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only [real_inner_smul_right, ofReal_mul]
  ring_nf

/-- `Ω_n(‖x‖)`, `n = dim E`, is the characteristic function of the uniform law on the unit sphere
of `E`. -/
theorem charFun_map_coe_uniformSphereMeasure (x : E) :
    charFun ((uniformSphereMeasure E).map ((↑) : sphere (0 : E) 1 → E)) x =
      sphereCharFun (Module.finrank ℝ E) ‖x‖ := by
  simpa [ofReal_sphereCharFun] using charFun_map_smul_uniformSphereMeasure 1 x

/-- **The characteristic function of a mixture of centred spheres**: if `ξ` is uniform on the unit
sphere of `E`, `n = dim E`, and `r` is distributed by the finite measure `ν`, then `r • ξ` has
the characteristic function `x ↦ ∫ Ω_n(r ‖x‖) dν(r)`. -/
theorem charFun_map_smul_prod_uniformSphereMeasure (ν : Measure ℝ) [IsFiniteMeasure ν] (x : E) :
    charFun (((uniformSphereMeasure E).prod ν).map fun z ↦ z.2 • (z.1 : E)) x =
      (∫ r, sphereCharFun (Module.finrank ℝ E) (r * ‖x‖) ∂ν : ℝ) := by
  have hint : Integrable (fun z : sphere (0 : E) 1 × ℝ ↦ cexp (⟪z.2 • (z.1 : E), x⟫_ℝ * I))
      ((uniformSphereMeasure E).prod ν) :=
    .of_bound (by fun_prop) 1 (.of_forall fun z ↦ (norm_exp_ofReal_mul_I _).le)
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), integral_prod_symm _ hint,
    ← integral_complex_ofReal]
  simp only [real_inner_comm x, integral_cexp_inner_smul_uniformSphereMeasure]

/-- **Spherical means of a characteristic function**: the mean of `charFun μ` over the sphere of
radius `|r|` is `∫ Ω_n(r ‖v‖) dμ(v)`, `n = dim E`, for a finite measure `μ` on `E`. -/
theorem integral_charFun_smul_uniformSphereMeasure (μ : Measure E) [IsFiniteMeasure μ] (r : ℝ) :
    ∫ ξ : sphere (0 : E) 1, charFun μ (r • (ξ : E)) ∂uniformSphereMeasure E =
      (∫ v, sphereCharFun (Module.finrank ℝ E) (r * ‖v‖) ∂μ : ℝ) := by
  have hint : Integrable (Function.uncurry fun (ξ : sphere (0 : E) 1) (v : E) ↦
      cexp (⟪v, r • (ξ : E)⟫_ℝ * I)) ((uniformSphereMeasure E).prod μ) :=
    .of_bound (by fun_prop) 1 (.of_forall fun z ↦ (norm_exp_ofReal_mul_I _).le)
  simp only [charFun_apply]
  rw [integral_integral_swap hint, ← integral_complex_ofReal]
  simp only [integral_cexp_inner_smul_uniformSphereMeasure]

end Sphere

end TauCeti
