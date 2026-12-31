/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robby Sneiderman, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinInversion
import TauCeti.Analysis.MellinTransform.Basic

/-!
# Truncated Mellin inversion as truncated Fourier inversion

For `x > 0`, the symmetric truncation at height `T` of Mathlib's Mellin inversion integral,
`(1 / 2π) ∫_{-T}^{T} x^{-(σ + iy)} • 𝓜f(σ + iy) dy`, is `x^{-σ}` times the truncation at height
`T / 2π` of the inverse Fourier integral of `h(u) = e^{-σu} f(e^{-u})` at `u = -log x`. This is
the Mellin-to-Fourier step in the proof of pointwise convergence of truncated Mellin inversion:
any convergence theorem for truncated Fourier inversion at `-log x` transfers to the Mellin
truncations at `x`. The identity holds for every `f` and `T`, with no integrability assumption,
because Mathlib's `mellin_eq_fourier` does.

In logarithmic coordinates the inverse Mellin integrand of `f` at `x` is also the inverse two-sided
Laplace integrand of `u ↦ f(e^{-u})` at `-log x`, so pointwise Laplace inversion transfers in the
same way. The local hypotheses transfer because `v ↦ x e^v` maps small intervals around `0` into
any given interval around `x`.

## Main results

* `TauCeti.intervalIntegral_cpow_smul_mellin_eq`: the truncated Mellin inversion integral as a
  truncated inverse Fourier integral.
* `TauCeti.cpow_neg_smul_mellin_eq`: the inverse Mellin integrand as an inverse Laplace integrand.
* `TauCeti.exists_pos_mapsTo_mul_exp_Icc`: the logarithmic window around `x`.
* `TauCeti.inv_two_pi_smul_intervalIntegral_cpow_smul_eq`: the truncated inverse Mellin integral of
  an arbitrary function `G` on the line, not assumed to be a Mellin transform, as a Fourier
  integral of a truncation of `G`, evaluated at `log x`.

## References

Adapted from Robby Sneiderman's bilateral Laplace inversion in the Prime Number Theorem and more
project, `PrimeNumberTheoremAnd/LaplaceInversion.lean`
(<https://github.com/AlexKontorovich/PrimeNumberTheoremAnd>, revision `19a7a38`), which proves
the Laplace and multiplicative forms by the same reduction to Fourier inversion.
-/

public section

open Complex MeasureTheory Real Set
open scoped FourierTransform

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace TauCeti

/-- The truncated Mellin inversion integral of `f` on the line `Re s = σ` at `x > 0` is `x^{-σ}`
times the truncated inverse Fourier integral of `u ↦ e^{-σu} f(e^{-u})` at `-log x`, the height
being divided by `2π`. -/
theorem intervalIntegral_cpow_smul_mellin_eq (f : ℝ → E) (σ : ℝ) {x : ℝ} (hx : 0 < x) (T : ℝ) :
    (1 / (2 * π)) • ∫ y in -T..T, (x : ℂ) ^ (-(σ + y * I)) • mellin f (σ + y * I) =
      (x : ℂ) ^ (-σ : ℂ) • ∫ t in -(T / (2 * π))..T / (2 * π),
        𝐞 (t * -Real.log x) • 𝓕 (fun u : ℝ ↦ Real.exp (-σ * u) • f (Real.exp (-u))) t := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  -- each integrand is `x^{-σ}` times the Fourier integrand evaluated at `y / 2π`
  have hint (y : ℝ) : (x : ℂ) ^ (-(σ + y * I)) • mellin f (σ + y * I) =
      (x : ℂ) ^ (-σ : ℂ) • (𝐞 (y / (2 * π) * -Real.log x) •
        𝓕 (fun u : ℝ ↦ Real.exp (-σ * u) • f (Real.exp (-u))) (y / (2 * π))) := by
    rw [mellin_eq_fourier, Circle.smul_def, fourierChar_apply, neg_add, cpow_add _ _ hx0,
      mul_smul]
    have hre : ((σ : ℂ) + y * I).re = σ := by simp
    have him : ((σ : ℂ) + y * I).im = y := by simp
    rw [hre, him]
    congr 2
    rw [cpow_def_of_ne_zero hx0, ← ofReal_log hx.le]
    congr 1
    push_cast
    field_simp
  simp_rw [hint, intervalIntegral.integral_smul]
  rw [smul_comm, one_div, intervalIntegral.inv_smul_integral_comp_div
    (f := fun t ↦ 𝐞 (t * -Real.log x) • 𝓕 (fun u : ℝ ↦ Real.exp (-σ * u) • f (Real.exp (-u))) t),
    neg_div]

/-- The inverse Mellin integrand of `f` at `x > 0` is the inverse two-sided Laplace integrand of
`u ↦ f(e^{-u})` at `-log x`. -/
theorem cpow_neg_smul_mellin_eq (f : ℝ → E) {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (x : ℂ) ^ (-s) • mellin f s =
      cexp (s * (-Real.log x : ℝ)) • ∫ u : ℝ, cexp (-s * u) • f (Real.exp (-u)) := by
  rw [mellin_eq_integral_exp_smul, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),
    ← ofReal_log hx.le]
  congr 2
  push_cast
  ring

/-- For `δ > 0`, the map `v ↦ x e^v` sends some interval `[-δ', δ']` into the given interval
`[x - δ, x + δ]`. -/
theorem exists_pos_mapsTo_mul_exp_Icc (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ' > 0, MapsTo (fun v ↦ x * Real.exp v) (Icc (-δ') δ') (Icc (x - δ) (x + δ)) := by
  have h : (fun v ↦ x * Real.exp v) ⁻¹' Icc (x - δ) (x + δ) ∈ nhds 0 :=
    (by fun_prop : Continuous fun v ↦ x * Real.exp v).continuousAt.preimage_mem_nhds
      (by simpa using Icc_mem_nhds (sub_lt_self x hδ) (lt_add_of_pos_right x hδ))
  obtain ⟨δ', hδ', hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h
  exact ⟨δ', hδ', mapsTo_iff_subset_preimage.2 (by simpa [Real.closedBall_eq_Icc] using hsub)⟩

/-- The truncated inverse Mellin integral in logarithmic coordinates: for `x > 0` it is
`x ^ (-c)` times the Fourier integral, at `log x`, of `y ↦ G(2π y)` truncated to
`-T < 2π y ≤ T`. -/
theorem inv_two_pi_smul_intervalIntegral_cpow_smul_eq (G : ℝ → E) (c : ℝ) {T x : ℝ}
    (hT : 0 ≤ T) (hx : 0 < x) :
    (2 * π)⁻¹ • ∫ τ in -T..T, (x : ℂ) ^ (-(c + τ * I)) • G τ =
      x ^ (-c) • 𝓕 (((2 * π * ·) ⁻¹' Ioc (-T) T).indicator fun y : ℝ ↦ G (2 * π * y))
        (Real.log x) := by
  have h := mellinInv_eq_fourierInv c (fun z ↦ (Ioc (-T) T).indicator G z.im) hx
  have him (y : ℝ) : ((c : ℂ) + y * I).im = y := by simp
  have him' (y : ℝ) : ((c : ℂ) + 2 * π * y * I).im = 2 * π * y := by
    simpa only [ofReal_mul, ofReal_ofNat] using him (2 * π * y)
  simp only [mellinInv, him, him', one_div, Real.fourierInv_eq_fourier_neg, neg_neg] at h
  have hind : (fun y : ℝ ↦ (Ioc (-T) T).indicator G (2 * π * y)) =
      ((2 * π * ·) ⁻¹' Ioc (-T) T).indicator fun y : ℝ ↦ G (2 * π * y) :=
    funext fun y ↦ (indicator_comp_right (2 * π * · : ℝ → ℝ) (g := G)).symm
  simp only [hind, ← indicator_smul_apply (Ioc (-T) T) (fun y : ℝ ↦ (x : ℂ) ^ (-(c + y * I))) G]
    at h
  rw [MeasureTheory.integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self hT)] at h
  rw [h, ← Complex.coe_smul, Complex.ofReal_cpow hx.le, ofReal_neg]

end TauCeti
