/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FundamentalSolution.FourierMultiplier
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Potential
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Second derivatives of the planar Newtonian potential as Riesz transforms

For `φ : ℂ → F` smooth with compact support, the planar Newtonian potential
`u = G ⋆ φ`, `G z = -(2π)⁻¹ log ‖z‖` (`TauCeti.planarNewtonianKernel`), solves `-Δu = φ`. This file
shows that its second derivatives are compositions of Riesz transforms of `φ`:

`D²u(v, w) = R_v R_w φ` almost everywhere
(`TauCeti.coeFn_rieszTransform_rieszTransform_toLp_planarNewtonianKernel`).

This is the planar case of the identity `∂ᵢ∂ⱼ(Φ ⋆ φ) = RᵢRⱼ φ` for the fundamental solution `Φ` of
`-Δ`; for `n = 1` and `n ≥ 3` it is
`TauCeti.coeFn_rieszTransform_rieszTransform_toLp_newtonianKernel`. On the Fourier side both
sides have symbol `-⟪ξ, v⟫ ⟪ξ, w⟫ / ‖ξ‖²` times that of `φ`, but in the plane the potential does
not decay: it grows like `G z • ∫ φ`
(`TauCeti.tendsto_planarNewtonianKernel_convolution_sub_cocompact`). The identity holds because
this growth is slow enough for
`TauCeti.coeFn_rieszTransform_rieszTransform_toLp_of_laplacian_eq_neg`, which asks in dimension two
for `u z / ‖z‖ → 0` and `Du z → 0` at infinity:

* `‖u z‖ ≤ ‖u z - G z • ∫ φ‖ + (2π)⁻¹ |log ‖z‖| ‖∫ φ‖`, and `log ‖z‖ / ‖z‖ → 0`;
* `Du = G ⋆ Dφ`, and `Dφ` has integral zero, so `Du z = (G ⋆ Dφ) z - G z • ∫ Dφ → 0`
  (`TauCeti.tendsto_fderiv_planarNewtonianKernel_convolution_cocompact`).

The identity holds on every two-dimensional real inner product space `E`, such as
`EuclideanSpace ℝ (Fin 2)`, and not only on `ℂ`. For a linear isometry `e : E ≃ ℂ` the Newtonian
potential on `E` is `u = (G ∘ e) ⋆ φ`, with kernel `(G ∘ e) x = -(2π)⁻¹ log ‖x‖`; it is the planar
potential of `φ ∘ e⁻¹` read in the coordinates `e`
(`TauCeti.planarNewtonianKernel_comp_convolution`), so it has the same growth at infinity, and
`D²u(v, w) = R_v R_w φ` on `E`
(`TauCeti.coeFn_rieszTransform_rieszTransform_toLp_planarNewtonianKernel_comp`). In the form
`T_{m_{v,w}} φ = -D²u(v, w)` for the Hessian multiplier with symbol `⟪ξ, v⟫ ⟪ξ, w⟫ / ‖ξ‖²` this is
`TauCeti.coeFn_fourierMultiplierCLM_hessianSymbolLp_toLp_planarNewtonianKernel_comp`.

## Main declarations

* `TauCeti.coeFn_rieszTransform_rieszTransform_toLp_planarNewtonianKernel_comp`:
  `D²((G ∘ e) ⋆ φ)(v, w) = R_v R_w φ` on a two-dimensional space `E`, for a linear isometry
  `e : E ≃ ℂ`.
* `TauCeti.coeFn_fourierMultiplierCLM_hessianSymbolLp_toLp_planarNewtonianKernel_comp`:
  `T_{m_{v,w}} φ = -D²((G ∘ e) ⋆ φ)(v, w)`.
* `TauCeti.coeFn_rieszTransform_rieszTransform_toLp_planarNewtonianKernel`:
  `D²(G ⋆ φ)(v, w) = R_v R_w φ` on `ℂ`.

## References

* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter III,
  §1.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 9.4.
-/

public section

noncomputable section

namespace TauCeti

open ContinuousLinearMap Filter MeasureTheory Module Topology
open scoped Convolution ContDiff Laplacian

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {φ : ℂ → F}

/-- The planar Newtonian potential grows sublinearly: `‖G ⋆ φ‖ / ‖z‖ → 0` at infinity, because
it differs from `G z • ∫ φ` by a function tending to zero and `log ‖z‖ / ‖z‖ → 0`. -/
private theorem tendsto_rpow_mul_norm_planarNewtonianKernel_convolution
    (hc : HasCompactSupport φ) :
    Tendsto (fun z => ‖z‖ ^ ((finrank ℝ ℂ : ℝ) / 2 - 2) * ‖(planarNewtonianKernel ⋆ φ) z‖)
      (cocompact ℂ) (𝓝 0) := by
  have hexp : ((finrank ℝ ℂ : ℕ) : ℝ) / 2 - 2 = -1 := by
    rw [Complex.finrank_real_complex]
    norm_num
  rw [hexp]
  set u := planarNewtonianKernel ⋆ φ
  set M := ‖∫ w, φ w‖
  have hinv : Tendsto (fun z : ℂ => ‖z‖⁻¹) (cocompact ℂ) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop
  have hlog : Tendsto (fun z : ℂ => |Real.log ‖z‖ / ‖z‖|) (cocompact ℂ) (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_norm_cocompact_atTop (E := ℂ))
    simpa [Function.comp_def] using h.abs
  have hlim := (hinv.mul (tendsto_planarNewtonianKernel_convolution_sub_cocompact hc).norm).add
    ((hlog.const_mul (2 * Real.pi)⁻¹).mul_const M)
  simp only [norm_zero, mul_zero, zero_mul, add_zero] at hlim
  refine squeeze_zero (fun z => by positivity) (fun z => ?_) hlim
  rw [Real.rpow_neg_one]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  calc ‖z‖⁻¹ * ‖u z‖
      ≤ ‖z‖⁻¹ * (‖u z - planarNewtonianKernel z • ∫ w, φ w‖ +
          ‖planarNewtonianKernel z • ∫ w, φ w‖) :=
        mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _ _) (by positivity)
    _ = ‖z‖⁻¹ * ‖u z - planarNewtonianKernel z • ∫ w, φ w‖ +
          (2 * Real.pi)⁻¹ * |Real.log ‖z‖ / ‖z‖| * M := by
        rw [norm_smul, norm_planarNewtonianKernel, abs_div, abs_of_pos hz0]
        ring

/-! ### In the coordinates of a linear isometry -/

section LinearIsometryEquiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (e : E ≃ₗᵢ[ℝ] ℂ) {g : E → F}

/-- On a two-dimensional space identified with `ℂ` by `e`, the potential `(G ∘ e) ⋆ g` grows
sublinearly, since it is the planar potential of `g ∘ e⁻¹` read in the coordinates `e`. -/
private theorem tendsto_rpow_mul_norm_planarNewtonianKernel_comp_convolution
    (hc : HasCompactSupport g) :
    Tendsto (fun x => ‖x‖ ^ ((finrank ℝ E : ℝ) / 2 - 2) * ‖((planarNewtonianKernel ∘ e) ⋆ g) x‖)
      (cocompact E) (𝓝 0) := by
  rw [planarNewtonianKernel_comp_convolution, e.toLinearEquiv.finrank_eq]
  refine ((tendsto_rpow_mul_norm_planarNewtonianKernel_convolution
    (hc.comp_homeomorph e.symm.toHomeomorph)).comp e.toHomeomorph.map_cocompact.le).congr
    fun x => ?_
  simp

/-- On a two-dimensional space identified with `ℂ` by `e`, the derivative of the potential
`(G ∘ e) ⋆ g` tends to zero at infinity. -/
private theorem tendsto_norm_fderiv_planarNewtonianKernel_comp_convolution
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    Tendsto (fun x => ‖x‖ ^ ((finrank ℝ E : ℝ) / 2 - 1) *
        ‖fderiv ℝ ((planarNewtonianKernel ∘ e) ⋆ g) x‖) (cocompact E) (𝓝 0) := by
  have h := ((tendsto_fderiv_planarNewtonianKernel_convolution_cocompact
    (hg.comp e.symm.contDiff) (hc.comp_homeomorph e.symm.toHomeomorph)).norm.comp
      e.toHomeomorph.map_cocompact.le)
  rw [norm_zero] at h
  refine h.congr fun x => ?_
  rw [e.toLinearEquiv.finrank_eq, Complex.finrank_real_complex,
    planarNewtonianKernel_comp_convolution, ← LinearIsometryEquiv.coe_toContinuousLinearEquiv e,
    ContinuousLinearEquiv.comp_right_fderiv]
  norm_num

variable [CompleteSpace F]

/-- **The Hessian multiplier on the planar Newtonian potential.** On a real inner product space
`E` identified with `ℂ` by a linear isometry `e`, such as `EuclideanSpace ℝ (Fin 2)`, let `φ` be
smooth with compact support. The Fourier multiplier `T_{m_{v,w}}` with symbol
`⟪ξ, v⟫ ⟪ξ, w⟫ / ‖ξ‖²` sends `φ` to `-D²u(v, w)` almost everywhere, where `u = (G ∘ e) ⋆ φ` is the
Newtonian potential with kernel `(G ∘ e) x = -(2π)⁻¹ log ‖x‖`, the solution of `-Δu = φ`. -/
theorem coeFn_fourierMultiplierCLM_hessianSymbolLp_toLp_planarNewtonianKernel_comp
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (v w : E) :
    Lp.fourierMultiplierCLM F (hessianSymbolLp v w)
        ((hg.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc).toLp g) =ᵐ[volume]
      fun x => -iteratedFDeriv ℝ 2 ((planarNewtonianKernel ∘ e) ⋆ g) x ![v, w] :=
  coeFn_fourierMultiplierCLM_hessianSymbolLp_toLp_of_laplacian_eq_neg
    (contDiff_planarNewtonianKernel_comp_convolution e hg hc)
    (laplacian_planarNewtonianKernel_comp_convolution e (hg.of_le (by simp)) hc) _ hc
    (tendsto_rpow_mul_norm_planarNewtonianKernel_comp_convolution e hc)
    (tendsto_norm_fderiv_planarNewtonianKernel_comp_convolution e (hg.of_le (by simp)) hc) v w

/-- **Second derivatives of the planar Newtonian potential are Riesz transforms**, on every real
inner product space `E` identified with `ℂ` by a linear isometry `e`, such as
`EuclideanSpace ℝ (Fin 2)`. For `φ` smooth with compact support on `E`, the Newtonian potential
`u = (G ∘ e) ⋆ φ`, with kernel `(G ∘ e) x = -(2π)⁻¹ log ‖x‖`, has second derivatives

`D²u(v, w) = R_v R_w φ`

almost everywhere, where `R_v` is the Riesz transform with symbol `-i ⟪ξ, v⟫ / ‖ξ‖`. -/
theorem coeFn_rieszTransform_rieszTransform_toLp_planarNewtonianKernel_comp
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (v w : E) :
    rieszTransform F v (rieszTransform F w
        ((hg.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc).toLp g)) =ᵐ[volume]
      fun x => iteratedFDeriv ℝ 2 ((planarNewtonianKernel ∘ e) ⋆ g) x ![v, w] :=
  coeFn_rieszTransform_rieszTransform_toLp_of_laplacian_eq_neg
    (contDiff_planarNewtonianKernel_comp_convolution e hg hc)
    (laplacian_planarNewtonianKernel_comp_convolution e (hg.of_le (by simp)) hc) _ hc
    (tendsto_rpow_mul_norm_planarNewtonianKernel_comp_convolution e hc)
    (tendsto_norm_fderiv_planarNewtonianKernel_comp_convolution e (hg.of_le (by simp)) hc) v w

end LinearIsometryEquiv

variable [CompleteSpace F]

/-- **Second derivatives of the planar Newtonian potential are Riesz transforms.** For `φ`
smooth with compact support on `ℂ`, the Newtonian potential `u = G ⋆ φ`, the solution of
`-Δu = φ` with the logarithmic kernel `G z = -(2π)⁻¹ log ‖z‖`, has second derivatives

`D²u(v, w) = R_v R_w φ`

almost everywhere, where `R_v` is the Riesz transform with symbol `-i ⟪ξ, v⟫ / ‖ξ‖`. -/
theorem coeFn_rieszTransform_rieszTransform_toLp_planarNewtonianKernel (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (v w : ℂ) :
    rieszTransform F v (rieszTransform F w
        ((hφ.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc).toLp φ)) =ᵐ[volume]
      fun z => iteratedFDeriv ℝ 2 (planarNewtonianKernel ⋆ φ) z ![v, w] := by
  have h := coeFn_rieszTransform_rieszTransform_toLp_planarNewtonianKernel_comp
    (LinearIsometryEquiv.refl ℝ ℂ) hφ hc v w
  rwa [LinearIsometryEquiv.coe_refl, Function.comp_id] at h

end TauCeti
