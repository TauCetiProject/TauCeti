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

/-- An entire function with square-integrable real trace is the Paley–Wiener transform of an
`L²(-t,t)` density whenever its `L²` Fourier transform vanishes outside the frequency band. -/
theorem exists_paleyWienerFunction_of_ae_fourier_support {t : ℝ}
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
  let φ : ℝ → ℂ := fun s ↦ ((2 * π)⁻¹ : ℝ) • g ((2 * π)⁻¹ * s)
  have hφ : MemLp φ 2 (volume.restrict (Ioc (-t) t)) :=
    ((Lp.memLp g).memLp_scaled_density_and_ae_zero Real.two_pi_pos hs).1.restrict _
  have he (x : ℝ) : 𝓕⁻ (fun ξ ↦ g ξ) x = paleyWienerFunction t φ x :=
    fourierInv_eq_paleyWienerFunction hs x
  refine ⟨φ, hφ, (differentiable_paleyWienerFunction t φ).eq_of_ofReal_eq hF ?_⟩
  have ha : (fun x : ℝ ↦ paleyWienerFunction t φ x) =ᵐ[volume] fun x : ℝ ↦ F x := by
    filter_upwards [hg, hL.coeFn_toLp] with x hx hfx
    exact (he x).symm.trans (hx.symm.trans hfx)
  have hd := (differentiable_paleyWienerFunction t φ).continuous.comp continuous_ofReal
  exact congrFun (Measure.eq_of_ae_eq ha hd (hF.continuous.comp continuous_ofReal))

end TauCeti
