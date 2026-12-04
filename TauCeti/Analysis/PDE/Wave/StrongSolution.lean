/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.WeakSolution
import TauCeti.Analysis.Calculus.IntervalIntegral.ParametricPrimitive
import TauCeti.Analysis.Distribution.TemperedDistribution.Integral
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Duhamel's formula is a strong solution of the forced wave equation

On a finite-dimensional real inner product space `E`, let `D = √(-Δ)` and let

`u(t) = cos (tD) f + D⁻¹ sin (tD) g + ∫₀ᵗ D⁻¹ sin ((t - s)D) G(s) ds`

be Duhamel's formula (`TauCeti.waveDuhamelSolution`) for the Cauchy problem

`∂ₜ²u - Δu = G`, `u(0) = f`, `∂ₜu(0) = g`

on `L²(E, F)`. For continuous forcing it is a weak solution
(`TauCeti.hasDerivAt_deriv_inner_waveDuhamelSolution`), and every strong solution is given by it
(`TauCeti.IsWaveSolutionOn.eq_waveDuhamelSolution`). This file proves that it is a strong solution
(`TauCeti.IsWaveSolutionOn`) when the data and the forcing lie in the domain of the Laplacian:
`Δf = h₁` and `Δg = h₂` with `h₁, h₂ ∈ L²`, and `G` continuous with `ΔG(s) = H(s)` for a continuous
`H : ℝ → L²`, that is `G ∈ C(ℝ; H²)` (`TauCeti.isWaveSolutionOn_waveDuhamelSolution`). Then `u` is
twice differentiable in `L²`, with

`∂ₜu(t) = D⁻¹ sin (tD) h₁ + cos (tD) g + ∫₀ᵗ cos ((t - s)D) G(s) ds`,
`∂ₜ²u(t) = cos (tD) h₁ + D⁻¹ sin (tD) h₂ + G(t) + ∫₀ᵗ D⁻¹ sin ((t - s)D) H(s) ds`,

and `Δu(t) = ∂ₜ²u(t) - G(t)` at every time. Together with the uniqueness of strong solutions, the
strong solution of the forced problem with such data exists and is Duhamel's formula.

## The argument

The Duhamel integral `t ↦ ∫₀ᵗ D⁻¹ sin ((t - s)D) G(s) ds` is differentiated by the Leibniz rule
with a variable upper limit (`intervalIntegral.hasDerivAt_parametric_primitive_comp`): its
integrand is jointly continuous in `(t, s)` and differentiable in `t`, with jointly continuous
derivative `cos ((t - s)D) G(s)` (`TauCeti.hasDerivAt_waveSinPropagator_apply`), and its value on
the diagonal `D⁻¹ sin (0D) G(t)` vanishes
(`TauCeti.hasDerivAt_integral_waveSinPropagator_sub`). The velocity integral is differentiated in
the same way, with derivative `D⁻¹ sin ((t - s)D) H(s)` of `cos ((t - s)D) G(s)`
(`TauCeti.hasDerivAt_waveCosPropagator_apply`), which needs `ΔG(s) ∈ L²`, and value `G(t)` on the
diagonal (`TauCeti.hasDerivAt_integral_waveCosPropagator_sub`). The propagators commute with `Δ`,
and so does the integral (`MeasureTheory.Lp.laplacian_toTemperedDistribution_intervalIntegral`),
so `Δ ∫₀ᵗ D⁻¹ sin ((t - s)D) G(s) ds = ∫₀ᵗ D⁻¹ sin ((t - s)D) H(s) ds`
(`TauCeti.laplacian_integral_waveSinPropagator_sub`).

## References

* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Springer, 1983, Section 4.2, Corollary 2.5 (the mild solution is a classical solution for
  forcing continuous into the domain of the generator).
* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Section 2.3 (Duhamel's formula).
-/

public section

noncomputable section

open scoped Interval SchwartzMap Laplacian
open MeasureTheory

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {G H : ℝ → Lp F 2 (volume : Measure E)}

/-- **The time derivative of the Duhamel integral.** For continuous `G : ℝ → L²`, the map
`t ↦ ∫₀ᵗ D⁻¹ sin ((t - s)D) G(s) ds` has derivative `∫₀ᵗ cos ((t - s)D) G(s) ds` in `L²`. -/
theorem hasDerivAt_integral_waveSinPropagator_sub (hG : Continuous G) (t : ℝ) :
    HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, waveSinPropagator F (t - s) (G s))
      (∫ s in (0 : ℝ)..t, waveCosPropagator F (t - s) (G s)) t := by
  have h := intervalIntegral.hasDerivAt_parametric_primitive_comp
    (f := fun x s ↦ waveSinPropagator F (x - s) (G s))
    (f' := fun x s ↦ waveCosPropagator F (x - s) (G s)) (c := id) (x₀ := t) 0
    (continuous_waveSinPropagator_uncurry.comp
      ((continuous_fst.sub continuous_snd).prodMk (hG.comp continuous_snd)))
    (fun x s ↦ by
      simpa [Function.comp_def] using (hasDerivAt_waveSinPropagator_apply (G s) (x - s)).scomp x
        ((hasDerivAt_id x).sub_const s))
    (continuous_waveCosPropagator_uncurry.comp
      ((continuous_fst.sub continuous_snd).prodMk (hG.comp continuous_snd)))
    (hasDerivAt_id t)
  simpa using h

/-- **The time derivative of the velocity integral.** For continuous `G, H : ℝ → L²` with
`Δ G(s) = H(s)` at every time, the map `t ↦ ∫₀ᵗ cos ((t - s)D) G(s) ds` has derivative
`G(t) + ∫₀ᵗ D⁻¹ sin ((t - s)D) H(s) ds` in `L²`. -/
theorem hasDerivAt_integral_waveCosPropagator_sub (hG : Continuous G) (hH : Continuous H)
    (hGH : ∀ s, Δ (G s : 𝓢'(E, F)) = (H s : 𝓢'(E, F))) (t : ℝ) :
    HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, waveCosPropagator F (t - s) (G s))
      (G t + ∫ s in (0 : ℝ)..t, waveSinPropagator F (t - s) (H s)) t := by
  have h := intervalIntegral.hasDerivAt_parametric_primitive_comp
    (f := fun x s ↦ waveCosPropagator F (x - s) (G s))
    (f' := fun x s ↦ waveSinPropagator F (x - s) (H s)) (c := id) (x₀ := t) 0
    (continuous_waveCosPropagator_uncurry.comp
      ((continuous_fst.sub continuous_snd).prodMk (hG.comp continuous_snd)))
    (fun x s ↦ by
      simpa [Function.comp_def] using
        (hasDerivAt_waveCosPropagator_apply (hGH s) (x - s)).scomp x
        ((hasDerivAt_id x).sub_const s))
    (continuous_waveSinPropagator_uncurry.comp
      ((continuous_fst.sub continuous_snd).prodMk (hH.comp continuous_snd)))
    (hasDerivAt_id t)
  simpa using h

/-- **The Laplacian of the Duhamel integral.** If `G` and `H` are integrable between `0` and `t`
and `Δ G(s) = H(s)` for almost every `s` between them, then
`Δ ∫₀ᵗ D⁻¹ sin ((t - s)D) G(s) ds = ∫₀ᵗ D⁻¹ sin ((t - s)D) H(s) ds`. -/
theorem laplacian_integral_waveSinPropagator_sub {t : ℝ} (hG : IntervalIntegrable G volume 0 t)
    (hH : IntervalIntegrable H volume 0 t)
    (hGH : ∀ᵐ s, s ∈ Ι 0 t → Δ (G s : 𝓢'(E, F)) = (H s : 𝓢'(E, F))) :
    Δ ((∫ s in (0 : ℝ)..t, waveSinPropagator F (t - s) (G s) : Lp F 2 (volume : Measure E)) :
      𝓢'(E, F)) =
      ((∫ s in (0 : ℝ)..t, waveSinPropagator F (t - s) (H s) : Lp F 2 (volume : Measure E)) :
        𝓢'(E, F)) :=
  Lp.laplacian_toTemperedDistribution_intervalIntegral hG.waveSinPropagator_sub_apply
    hH.waveSinPropagator_sub_apply (hGH.mono fun _ hs hst ↦ laplacian_waveSinPropagator_apply
      (hs hst) _)

/-- **Duhamel's formula is a strong solution.** Let `Δf = h₁` and `Δg = h₂` with `h₁, h₂ ∈ L²`,
and let `G : ℝ → L²` be continuous with `Δ G(s) = H(s)` at every time for a continuous
`H : ℝ → L²`. Then `u = TauCeti.waveDuhamelSolution F f g G` is a strong solution of
`∂ₜ²u - Δu = G` on every set of times, with velocity
`D⁻¹ sin (tD) h₁ + cos (tD) g + ∫₀ᵗ cos ((t - s)D) G(s) ds` and acceleration
`cos (tD) h₁ + D⁻¹ sin (tD) h₂ + G(t) + ∫₀ᵗ D⁻¹ sin ((t - s)D) H(s) ds`. At `t = 0` the velocity
is `g`, and `u(0) = f` (`TauCeti.waveDuhamelSolution_zero`). -/
theorem isWaveSolutionOn_waveDuhamelSolution {f g h₁ h₂ : Lp F 2 (volume : Measure E)}
    (hf : Δ (f : 𝓢'(E, F)) = (h₁ : 𝓢'(E, F))) (hg : Δ (g : 𝓢'(E, F)) = (h₂ : 𝓢'(E, F)))
    (hG : Continuous G) (hH : Continuous H)
    (hGH : ∀ s, Δ (G s : 𝓢'(E, F)) = (H s : 𝓢'(E, F))) (s : Set ℝ) :
    IsWaveSolutionOn (waveDuhamelSolution F f g G)
      (fun t ↦ waveSinPropagator F t h₁ + waveCosPropagator F t g +
        ∫ τ in (0 : ℝ)..t, waveCosPropagator F (t - τ) (G τ))
      (fun t ↦ waveCosPropagator F t h₁ + waveSinPropagator F t h₂ + G t +
        ∫ τ in (0 : ℝ)..t, waveSinPropagator F (t - τ) (H τ)) G s where
  hasDerivWithinAt t _ := by
    rw [funext (waveDuhamelSolution_def f g G)]
    exact ((hasDerivAt_waveCosPropagator_apply hf t).add (hasDerivAt_waveSinPropagator_apply g t)
      |>.add (hasDerivAt_integral_waveSinPropagator_sub hG t)).hasDerivWithinAt
  hasDerivWithinAt_deriv t _ := by
    have h := ((hasDerivAt_waveSinPropagator_apply h₁ t).add
      (hasDerivAt_waveCosPropagator_apply hg t)).add
        (hasDerivAt_integral_waveCosPropagator_sub hG hH hGH t)
    rw [← add_assoc] at h
    exact h.hasDerivWithinAt
  laplacian_eq t _ := by
    have hsub : waveCosPropagator F t h₁ + waveSinPropagator F t h₂ + G t +
        (∫ τ in (0 : ℝ)..t, waveSinPropagator F (t - τ) (H τ)) - G t =
        waveCosPropagator F t h₁ + waveSinPropagator F t h₂ +
          ∫ τ in (0 : ℝ)..t, waveSinPropagator F (t - τ) (H τ) := by
      abel
    rw [hsub, waveDuhamelSolution_def]
    simp only [Lp.toTemperedDistribution_add, ← TemperedDistribution.laplacianCLM_apply, map_add]
    simp only [TemperedDistribution.laplacianCLM_apply, laplacian_waveCosPropagator_apply hf,
      laplacian_waveSinPropagator_apply hg,
      laplacian_integral_waveSinPropagator_sub (hG.intervalIntegrable 0 t)
        (hH.intervalIntegrable 0 t) (ae_of_all _ fun τ _ ↦ hGH τ)]

end TauCeti
