/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.HigherPole.Smoothed.Integrable
public import TauCeti.NumberTheory.LSeries.HigherPole.SmoothedModel
import TauCeti.Analysis.Fourier.RiemannLebesgue

/-!
# Delange’s smoothed limit

For a function with a Laplace transform satisfying `PoleBoundary F a k A`, and which is
nonnegative almost everywhere on the positive half-line, `delangeSmoothedLimit` proves that its
`delangeWeight`-weighted squared-sinc smoothing, with exponential weight determined by `a`, is
integrable at every center and converges to `A / k!` as the center tends to infinity, for every
positive bandwidth. This is a smoothed Tauberian conclusion: it recovers the leading pole
coefficient from boundary behavior of the Laplace transform, as used in Delange’s argument.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Topology Real

namespace TauCeti

open HigherPoleTauberian

/-- If the Laplace transform of an almost everywhere nonnegative function satisfies
`PoleBoundary F a k A`, its `delangeWeight`-weighted squared-sinc smoothing at `a` is
integrable at every center and tends to `A / k!` at infinity for every positive bandwidth.
See Delange, *Généralisation du théorème de Ikehara* (1954), §3.3.5. -/
theorem delangeSmoothedLimit {α : ℝ → ℝ} {F : ℂ → ℂ} {a A : ℝ} {k : ℕ}
    (hF : ∀ s : ℂ, a < s.re → HasLaplace (fun t ↦ (α t : ℂ)) s (F s))
    (h : PoleBoundary F a k A) (hα : 0 ≤ᵐ[volume.restrict (Ioi 0)] α) {ell : ℝ}
    (hell : 0 < ell) :
    (∀ T : ℝ, IntegrableOn (fun t ↦ delangeWeight k t * Real.exp (-a * t) * α t *
      squaredSinc ell (t - T)) (Ioi 0)) ∧
    Tendsto (fun T : ℝ ↦ ∫ t in Ioi 0, delangeWeight k t * Real.exp (-a * t) * α t *
      squaredSinc ell (t - T)) atTop (𝓝 (A / k.factorial)) := by
  obtain ⟨b, -, hb⟩ := h.exists_integrableOn_and_integral_delangeWeight_mul_squaredSinc_sub_eq hF hα
  have hboundary := hb ell
  rw [abs_of_pos hell] at hboundary
  refine ⟨fun T ↦ (hboundary T).1, ?_⟩
  have hFourier : Tendsto (fun T : ℝ ↦ ∫ y in (-(2 * ell))..(2 * ell),
      b y * (((1 - |y| / (2 * ell) : ℝ) : ℂ) * cexp (I * y * T))) atTop (𝓝 0) := by
    simpa only [smul_eq_mul, mul_left_comm, mul_comm, mul_assoc] using
      (tendsto_intervalIntegral_exp_mul_I_smul_cocompact
        (fun y ↦ b y * ((1 - |y| / (2 * ell) : ℝ) : ℂ)) (-(2 * ell)) (2 * ell)).mono_left
          atTop_le_cocompact
  have hsub : Tendsto (fun T : ℝ ↦ ∫ t in Ioi 0,
      (delangeWeight k t * Real.exp (-a * t) * α t -
        A / k.factorial * (delangeWeight k t * t ^ k)) * squaredSinc ell (t - T))
      atTop (𝓝 0) := by
    have hscaled := (continuous_re.tendsto _).comp (hFourier.const_mul (1 / (2 * (π : ℂ))))
    simp only [mul_zero, zero_re] at hscaled
    exact hscaled.congr fun T ↦ (hboundary T).2.symm
  have hmodel := (tendsto_integral_delangeWeight_mul_pow_mul_squaredSinc k hell).const_mul
    (A / k.factorial)
  rw [mul_one] at hmodel
  have hsum := hsub.add hmodel
  rw [zero_add] at hsum
  refine hsum.congr fun T ↦ ?_
  have hi := (hboundary T).1
  have hm := (integrableOn_delangeWeight_mul_pow_mul_squaredSinc k ell T).const_mul
    (A / k.factorial)
  simp only [sub_mul, mul_assoc (A / k.factorial),
    integral_sub hi hm, ← integral_const_mul, sub_add_cancel]

end TauCeti
