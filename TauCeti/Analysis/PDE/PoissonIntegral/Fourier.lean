/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.FourierTransform
public import TauCeti.Analysis.PDE.PoissonIntegral.Euclidean
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Fourier.Exp.NegNorm
import TauCeti.Analysis.Fourier.IntegrableUniqueness
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Fourier transform and semigroup law of the Euclidean Poisson kernel

Write `P_t` for `TauCeti.euclideanPoissonKernel t` on `ℝⁿ`. Fourier inversion applied to
`TauCeti.fourier_exp_neg_two_pi_mul_norm` gives the transform of `P_t`. The convolution
theorem and uniqueness of the Fourier transform then give the semigroup law.

## Main results

* `TauCeti.fourier_euclideanPoissonKernel`: `𝓕 P_t(ξ) = e^{-2πt‖ξ‖}` for `t > 0`.
* `TauCeti.convolution_euclideanPoissonKernel`: `P_s ⋆ P_t = P_{s+t}` for `s, t > 0`.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 249,
  Springer (2014), Exercise 2.2.11, p. 118, and Exercise 2.4.6, p. 144.
* E. M. Stein and R. Shakarchi, *Fourier Analysis: An Introduction*, Princeton University Press
  (2003), Chapter 5, Lemma 2.4, p. 150 (the case `n = 1`).
-/

public section

noncomputable section

open MeasureTheory Module Real
open scoped FourierTransform

namespace TauCeti

/-- **The Fourier transform of the Poisson kernel.** For `t > 0`, the Euclidean Poisson kernel
`P_t` on `ℝⁿ` has Fourier transform `𝓕 P_t(ξ) = e^{-2πt‖ξ‖}`. -/
theorem fourier_euclideanPoissonKernel {n : ℕ} {t : ℝ} (ht : 0 < t)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    𝓕 (fun x ↦ (euclideanPoissonKernel t x : ℂ)) ξ = exp (-(2 * π * t * ‖ξ‖)) := by
  set g : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ (exp (-(2 * π * t * ‖x‖)) : ℂ)
  -- `P_t` is the Fourier transform of `g`, so its own transform is `g` by Fourier inversion.
  have hg : 𝓕 g = fun ξ ↦ (euclideanPoissonKernel t ξ : ℂ) := funext fun ξ ↦ by
    rw [fourier_exp_neg_two_pi_mul_norm ht, finrank_euclideanSpace_fin,
      euclideanPoissonKernel_def]
  have hgi : Integrable g := (integrable_exp_neg_mul_norm volume (by positivity)).ofReal
  have hPi : Integrable (𝓕 g) := hg ▸ (integrable_euclideanPoissonKernel t).ofReal
  have hgc : Continuous g := by fun_prop
  rw [← hg, ← neg_neg ξ, ← Real.fourierInv_eq_fourier_neg, hgc.fourierInv_fourier_eq hgi hPi]
  simp only [g, norm_neg]

/-- **The semigroup law of the Poisson kernel.** For `s, t > 0`, the Euclidean Poisson kernels on
`ℝⁿ` satisfy `P_s ⋆ P_t = P_{s+t}`, as an identity of functions. -/
theorem convolution_euclideanPoissonKernel {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    convolution (euclideanPoissonKernel s : EuclideanSpace ℝ (Fin n) → ℝ)
      (euclideanPoissonKernel t) (ContinuousLinearMap.mul ℝ ℝ) volume =
      euclideanPoissonKernel (s + t) := by
  set F := convolution (euclideanPoissonKernel s : EuclideanSpace ℝ (Fin n) → ℝ)
    (euclideanPoissonKernel t) (ContinuousLinearMap.mul ℝ ℝ) volume
  have hbdd : BddAbove (Set.range fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖euclideanPoissonKernel t x‖) := by
    refine ⟨euclideanPoissonKernel t (0 : EuclideanSpace ℝ (Fin n)), ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only
    rw [norm_of_nonneg (euclideanPoissonKernel_nonneg ht.le x)]
    exact euclideanPoissonKernel_le_of_norm_le ht.le (by simp)
  have hFc : Continuous F := hbdd.continuous_convolution_right_of_integrable _
    (integrable_euclideanPoissonKernel s) (continuous_euclideanPoissonKernel t)
  -- The coercion of `F` to `ℂ` is the convolution of the coerced kernels.
  have hcoe : (fun x ↦ (F x : ℂ)) = convolution (fun x ↦ (euclideanPoissonKernel s x : ℂ))
      (fun x ↦ (euclideanPoissonKernel t x : ℂ)) (ContinuousLinearMap.mul ℂ ℂ) volume :=
    funext fun x ↦ by
      simp only [F, convolution_def, ContinuousLinearMap.mul_apply', ← Complex.ofReal_mul,
        integral_complex_ofReal]
  have hs' : Integrable fun x : EuclideanSpace ℝ (Fin n) ↦ (euclideanPoissonKernel s x : ℂ) :=
    (integrable_euclideanPoissonKernel s).ofReal
  have ht' : Integrable fun x : EuclideanSpace ℝ (Fin n) ↦ (euclideanPoissonKernel t x : ℂ) :=
    (integrable_euclideanPoissonKernel t).ofReal
  have hFi : Integrable fun x ↦ (F x : ℂ) :=
    hcoe ▸ hs'.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) ht'
  have hfour : 𝓕 (fun x ↦ (F x : ℂ)) = 𝓕 fun x ↦ (euclideanPoissonKernel (s + t) x : ℂ) :=
    funext fun ξ ↦ by
      rw [hcoe, Real.fourier_mul_convolution_eq hs' ht', fourier_euclideanPoissonKernel hs,
        fourier_euclideanPoissonKernel ht, fourier_euclideanPoissonKernel (add_pos hs ht),
        ← Complex.ofReal_mul, ← exp_add]
      congr 2
      ring
  have hae : F =ᵐ[volume] euclideanPoissonKernel (s + t) :=
    (hFi.ae_eq_of_fourier_eq (integrable_euclideanPoissonKernel (s + t)).ofReal hfour).mono
      fun x hx ↦ Complex.ofReal_injective hx
  exact (hFc.ae_eq_iff_eq volume (continuous_euclideanPoissonKernel _)).1 hae

end TauCeti
