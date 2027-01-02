/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Gaussian
public import TauCeti.Analysis.Fourier.STFT.Wigner
public import TauCeti.Analysis.SpecialFunctions.Hermite.Complex
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Fourier.HilbertBasis
public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Hermite.MatrixElement
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Hermite.HilbertBasis

/-!
# Time-frequency coefficients of the Hermite functions

Let `hₙ` be the Hermite function on the line normalized for the Fourier transform with kernel
`e^{-2πixξ}`, `TauCeti.twoPiHermiteFunctionLp ℂ n`, so that `h₀(t) = 2^(1/4) exp(-π t²)` is the unit
Gaussian window. With the complex coordinate `ζ = √π (x - iω)`, for which `|ζ|² = π (x² + ω²)`, and
the normalized complex Hermite polynomials `P_{mn}` (`TauCeti.complexHermitePolynomial`), the
short-time Fourier transforms and the cross-Wigner distributions of these functions are

  `V_{hₙ} hₘ(x, ω) = exp(-πi xω - |ζ|²/2) P_{mn}(ζ)`,
  `W(hₘ, hₙ)(x, ω) = 2 (-1)ⁿ exp(-2|ζ|²) P_{mn}(2ζ)`.

The first index is that of the signal and the second is that of the window.

## Main results

* `TauCeti.TimeFrequencyAnalysis.twoPiHermiteFunctionLp_zero`: `h₀` is the unit Gaussian window.
* `TauCeti.TimeFrequencyAnalysis.stft_twoPiHermiteFunctionLp_eq_hermiteMatrixElement`: the
  coefficient as a matrix element of the Schrödinger representation.
* `TauCeti.TimeFrequencyAnalysis.stft_twoPiHermiteFunctionLp`,
  `TauCeti.TimeFrequencyAnalysis.norm_stft_twoPiHermiteFunctionLp_sq`: the short-time Fourier
  transform and the spectrogram.
* `TauCeti.TimeFrequencyAnalysis.stft_unitGaussian_twoPiHermiteFunctionLp`: the case of the unit
  Gaussian window, where `P_{m0}(ζ) = ζ^m / √(m!)`.
* `TauCeti.TimeFrequencyAnalysis.ambiguity_twoPiHermiteFunctionLp`,
  `TauCeti.TimeFrequencyAnalysis.wigner_twoPiHermiteFunctionLp`: the cross-ambiguity function and
  the cross-Wigner distribution.

## References

* L. D. Abreu, K. Gröchenig and J. L. Romero, *Harmonic analysis in phase space and finite
  Weyl–Heisenberg ensembles*, [arXiv:1704.03042](https://arxiv.org/abs/1704.03042), (1.4)–(1.5),
  p. 3, and (2.7)–(2.9), p. 15, for the polynomials and the short-time Fourier transform
  `V_{hₙ} hₘ`. Their formula is written at the frequency `-ω`, and their coordinate `z` is
  `ζ / √π`. The cross-ambiguity function and the cross-Wigner distribution follow from it by
  `TauCeti.TimeFrequencyAnalysis.ambiguity_eq_stft`,
  `TauCeti.TimeFrequencyAnalysis.wigner_eq_ambiguity` and the parity of `hₙ`.
-/

public section

noncomputable section

open Complex MeasureTheory
open scoped Nat Real

namespace TauCeti.TimeFrequencyAnalysis

/-- As Schwartz functions, the zeroth Hermite function is the unit Gaussian window
`t ↦ 2^(1/4) exp(-π t²)`. -/
theorem twoPiHermiteSchwartzMap_zero : twoPiHermiteSchwartzMap 0 = unitGaussian ℝ := by
  have hc : √(√(2 * π)) / √(√π) = 2 ^ ((Module.finrank ℝ ℝ : ℝ) / 4) := by
    rw [← Real.sqrt_div' _ (Real.sqrt_nonneg π), ← Real.sqrt_div' _ Real.pi_pos.le,
      mul_div_cancel_right₀ _ Real.pi_ne_zero, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul zero_le_two, Module.finrank_self]
    norm_num
  ext t
  rw [twoPiHermiteSchwartzMap_apply, twoPiHermiteFunction_zero, hc, unitGaussian_apply,
    Real.norm_eq_abs, sq_abs]

/-- In `L²(ℝ)`, the zeroth Hermite function is the unit Gaussian window. -/
theorem twoPiHermiteFunctionLp_zero :
    twoPiHermiteFunctionLp ℂ 0 = (unitGaussian ℝ).toLp 2 := by
  rw [← toLp_twoPiHermiteSchwartzMap, twoPiHermiteSchwartzMap_zero]

/-- The short-time Fourier transform of `hₘ` with window `hₙ` is a matrix element of the Schrödinger
representation: `V_{hₙ} hₘ(x, ω) = E_{mn}(-√(2π) x, -√(2π) ω, 0)`. -/
theorem stft_twoPiHermiteFunctionLp_eq_hermiteMatrixElement (m n : ℕ) (x ω : ℝ) :
    stft (twoPiHermiteFunctionLp ℂ n) (twoPiHermiteFunctionLp ℂ m) (x, ω) =
      hermiteMatrixElement m n (-(√(2 * π) * x)) (-(√(2 * π) * ω)) 0 := by
  have hs : 2 * π * ((√(2 * π))⁻¹ * ω) = √(2 * π) * ω := by
    rw [← mul_assoc, ← div_eq_mul_inv, Real.div_sqrt]
  rw [twoPiHermiteFunctionLp_eq_dilateLp, twoPiHermiteFunctionLp_eq_dilateLp, stft_dilateLp,
    stft_hermiteFunctionLp, inv_inv, smul_eq_mul, smul_eq_mul, hs]

/-- **The short-time Fourier transform of the Hermite functions**
(Abreu–Gröchenig–Romero, (2.8), p. 15). With `ζ = √π (x - iω)`, for which `|ζ|² = π (x² + ω²)`,
`V_{hₙ} hₘ(x, ω) = e(-xω/2) exp(-|ζ|²/2) P_{mn}(ζ)`, where `e(s) = exp(2πis)`. -/
theorem stft_twoPiHermiteFunctionLp (m n : ℕ) (x ω : ℝ) :
    stft (twoPiHermiteFunctionLp ℂ n) (twoPiHermiteFunctionLp ℂ m) (x, ω) =
      (Real.fourierChar (-(x * ω / 2)) : ℂ) * Real.exp (-(π / 2) * (x ^ 2 + ω ^ 2)) *
        complexHermitePolynomial m n (√π * (x - ω * I)) := by
  have hs : √(2 * π) ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
  rw [stft_twoPiHermiteFunctionLp_eq_hermiteMatrixElement,
    hermiteMatrixElement_eq_mul_complexHermitePolynomial, Real.fourierChar_apply]
  congr 2
  · congr 3
    linear_combination (-(x * ω) / 2) * hs
  · congr 2
    linear_combination (-(x ^ 2 + ω ^ 2) / 4) * hs
  · rw [Real.sqrt_mul zero_le_two]
    push_cast
    field_simp [Complex.ofReal_sqrt_ne_zero two_pos]
    ring

/-- The short-time Fourier transform of `hₘ` with the unit Gaussian window `γ`. With
`ζ = √π (x - iω)`, `V_γ hₘ(x, ω) = e(-xω/2) exp(-|ζ|²/2) ζ^m / √(m!)`. -/
theorem stft_unitGaussian_twoPiHermiteFunctionLp (m : ℕ) (x ω : ℝ) :
    stft ((unitGaussian ℝ).toLp 2) (twoPiHermiteFunctionLp ℂ m) (x, ω) =
      (Real.fourierChar (-(x * ω / 2)) : ℂ) * Real.exp (-(π / 2) * (x ^ 2 + ω ^ 2)) *
        ((√π * (x - ω * I)) ^ m / √(m ! : ℝ)) := by
  rw [← twoPiHermiteFunctionLp_zero, stft_twoPiHermiteFunctionLp,
    complexHermitePolynomial_zero_right]

/-- **The cross-ambiguity function of the Hermite functions.** With `ζ = √π (x - iω)`,
`A(hₘ, hₙ)(x, ω) = exp(-|ζ|²/2) P_{mn}(ζ)`. -/
theorem ambiguity_twoPiHermiteFunctionLp (m n : ℕ) (x ω : ℝ) :
    ambiguity (twoPiHermiteFunctionLp ℂ m) (twoPiHermiteFunctionLp ℂ n) (x, ω) =
      Real.exp (-(π / 2) * (x ^ 2 + ω ^ 2)) *
        complexHermitePolynomial m n (√π * (x - ω * I)) := by
  have hphase : (Real.fourierChar (x * ω / 2) : ℂ) * Real.fourierChar (-(x * ω / 2)) = 1 := by
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one,
      Circle.coe_one]
  rw [ambiguity_eq_stft, stft_twoPiHermiteFunctionLp, Real.inner_apply, ← mul_assoc, ← mul_assoc,
    hphase, one_mul]

/-- With `ζ = √π (x - iω)`, `|V_{hₙ} hₘ(x, ω)| = exp(-|ζ|²/2) |P_{mn}(ζ)|`. -/
theorem norm_stft_twoPiHermiteFunctionLp (m n : ℕ) (x ω : ℝ) :
    ‖stft (twoPiHermiteFunctionLp ℂ n) (twoPiHermiteFunctionLp ℂ m) (x, ω)‖ =
      Real.exp (-(π / 2) * (x ^ 2 + ω ^ 2)) *
        ‖complexHermitePolynomial m n (√π * (x - ω * I))‖ := by
  rw [stft_twoPiHermiteFunctionLp, norm_mul, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- **The spectrogram of the Hermite functions.** With `ζ = √π (x - iω)`,
`|V_{hₙ} hₘ(x, ω)|² = exp(-|ζ|²) |P_{mn}(ζ)|²`. -/
theorem norm_stft_twoPiHermiteFunctionLp_sq (m n : ℕ) (x ω : ℝ) :
    ‖stft (twoPiHermiteFunctionLp ℂ n) (twoPiHermiteFunctionLp ℂ m) (x, ω)‖ ^ 2 =
      Real.exp (-π * (x ^ 2 + ω ^ 2)) *
        ‖complexHermitePolynomial m n (√π * (x - ω * I))‖ ^ 2 := by
  rw [norm_stft_twoPiHermiteFunctionLp, mul_pow, ← Real.exp_natCast_mul]
  ring_nf

/-- **The cross-Wigner distribution of the Hermite functions.** With `ζ = √π (x - iω)`,
`W(hₘ, hₙ)(x, ω) = 2 (-1)ⁿ exp(-2|ζ|²) P_{mn}(2ζ)`. -/
theorem wigner_twoPiHermiteFunctionLp (m n : ℕ) (x ω : ℝ) :
    wigner (twoPiHermiteFunctionLp ℂ m) (twoPiHermiteFunctionLp ℂ n) (x, ω) =
      2 * (-1) ^ n * Real.exp (-(2 * π) * (x ^ 2 + ω ^ 2)) *
        complexHermitePolynomial m n (2 * (√π * (x - ω * I))) := by
  have hexp : -(π / 2) * ((2 * x) ^ 2 + (2 * ω) ^ 2) = -(2 * π) * (x ^ 2 + ω ^ 2) := by ring
  have hζ : (√π : ℂ) * ((2 * x : ℝ) - (2 * ω : ℝ) * I) = 2 * (√π * (x - ω * I)) := by
    push_cast
    ring
  rw [wigner_eq_ambiguity, negLpₗᵢ_twoPiHermiteFunctionLp, ambiguity_smul_right, Prod.smul_mk,
    smul_eq_mul, smul_eq_mul, ambiguity_twoPiHermiteFunctionLp, hexp, hζ, Module.finrank_self]
  simp only [map_pow, map_neg, map_one, pow_one, mul_assoc]

/-- At the origin `W(hₘ, hₙ)` is `2 (-1)ⁿ` for `m = n` and `0` otherwise. In particular
`W(h₁, h₁)(0, 0) = -2`. -/
@[simp]
theorem wigner_twoPiHermiteFunctionLp_apply_zero (m n : ℕ) :
    wigner (twoPiHermiteFunctionLp ℂ m) (twoPiHermiteFunctionLp ℂ n) 0 =
      if m = n then 2 * (-1) ^ n else 0 := by
  rw [← Prod.mk_zero_zero, wigner_twoPiHermiteFunctionLp]
  simp

end TauCeti.TimeFrequencyAnalysis
