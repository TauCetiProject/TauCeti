/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.SchwartzSpace.SingularWeight
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# The Fourier transform of the Riesz kernel

Let `E` be a real inner product space of finite dimension `n` and `0 < α < n`. The Riesz kernel
`‖x‖ ^ (α - n)` is locally integrable and decays at infinity, so it pairs with every Schwartz
function, and so does the function `‖ξ‖ ^ (-α)`. The Fourier transform of the Riesz kernel, in the
sense of tempered distributions, is a constant times `‖ξ‖ ^ (-α)`: for every Schwartz function `φ`,

`∫ ‖x‖ ^ (α - n) • φ x = A(n, α)⁻¹ • ∫ ‖ξ‖ ^ (-α) • 𝓕 φ ξ`

(`TauCeti.integral_rpow_smul_eq_integral_fourier`), with Landkof's normalizing constant

`A(n, α) = π ^ (α - n / 2) Γ((n - α) / 2) / Γ(α / 2)` (`TauCeti.rieszPotentialConst`),

chosen so that `A(n, α) ‖x‖ ^ (α - n)` has Fourier transform `‖ξ‖ ^ (-α)`. Both integrals converge
absolutely. The Fourier transform is Mathlib's, `𝓕 f ξ = ∫ exp(-2πi ⟪x, ξ⟫) f x dx`.

## The argument

Landkof computes the transform with Bessel functions. Here every power is instead written as an
average of Gaussians: for `s > 0` and `x ≠ 0`, Euler's integral gives

`∫₀^∞ t ^ (s/2 - 1) exp(-π t ‖x‖²) dt = π ^ (-s/2) Γ(s/2) ‖x‖ ^ (-s)`.

With `s = n - α`, Fubini's theorem turns the left side of the identity into an average over `t` of
the Gaussian pairings `∫ exp(-π t ‖x‖²) φ x dx`. Since the Fourier transform is self-adjoint and
the Gaussian `exp(-π ‖ξ‖² / t)` has Fourier transform `t ^ (n/2) exp(-π t ‖x‖²)`, each pairing is
`t ^ (-n/2) ∫ exp(-π ‖ξ‖² / t) 𝓕 φ ξ dξ`. Exchanging the integrals again and using Euler's integral
in the inverted variable `t ↦ 1 / t` gives `π ^ (-α/2) Γ(α/2) ‖ξ‖ ^ (-α)`. The absolute
convergence that justifies both exchanges is, for a Schwartz function, its integrability against the
weights `‖x‖ ^ (α - n)` and `‖ξ‖ ^ (-α)`, both of order greater than `-n`.

## Main declarations

* `TauCeti.rieszPotentialConst`: Landkof's constant `A(n, α)`, positive for `0 < α < n`
  (`TauCeti.rieszPotentialConst_pos`). At order two it is `(2π)² / ((n - 2) σ)`, with `σ` the area
  of the unit sphere (`TauCeti.rieszPotentialConst_two`).
* `MeasureTheory.Integrable.integral_rpow_smul_eq_integral_fourier`: the Fourier transform of the
  Riesz kernel, paired with an integrable function with values in a complex normed space for which
  both sides converge absolutely.
* `TauCeti.integral_rpow_smul_eq_integral_fourier`: the same for every Schwartz function.
* `TauCeti.integral_rpow_mul_eq_integral_fourier`: the same for complex-valued Schwartz functions.

## References

* N. S. Landkof, *Foundations of Modern Potential Theory*, Chapter I, §1, (1.1.1)–(1.1.2), p. 44.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter V, §1,
  Lemma 1.
-/

public section

noncomputable section

open scoped FourierTransform SchwartzMap Real
open MeasureTheory Set Module

namespace TauCeti

/-- **Landkof's normalizing constant** `A(n, α) = π ^ (α - n / 2) Γ((n - α) / 2) / Γ(α / 2)` of
the Riesz kernel of order `α` in dimension `n`. For `0 < α < n` it is the constant for which
`A(n, α) ‖x‖ ^ (α - n)` has Fourier transform `‖ξ‖ ^ (-α)`
(`TauCeti.integral_rpow_smul_eq_integral_fourier`). -/
def rieszPotentialConst (n : ℕ) (α : ℝ) : ℝ :=
  π ^ (α - n / 2) * Real.Gamma ((n - α) / 2) / Real.Gamma (α / 2)

/-- Unfold `rieszPotentialConst`. -/
theorem rieszPotentialConst_def (n : ℕ) (α : ℝ) :
    rieszPotentialConst n α = π ^ (α - n / 2) * Real.Gamma ((n - α) / 2) / Real.Gamma (α / 2) :=
  (rfl)

/-- Landkof's constant `A(n, α)` is positive for `0 < α < n`. -/
theorem rieszPotentialConst_pos {n : ℕ} {α : ℝ} (hα : 0 < α) (hαn : α < n) :
    0 < rieszPotentialConst n α := by
  rw [rieszPotentialConst_def]
  exact div_pos (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _)
    (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith))

/-! ### The Fourier transform of the Riesz kernel -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

variable (E) in
/-- **Landkof's constant at order two**: `A(n, 2) = (2π)² / ((n - 2) σ)`, where `σ` is the area of
the unit sphere of the `n`-dimensional space `E`. So for `n > 2` the kernel `A(n, 2) ‖x‖ ^ (2 - n)`
is `(2π)²` times the fundamental solution of `-Δ`. For `n = 2` both sides are zero by convention. -/
theorem rieszPotentialConst_two :
    rieszPotentialConst (finrank ℝ E) 2 =
      (2 * π) ^ 2 / ((finrank ℝ E - 2) * (volume : Measure E).toSphere.real univ) := by
  have hσ : (volume : Measure E).toSphere.real univ =
      2 * π ^ ((finrank ℝ E : ℝ) / 2) / Real.Gamma (finrank ℝ E / 2) := by
    rw [measureReal_def, toSphere_volume_apply_univ, ENNReal.toReal_ofReal (by positivity)]
  rw [hσ, rieszPotentialConst_def, div_self two_ne_zero, Real.Gamma_one, div_one,
    Real.rpow_sub Real.pi_pos, Real.rpow_two]
  rcases eq_or_ne (finrank ℝ E : ℝ) 2 with hn | hn
  · simp [hn]
  have hs : ((finrank ℝ E : ℝ) - 2) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.2 hn) two_ne_zero
  have hΓ : Real.Gamma ((finrank ℝ E : ℝ) / 2) =
      ((finrank ℝ E : ℝ) - 2) / 2 * Real.Gamma (((finrank ℝ E : ℝ) - 2) / 2) := by
    rw [← Real.Gamma_add_one hs]
    ring_nf
  have hn' : (finrank ℝ E : ℝ) - 2 ≠ 0 := sub_ne_zero.2 hn
  rw [hΓ]
  field_simp

/-- The two Gaussian averages combine to Landkof's constant:
`(π ^ (-(n - α)/2) Γ((n - α)/2))⁻¹ π ^ (-α/2) Γ(α/2) = A(n, α)⁻¹`. -/
private theorem inv_mul_eq_inv_rieszPotentialConst {n : ℕ} {α : ℝ} (hα : 0 < α) (hαn : α < n) :
    (π ^ (-((n - α) / 2)) * Real.Gamma ((n - α) / 2))⁻¹ * (π ^ (-(α / 2)) * Real.Gamma (α / 2)) =
      (rieszPotentialConst n α)⁻¹ := by
  have hΓ₁ : Real.Gamma ((n - α) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓ₂ : Real.Gamma (α / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [rieszPotentialConst_def, inv_div, Real.rpow_neg Real.pi_pos.le,
    Real.rpow_neg Real.pi_pos.le]
  field_simp
  rw [← Real.rpow_add Real.pi_pos]
  ring_nf

/-- **The Fourier transform of the Riesz kernel** (Landkof, (1.1.1)–(1.1.2), p. 44), paired with
an integrable function. For `0 < α < n` and an integrable `φ` with values in a complex normed space,

`∫ ‖x‖ ^ (α - n) • φ x = A(n, α)⁻¹ • ∫ ‖ξ‖ ^ (-α) • 𝓕 φ ξ`,

provided both integrals converge absolutely, where `n = finrank ℝ E` and `A(n, α)` is
`TauCeti.rieszPotentialConst`. The transform `𝓕 φ` need not be integrable. For Schwartz functions,
see `TauCeti.integral_rpow_smul_eq_integral_fourier`. -/
theorem _root_.MeasureTheory.Integrable.integral_rpow_smul_eq_integral_fourier {α : ℝ}
    (hα : 0 < α) (hαn : α < finrank ℝ E) {φ : E → F} (hφ : Integrable φ)
    (hk : Integrable fun x ↦ ‖x‖ ^ (α - finrank ℝ E) • φ x)
    (hk' : Integrable fun ξ ↦ ‖ξ‖ ^ (-α) • 𝓕 φ ξ) :
    ∫ x, ‖x‖ ^ (α - finrank ℝ E) • φ x =
      (rieszPotentialConst (finrank ℝ E) α)⁻¹ • ∫ ξ, ‖ξ‖ ^ (-α) • 𝓕 φ ξ := by
  set n : ℝ := (finrank ℝ E : ℝ) with hn
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (Nat.cast_pos.1 (hα.trans hαn))
  have hs : 0 < n - α := sub_pos.2 hαn
  set c₁ : ℝ := π ^ (-((n - α) / 2)) * Real.Gamma ((n - α) / 2) with hc₁
  set c₂ : ℝ := π ^ (-(α / 2)) * Real.Gamma (α / 2) with hc₂
  have hc₁₀ : c₁ ≠ 0 := (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity))).ne'
  have hA : c₁⁻¹ * c₂ = (rieszPotentialConst (finrank ℝ E) α)⁻¹ := by
    rw [hc₁, hc₂, hn]
    exact inv_mul_eq_inv_rieszPotentialConst hα hαn
  -- First exchange: write `‖x‖ ^ (α - n)` as an average of the Gaussians `exp(-π t ‖x‖²)`.
  have h₁ : c₁ • ∫ x, ‖x‖ ^ (α - n) • φ x = ∫ t in Ioi (0 : ℝ),
      ∫ x, (t ^ ((n - α) / 2 - 1) * Real.exp (-(π * ‖x‖ ^ 2 * t))) • φ x :=
    smul_integral_smul_eq_setIntegral_Ioi_integral_smul (by fun_prop)
      (fun _ t ht ↦ mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le)
      ((Measure.ae_ne volume 0).mono fun _ _ ↦
        integrableOn_rpow_mul_exp_neg_mul_Ioi (by positivity) (by positivity))
      (.of_forall fun x ↦ by
        rw [hc₁, integral_rpow_mul_exp_neg_pi_mul_Ioi hs (norm_nonneg x), neg_sub]) hk
  -- Second exchange: average the Fourier-side Gaussians `exp(-π ‖ξ‖² / t)`.
  have h₂ : c₂ • ∫ ξ, ‖ξ‖ ^ (-α) • 𝓕 φ ξ = ∫ t in Ioi (0 : ℝ),
      ∫ ξ, (t ^ (-(α / 2 + 1)) * Real.exp (-(π * ‖ξ‖ ^ 2 / t))) • 𝓕 φ ξ :=
    smul_integral_smul_eq_setIntegral_Ioi_integral_smul (by fun_prop)
      (fun _ t ht ↦ mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le)
      ((Measure.ae_ne volume 0).mono fun _ _ ↦
        integrableOn_rpow_mul_exp_neg_div_Ioi (by positivity) (by positivity))
      (.of_forall fun ξ ↦ by
        rw [hc₂, integral_rpow_mul_exp_neg_pi_div_Ioi hα (norm_nonneg ξ)]) hk'
  -- The Gaussian pairings agree for every `t > 0`.
  have h₃ : ∫ t in Ioi (0 : ℝ),
      ∫ x, (t ^ ((n - α) / 2 - 1) * Real.exp (-(π * ‖x‖ ^ 2 * t))) • φ x =
      ∫ t in Ioi (0 : ℝ),
        ∫ ξ, (t ^ (-(α / 2 + 1)) * Real.exp (-(π * ‖ξ‖ ^ 2 / t))) • 𝓕 φ ξ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    simp_rw [mul_smul]
    rw [integral_smul, integral_smul, hφ.integral_exp_smul_eq_integral_exp_smul_fourier ht,
      smul_smul, ← Real.rpow_add ht, ← hn]
    congr 2
    ring
  rw [← hA, mul_smul, h₂, ← h₃, ← h₁, smul_smul, inv_mul_cancel₀ hc₁₀, one_smul]

/-- **The Fourier transform of the Riesz kernel** (Landkof, (1.1.1)–(1.1.2), p. 44). For
`0 < α < n` and a Schwartz function `φ` with values in a complex normed space,
`∫ ‖x‖ ^ (α - n) • φ x = A(n, α)⁻¹ • ∫ ‖ξ‖ ^ (-α) • 𝓕 φ ξ`, where `n = finrank ℝ E` and
`A(n, α)` is `TauCeti.rieszPotentialConst`. Both integrals converge absolutely
(`SchwartzMap.integrable_norm_rpow_smul_of_neg_finrank_lt`). In the language of tempered
distributions, `A(n, α) ‖x‖ ^ (α - n)` has Fourier transform `‖ξ‖ ^ (-α)`. -/
theorem integral_rpow_smul_eq_integral_fourier {α : ℝ} (hα : 0 < α)
    (hαn : α < finrank ℝ E) (φ : 𝓢(E, F)) :
    ∫ x, ‖x‖ ^ (α - finrank ℝ E) • φ x =
      (rieszPotentialConst (finrank ℝ E) α)⁻¹ • ∫ ξ, ‖ξ‖ ^ (-α) • 𝓕 φ ξ := by
  have h := (𝓕 φ).integrable_norm_rpow_smul_of_neg_finrank_lt volume (t := -α) (by linarith)
  simp only [SchwartzMap.fourier_coe] at h ⊢
  exact φ.integrable.integral_rpow_smul_eq_integral_fourier hα hαn
    (φ.integrable_norm_rpow_smul_of_neg_finrank_lt volume (by linarith)) h

/-- **The Fourier transform of the Riesz kernel** for complex-valued Schwartz functions
(Landkof, (1.1.1)–(1.1.2), p. 44): for `0 < α < n`,
`∫ ‖x‖ ^ (α - n) φ x = A(n, α)⁻¹ ∫ ‖ξ‖ ^ (-α) 𝓕 φ ξ`, where `n = finrank ℝ E` and `A(n, α)` is
`TauCeti.rieszPotentialConst`. -/
theorem integral_rpow_mul_eq_integral_fourier {α : ℝ} (hα : 0 < α)
    (hαn : α < finrank ℝ E) (φ : 𝓢(E, ℂ)) :
    ∫ x, ((‖x‖ ^ (α - finrank ℝ E) : ℝ) : ℂ) * φ x =
      ((rieszPotentialConst (finrank ℝ E) α)⁻¹ : ℂ) * ∫ ξ, ((‖ξ‖ ^ (-α) : ℝ) : ℂ) * 𝓕 φ ξ := by
  simpa only [Complex.real_smul, Complex.ofReal_inv] using
    integral_rpow_smul_eq_integral_fourier hα hαn φ

end TauCeti
