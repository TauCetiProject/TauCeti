/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.SchwartzSpace.SingularWeight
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
convergence that justifies both exchanges is the integrability of Schwartz functions against the
weights `‖x‖ ^ (α - n)` and `‖ξ‖ ^ (-α)`, both of order greater than `-n`.

## Main declarations

* `TauCeti.rieszPotentialConst`: Landkof's constant `A(n, α)`, positive for `0 < α < n`
  (`TauCeti.rieszPotentialConst_pos`).
* `TauCeti.integral_rpow_smul_eq_integral_fourier`: the Fourier transform of the Riesz kernel,
  paired with a Schwartz function with values in a complex normed space.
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

/-! ### Exchanging a power average with a pairing -/

/-- The negative power `(1 / (π r²)) ^ a` produced by Euler's integral at the scale `π r²` is
`π ^ (-a) r ^ (-2a)`. -/
private theorem one_div_pi_mul_sq_rpow {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    (1 / (π * r ^ 2)) ^ a = π ^ (-a) * r ^ (-(2 * a)) := by
  rw [one_div, Real.inv_rpow (by positivity), Real.mul_rpow Real.pi_pos.le (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul hr, mul_inv, ← Real.rpow_neg Real.pi_pos.le,
    ← Real.rpow_neg hr]
  norm_num

/-- The Gaussian average of `r ^ (-s)`: for `s > 0` and `r > 0`,
`∫₀^∞ t ^ (s/2 - 1) exp(-π r² t) dt = π ^ (-s/2) Γ(s/2) r ^ (-s)`. -/
private theorem integral_rpow_mul_exp_neg_pi_mul {s : ℝ} (hs : 0 < s) {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * Real.exp (-(π * r ^ 2 * t)) =
      π ^ (-(s / 2)) * Real.Gamma (s / 2) * r ^ (-s) := by
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) (by positivity),
    one_div_pi_mul_sq_rpow hr.le]
  ring_nf

/-- The Gaussian average of `r ^ (-α)` in the inverted variable: for `α > 0` and `r > 0`,
`∫₀^∞ t ^ (-(α/2 + 1)) exp(-π r² / t) dt = π ^ (-α/2) Γ(α/2) r ^ (-α)`. -/
private theorem integral_rpow_mul_exp_neg_pi_div {α : ℝ} (hα : 0 < α) {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), t ^ (-(α / 2 + 1)) * Real.exp (-(π * r ^ 2 / t)) =
      π ^ (-(α / 2)) * Real.Gamma (α / 2) * r ^ (-α) := by
  rw [integral_rpow_mul_exp_neg_div_Ioi (by positivity) (by positivity),
    one_div_pi_mul_sq_rpow hr.le]
  ring_nf

variable {E : Type*} [MeasurableSpace E]

/-- **Fubini's theorem for a power average.** Let `K x t ≥ 0` be a jointly measurable kernel
whose average `∫₀^∞ K x t dt` is `k x` for almost every `x`. If `k • f` is integrable, then
`∫ k x • f x dx = ∫₀^∞ ∫ K x t • f x dx dt`. -/
private theorem integral_smul_eq_setIntegral_Ioi_integral_smul {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} [SFinite μ] {K : E → ℝ → ℝ}
    {k : E → ℝ} {f : E → F} (hK : Measurable (Function.uncurry K))
    (hK₀ : ∀ x, ∀ t ∈ Ioi (0 : ℝ), 0 ≤ K x t) (hKint : ∀ᵐ x ∂μ, IntegrableOn (K x) (Ioi 0))
    (hKk : ∀ᵐ x ∂μ, ∫ t in Ioi (0 : ℝ), K x t = k x) (hf : AEStronglyMeasurable f μ)
    (hkf : Integrable (fun x ↦ k x • f x) μ) :
    ∫ x, k x • f x ∂μ = ∫ t in Ioi (0 : ℝ), ∫ x, K x t • f x ∂μ := by
  by_cases hF : CompleteSpace F
  swap
  · simp [integral_of_not_completeSpace hF]
  have hmeas : AEStronglyMeasurable (Function.uncurry fun x t ↦ K x t • f x)
      (μ.prod (volume.restrict (Ioi (0 : ℝ)))) :=
    hK.aestronglyMeasurable.smul hf.comp_fst
  -- For almost every `x`, the `t`-integral of `‖K x t • f x‖` is `‖k x • f x‖`.
  have hnorm : ∀ᵐ x ∂μ, ∫ t in Ioi (0 : ℝ), ‖K x t • f x‖ = ‖k x • f x‖ := by
    filter_upwards [hKk] with x hx
    have hk : 0 ≤ k x := hx ▸ setIntegral_nonneg measurableSet_Ioi (hK₀ x)
    rw [norm_smul, Real.norm_of_nonneg hk, ← hx, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (hK₀ x t ht)]
  have hint : Integrable (Function.uncurry fun x t ↦ K x t • f x)
      (μ.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine (integrable_prod_iff hmeas).2 ⟨?_, hkf.norm.congr ?_⟩
    · filter_upwards [hKint] with x hx
      exact hx.smul_const (f x)
    · filter_upwards [hnorm] with x hx
      exact hx.symm
  rw [← integral_integral_swap hint]
  refine integral_congr_ae ?_
  filter_upwards [hKk] with x hx
  rw [integral_smul_const, hx]

/-! ### Gaussian pairings -/

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The Fourier transform of the Gaussian `exp(-π ‖ξ‖² / t)` is `t ^ (n/2) exp(-π t ‖x‖²)`. -/
private theorem fourier_gaussian_pi_div {t : ℝ} (ht : 0 < t)
    (hb : 0 < (((π / t : ℝ)) : ℂ).re) (x : E) :
    𝓕 (SchwartzMap.gaussian hb : 𝓢(E, ℂ)) x =
      ((t ^ ((finrank ℝ E : ℝ) / 2) * Real.exp (-(π * ‖x‖ ^ 2 * t)) : ℝ) : ℂ) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.coe_gaussian, fourier_gaussian_innerProductSpace hb]
  have hπt : (π : ℂ) / (((π / t : ℝ)) : ℂ) = (t : ℂ) := by
    push_cast
    field_simp
  have hexp : -(π : ℂ) ^ 2 * (‖x‖ : ℂ) ^ 2 / (((π / t : ℝ)) : ℂ) =
      ((-(π * ‖x‖ ^ 2 * t) : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [hπt, hexp, ← Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_cpow ht.le]
  push_cast
  ring_nf

/-- **Gaussian pairing.** Pairing a Schwartz function with the Gaussian `exp(-π t ‖x‖²)` is the
same as pairing its Fourier transform with `t ^ (-n/2) exp(-π ‖ξ‖² / t)`. -/
private theorem integral_exp_smul_eq_integral_exp_smul_fourier (φ : 𝓢(E, F)) {t : ℝ}
    (ht : 0 < t) :
    ∫ x, Real.exp (-(π * ‖x‖ ^ 2 * t)) • φ x =
      t ^ (-((finrank ℝ E : ℝ) / 2)) • ∫ ξ, Real.exp (-(π * ‖ξ‖ ^ 2 / t)) • 𝓕 φ ξ := by
  by_cases hF : CompleteSpace F
  swap
  · simp [integral_of_not_completeSpace hF]
  have hb : 0 < (((π / t : ℝ)) : ℂ).re := by
    rw [Complex.ofReal_re]
    positivity
  have h := SchwartzMap.integral_fourier_smul_eq (SchwartzMap.gaussian hb : 𝓢(E, ℂ)) φ
  simp only [fourier_gaussian_pi_div ht hb, SchwartzMap.coe_gaussian_ofReal hb,
    Complex.coe_smul, mul_smul] at h
  have hexp : (fun ξ : E ↦ Real.exp (-(π / t * ‖ξ‖ ^ 2)) • 𝓕 φ ξ) =
      fun ξ ↦ Real.exp (-(π * ‖ξ‖ ^ 2 / t)) • 𝓕 φ ξ := by
    funext ξ
    ring_nf
  rw [integral_smul, hexp] at h
  rw [← h, smul_smul, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, one_smul]

/-! ### The Fourier transform of the Riesz kernel -/

/-- A Schwartz function is integrable against the power weight `‖x‖ ^ p` for `p > -n`, also as
a vector-valued integrand. -/
private theorem integrable_rpow_smul [Nontrivial E] (f : 𝓢(E, F)) {p : ℝ}
    (hp : -(finrank ℝ E : ℝ) < p) (c : ℝ) : Integrable (fun x ↦ (c * ‖x‖ ^ p) • f x) := by
  have hmeas : AEStronglyMeasurable (fun x : E ↦ (c * ‖x‖ ^ p) • f x) :=
    ((measurable_norm.pow_const p).const_mul c).aestronglyMeasurable.smul
      f.continuous.aestronglyMeasurable
  refine (integrable_norm_iff hmeas).1 ?_
  simpa only [norm_smul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    mul_assoc] using (f.integrable_norm_rpow_mul_norm_of_neg_finrank_lt volume hp).const_mul ‖c‖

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

/-- **The Fourier transform of the Riesz kernel** (Landkof, (1.1.1)–(1.1.2), p. 44). For
`0 < α < n` and a Schwartz function `φ` with values in a complex normed space,
`∫ ‖x‖ ^ (α - n) • φ x = A(n, α)⁻¹ • ∫ ‖ξ‖ ^ (-α) • 𝓕 φ ξ`, where `n = finrank ℝ E` and
`A(n, α)` is `TauCeti.rieszPotentialConst`. Both integrals converge absolutely
(`SchwartzMap.integrable_norm_rpow_mul_norm_of_neg_finrank_lt`). In the language of tempered
distributions, `A(n, α) ‖x‖ ^ (α - n)` has Fourier transform `‖ξ‖ ^ (-α)`. -/
theorem integral_rpow_smul_eq_integral_fourier {α : ℝ} (hα : 0 < α)
    (hαn : α < finrank ℝ E) (φ : 𝓢(E, F)) :
    ∫ x, ‖x‖ ^ (α - finrank ℝ E) • φ x =
      (rieszPotentialConst (finrank ℝ E) α)⁻¹ • ∫ ξ, ‖ξ‖ ^ (-α) • 𝓕 φ ξ := by
  set n : ℝ := (finrank ℝ E : ℝ) with hn
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (Nat.cast_pos.1 (hα.trans hαn))
  have hs : 0 < n - α := sub_pos.2 hαn
  set c₁ : ℝ := π ^ (-((n - α) / 2)) * Real.Gamma ((n - α) / 2)
  set c₂ : ℝ := π ^ (-(α / 2)) * Real.Gamma (α / 2)
  have hc₁₀ : c₁ ≠ 0 := (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity))).ne'
  -- First exchange: write `‖x‖ ^ (α - n)` as an average of the Gaussians `exp(-π t ‖x‖²)`.
  have h₁ : c₁ • ∫ x, ‖x‖ ^ (α - n) • φ x = ∫ t in Ioi (0 : ℝ),
      ∫ x, (t ^ ((n - α) / 2 - 1) * Real.exp (-(π * ‖x‖ ^ 2 * t))) • φ x := by
    rw [← integral_smul]
    simp_rw [smul_smul]
    refine integral_smul_eq_setIntegral_Ioi_integral_smul (by fun_prop)
      (fun _ t ht ↦ mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le) ?_ ?_
      φ.continuous.aestronglyMeasurable
      (integrable_rpow_smul φ (by linarith) c₁)
    · filter_upwards [Measure.ae_ne volume 0] with x hx
      exact integrableOn_rpow_mul_exp_neg_mul_Ioi (by positivity) (by positivity)
    · filter_upwards [Measure.ae_ne volume 0] with x hx
      rw [integral_rpow_mul_exp_neg_pi_mul hs (norm_pos_iff.2 hx), neg_sub]
  -- Second exchange: average the Fourier-side Gaussians `exp(-π ‖ξ‖² / t)`.
  have h₂ : c₂ • ∫ ξ, ‖ξ‖ ^ (-α) • 𝓕 φ ξ = ∫ t in Ioi (0 : ℝ),
      ∫ ξ, (t ^ (-(α / 2 + 1)) * Real.exp (-(π * ‖ξ‖ ^ 2 / t))) • 𝓕 φ ξ := by
    rw [← integral_smul]
    simp_rw [smul_smul]
    refine integral_smul_eq_setIntegral_Ioi_integral_smul (by fun_prop)
      (fun _ t ht ↦ mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le) ?_ ?_
      (𝓕 φ).continuous.aestronglyMeasurable
      (integrable_rpow_smul (𝓕 φ) (by linarith) c₂)
    · filter_upwards [Measure.ae_ne volume 0] with ξ hξ
      exact integrableOn_rpow_mul_exp_neg_div_Ioi (by positivity) (by positivity)
    · filter_upwards [Measure.ae_ne volume 0] with ξ hξ
      exact integral_rpow_mul_exp_neg_pi_div hα (norm_pos_iff.2 hξ)
  -- The Gaussian pairings agree for every `t > 0`.
  have h₃ : ∫ t in Ioi (0 : ℝ),
      ∫ x, (t ^ ((n - α) / 2 - 1) * Real.exp (-(π * ‖x‖ ^ 2 * t))) • φ x =
      ∫ t in Ioi (0 : ℝ),
        ∫ ξ, (t ^ (-(α / 2 + 1)) * Real.exp (-(π * ‖ξ‖ ^ 2 / t))) • 𝓕 φ ξ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    simp_rw [mul_smul]
    rw [integral_smul, integral_smul, integral_exp_smul_eq_integral_exp_smul_fourier φ ht,
      smul_smul, ← Real.rpow_add ht, ← hn]
    congr 2
    ring
  rw [← inv_mul_eq_inv_rieszPotentialConst hα hαn, mul_smul, h₂, ← h₃, ← h₁, smul_smul,
    inv_mul_cancel₀ hc₁₀, one_smul]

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
