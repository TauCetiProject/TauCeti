/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.Complex.Approximation.BernsteinEllipse
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Series
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Chebyshev coefficients of functions analytic on a Bernstein ellipse

If `f` is analytic on the open Bernstein ellipse `E_ρ` and bounded there by `M`, its Chebyshev
coefficients decay geometrically: `‖a₀‖ ≤ M` and `‖a_k‖ ≤ 2 M ρ⁻ᵏ` for `k ≥ 1`
(`TauCeti.norm_chebyshevCoeff_le_of_analyticOnEllipse`). The function `θ ↦ f (cos θ)` extends
to the strip `|Im θ| < log ρ`, which the cosine maps into `E_ρ`
(`Complex.cos_mem_bernsteinEllipse`), and the Chebyshev coefficients of `f` are, up to the factor
`c_k`, the Fourier coefficients of this `2π`-periodic function, which decay like `e^{-k δ}` for
every `δ < log ρ` (`TauCeti.norm_fourierCoeff_le_of_differentiableOn_strip`); letting `δ` tend to
`log ρ` gives the bound.

## Main statements

* `TauCeti.intervalIntegral_fourier_smul_eq_two_smul_of_symm`: against a function symmetric
  about `π`, the integral over `[0, 2π]` of a Fourier monomial is twice the cosine integral over
  `[0, π]`.
* `TauCeti.norm_chebyshevCoeff_le_of_differentiableOn_strip`: the coefficient bound
  `c_k M e^{-k δ}` from a bound on the closed strip `|Im z| ≤ δ`.
* `TauCeti.norm_chebyshevCoeff_le_of_analyticOnEllipse`: geometric decay of the Chebyshev
  coefficients of a function analytic and bounded on a Bernstein ellipse.

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, extended ed., SIAM (2019),
  Theorem 8.1, (8.1).

The proof follows B. Braams, `lean-NASC` (<https://github.com/bjbraams/lean-NASC>),
`NASC/Approximation/Chebyshev.lean` (`norm_chebyshevCoeff_le_of_analyticOnEllipse`,
`complex_cos_mem_bernsteinEllipse`, `fourierCoeffOn_cos_eq_half_period`), adapted to the strip
bound for Fourier coefficients and the Chebyshev coefficients of Tau Ceti.
-/

public section

open Real Filter Topology Set MeasureTheory

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Fourier monomials against a function symmetric about `π`.** If `h (2π - t) = h t` for every
`t` and `h` is interval integrable on `[0, π]`, then the integral of `h` against the Fourier
monomial `e_n` of period `2π` is `∫₀^{2π} e_n(t) h(t) dt = 2 ∫₀^π cos(n t) h(t) dt`. -/
theorem intervalIntegral_fourier_smul_eq_two_smul_of_symm {h : ℝ → E}
    (hh : ∀ t, h (2 * π - t) = h t) (hi : IntervalIntegrable h volume 0 π) (n : ℤ) :
    ∫ t in (0 : ℝ)..2 * π, AddCircle.fourier n (t : AddCircle (2 * π)) • h t =
      (2 : ℝ) • ∫ t in (0 : ℝ)..π, Real.cos (n * t) • h t := by
  set F : ℝ → E := fun t ↦ AddCircle.fourier n (t : AddCircle (2 * π)) • h t with hFdef
  -- The reflection `t ↦ 2π - t` carries `[0, π]` onto `[π, 2π]`.
  have hi' : IntervalIntegrable h volume π (2 * π) := by
    have := (hi.comp_sub_left (2 * π)).symm
    simp only [sub_zero, show 2 * π - π = π by ring, hh] at this
    exact this
  have hrefl : ∫ t in π..2 * π, F t = ∫ t in (0 : ℝ)..π, F (2 * π - t) := by
    rw [intervalIntegral.integral_comp_sub_left, sub_zero, show 2 * π - π = π by ring]
  -- `e_n(t) + e_n(2π - t) = 2 cos (n t)`.
  have hsum (t : ℝ) : F t + F (2 * π - t) = (2 * Real.cos (n * t)) • h t := by
    simp only [hFdef, hh, ← add_smul, AddCircle.fourier_coe_apply]
    rw [← Complex.coe_smul]
    congr 1
    have hexp : Complex.exp (2 * π * Complex.I * n * ((2 * π - t : ℝ) : ℂ) / (2 * π : ℝ)) =
        Complex.exp (-(n * t * Complex.I)) := by
      rw [show 2 * π * Complex.I * n * ((2 * π - t : ℝ) : ℂ) / (2 * π : ℝ) =
          -(n * t * Complex.I) + n * (2 * π * Complex.I) by push_cast; field_simp; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp, show 2 * π * Complex.I * n * (t : ℂ) / (2 * π : ℝ) = n * t * Complex.I by
      push_cast; field_simp]
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
    push_cast
    ring_nf
  have hF' : IntervalIntegrable (fun t ↦ F (2 * π - t)) volume 0 π := by
    have := ((hi'.fourier_smul (2 * π) n).comp_sub_left (2 * π)).symm
    simpa only [sub_self, show 2 * π - π = π by ring] using this
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.fourier_smul _ n)
    (hi'.fourier_smul _ n), hrefl, ← intervalIntegral.integral_add (hi.fourier_smul _ n) hF',
    ← intervalIntegral.integral_smul]
  exact intervalIntegral.integral_congr fun t _ ↦ by simpa only [smul_smul] using hsum t

/-- The Chebyshev coefficient `a_k` of a function `f` holomorphic and bounded by `M` on the strip
image: if `f ∘ cos` is holomorphic on the closed strip `|Im z| ≤ δ` and bounded there by `M`,
then `‖a_k‖ ≤ c_k M e^{-k δ}`, with `c₀ = 1` and `c_k = 2` for `k ≥ 1`. -/
theorem norm_chebyshevCoeff_le_of_differentiableOn_strip {f : ℂ → ℂ} {δ M : ℝ} (hδ : 0 ≤ δ)
    (hf : DifferentiableOn ℂ (fun z ↦ f (Complex.cos z)) {z | |z.im| ≤ δ})
    (hM : ∀ z : ℂ, |z.im| ≤ δ → ‖f (Complex.cos z)‖ ≤ M) (k : ℕ) :
    ‖chebyshevCoeff (fun x : ℝ ↦ f x) k‖ ≤
      (if k = 0 then 1 else 2) * (M * Real.exp (-(k * δ))) := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  set g : ℂ → ℂ := fun z ↦ f (Complex.cos z)
  have hper : Function.Periodic (fun t : ℝ ↦ g t) (2 * π) := fun t ↦ by
    simp only [g, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.cos_add_two_pi]
  -- `F` is `θ ↦ f (cos θ)` on the circle of length `2π`.
  set F : AddCircle (2 * π) → ℂ := hper.lift
  have hFg (x : ℝ) : F x = g x := hper.lift_coe x
  have hb := norm_fourierCoeff_le_of_differentiableOn_strip hδ hFg
    (fun z _ ↦ by simp only [g, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.cos_add_two_pi])
    hf hM (k : ℤ)
  -- The integrand `θ ↦ f (cos θ)` is continuous and symmetric about `π`.
  have hcont : Continuous fun t : ℝ ↦ f (Real.cos t) := by
    have := hf.continuousOn.comp_continuous Complex.continuous_ofReal fun t ↦ by simpa using hδ
    simpa only [g, Function.comp_def, Complex.ofReal_cos] using this
  have hsymm (t : ℝ) : f (Real.cos (2 * π - t)) = f (Real.cos t) := by
    rw [Real.cos_two_pi_sub]
  -- The Fourier coefficient is `π⁻¹ ∫₀^π cos (k θ) f (cos θ) dθ`.
  have hcoeff : AddCircle.fourierCoeff F k =
      π⁻¹ • ∫ θ in (0 : ℝ)..π, Real.cos (k * θ) • f (Real.cos θ) := by
    rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
    simp_rw [hFg, g, ← Complex.ofReal_cos]
    rw [intervalIntegral_fourier_smul_eq_two_smul_of_symm hsymm (hcont.intervalIntegrable _ _),
      Int.cast_neg, Int.cast_natCast]
    simp_rw [neg_mul, Real.cos_neg]
    rw [smul_smul]
    congr 1
    field_simp
  have hexp : 2 * π * |((k : ℤ) : ℝ)| * δ / (2 * π) = k * δ := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k)]
    field_simp
  rw [hexp] at hb
  rw [chebyshevCoeff_def, div_eq_mul_inv, ← smul_smul, ← hcoeff, norm_smul]
  gcongr
  split_ifs <;> simp

/-- **Chebyshev coefficients of a function analytic on a Bernstein ellipse** (Trefethen,
Theorem 8.1). If `f` is analytic on the open Bernstein ellipse `E_ρ`, `ρ > 1`, and bounded there by
`M`, then its Chebyshev coefficients on `[-1, 1]` satisfy `‖a₀‖ ≤ M` and `‖a_k‖ ≤ 2 M / ρᵏ` for
`k ≥ 1`. -/
theorem norm_chebyshevCoeff_le_of_analyticOnEllipse {f : ℂ → ℂ} {ρ M : ℝ} (hρ : 1 < ρ)
    (hf : AnalyticOnNhd ℂ f (bernsteinEllipse ρ))
    (hM : ∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M) :
    ‖chebyshevCoeff (fun x : ℝ => f x) 0‖ ≤ M ∧
      ∀ k, 1 ≤ k → ‖chebyshevCoeff (fun x : ℝ => f x) k‖ ≤ 2 * M / ρ ^ k := by
  have hρ0 : 0 < ρ := one_pos.trans hρ
  have hlog : 0 < Real.log ρ := Real.log_pos hρ
  -- For `0 ≤ δ < log ρ` the closed strip `|Im z| ≤ δ` is mapped by the cosine into `E_ρ`.
  have hδ (k : ℕ) {δ : ℝ} (hδ : δ ∈ Ico 0 (Real.log ρ)) :
      ‖chebyshevCoeff (fun x : ℝ ↦ f x) k‖ ≤
        (if k = 0 then 1 else 2) * (M * Real.exp (-(k * δ))) := by
    have hmem (z : ℂ) (hz : |z.im| ≤ δ) : Complex.cos z ∈ bernsteinEllipse ρ :=
      Complex.cos_mem_bernsteinEllipse hρ0 (hz.trans_lt hδ.2)
    exact norm_chebyshevCoeff_le_of_differentiableOn_strip hδ.1
      (hf.differentiableOn.comp Complex.differentiable_cos.differentiableOn fun z hz ↦
        hmem z hz) (fun z hz ↦ hM _ (hmem z hz)) k
  -- Let `δ` tend to `log ρ` from below.
  have hlim (k : ℕ) : ‖chebyshevCoeff (fun x : ℝ ↦ f x) k‖ ≤
      (if k = 0 then 1 else 2) * (M * (ρ ^ k)⁻¹) := by
    have hcont : Continuous fun δ : ℝ ↦ (if k = 0 then 1 else 2) * (M * Real.exp (-(k * δ))) := by
      fun_prop
    have ht : Tendsto (fun δ : ℝ ↦ (if k = 0 then 1 else 2) * (M * Real.exp (-(k * δ))))
        (𝓝[<] Real.log ρ) (𝓝 ((if k = 0 then 1 else 2) * (M * Real.exp (-(k * Real.log ρ))))) :=
      (hcont.tendsto _).mono_left nhdsWithin_le_nhds
    have hpow : (ρ ^ k)⁻¹ = Real.exp (-(k * Real.log ρ)) := by
      rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hρ0]
    rw [hpow]
    refine ge_of_tendsto ht ?_
    filter_upwards [Ico_mem_nhdsLT hlog] with δ hδ' using hδ k hδ'
  refine ⟨by simpa using hlim 0, fun k hk ↦ ?_⟩
  have := hlim k
  simp only [show k ≠ 0 by omega, ↓reduceIte] at this
  rwa [mul_div_assoc, div_eq_mul_inv]

end TauCeti
