/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Series
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Chebyshev coefficients via Fourier coefficients

The Chebyshev coefficients of `f` are, up to a factor `c_k`, the Fourier coefficients of the
`2π`-periodic function `θ ↦ f (cos θ)`. If this composition is holomorphic and bounded by `M`
on the closed strip `|Im θ| ≤ δ`, the Fourier strip estimate gives `‖a_k‖ ≤ c_k M e^{-k δ}`.
For a function analytic and bounded on the Bernstein ellipse `E_ρ`, the cosine maps every such
strip with `δ < log ρ` into `E_ρ`, so this estimate applies up to that limiting width.

## Main statements

* `TauCeti.chebyshevCoeff_eq_smul_fourierCoeff`: the Chebyshev coefficient `a_k` of `f` is
  `c_k` times the `k`-th Fourier coefficient of `θ ↦ f (cos θ)` on the circle of length `2π`.
* `TauCeti.norm_chebyshevCoeff_le_of_differentiableOn_strip`: the coefficient bound
  `c_k M e^{-k δ}` from a bound on the closed strip `|Im z| ≤ δ`.

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, extended ed., SIAM (2019),
  Theorem 8.1, (8.1).

The proof follows B. Braams, `lean-NASC` (<https://github.com/bjbraams/lean-NASC>),
`NASC/Approximation/Chebyshev.lean` (`norm_chebyshevCoeff_le_of_analyticOnEllipse`,
`complex_cos_mem_bernsteinEllipse`, `fourierCoeffOn_cos_eq_half_period`), adapted to the strip
bound for Fourier coefficients and the Chebyshev coefficients of Tau Ceti.
-/

public section

open Real MeasureTheory

namespace TauCeti

local instance chebyshevAnalyticTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- **Chebyshev coefficients as Fourier coefficients.** If `F` is the function
`θ ↦ f (cos θ)` on the circle of length `2π` and this composition is interval integrable on
`[0, π]`, then the Chebyshev coefficient `a_k` of `f` is `c_k` times the `k`-th Fourier
coefficient of `F`, with `c₀ = 1` and `c_k = 2` for `k ≥ 1`.
The functions may take values in any complex normed space. -/
theorem chebyshevCoeff_eq_smul_fourierCoeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℝ → E} {F : AddCircle (2 * π) → E}
    (hF : ∀ x : ℝ, F x = f (Real.cos x))
    (hi : IntervalIntegrable (fun θ ↦ f (Real.cos θ)) volume 0 π) (k : ℕ) :
    chebyshevCoeff f k = (if k = 0 then (1 : ℝ) else 2) • AddCircle.fourierCoeff F k := by
  have hsymm (t : ℝ) : f (Real.cos (2 * π - t)) = f (Real.cos t) := by
    rw [Real.cos_two_pi_sub]
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
  simp_rw [hF]
  rw [intervalIntegral_fourier_smul_eq_two_smul_of_symm hsymm hi, Int.cast_neg, Int.cast_natCast]
  simp_rw [neg_mul, Real.cos_neg]
  rw [chebyshevCoeff_def, smul_smul, smul_smul]
  congr 1
  field_simp

/-- The Chebyshev coefficient `a_k` of a function `f` holomorphic and bounded by `M` on the strip
image: if `f ∘ cos` is holomorphic on the closed strip `|Im z| ≤ δ` and bounded there by `M`,
then `‖a_k‖ ≤ c_k M e^{-k δ}`, with `c₀ = 1` and `c_k = 2` for `k ≥ 1`. -/
theorem norm_chebyshevCoeff_le_of_differentiableOn_strip {f : ℂ → ℂ} {δ M : ℝ} (hδ : 0 ≤ δ)
    (hf : DifferentiableOn ℂ (fun z ↦ f (Complex.cos z)) {z | |z.im| ≤ δ})
    (hM : ∀ z : ℂ, |z.im| ≤ δ → ‖f (Complex.cos z)‖ ≤ M) (k : ℕ) :
    ‖chebyshevCoeff (fun x : ℝ ↦ f x) k‖ ≤
      (if k = 0 then 1 else 2) * (M * Real.exp (-(k * δ))) := by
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
  -- The integrand `θ ↦ f (cos θ)` is continuous.
  have hcont : Continuous fun t : ℝ ↦ f (Real.cos t) := by
    have := hf.continuousOn.comp_continuous Complex.continuous_ofReal fun t ↦ by simpa using hδ
    simpa only [g, Function.comp_def, Complex.ofReal_cos] using this
  have hexp : 2 * π * |((k : ℤ) : ℝ)| * δ / (2 * π) = k * δ := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k)]
    field_simp
  rw [hexp] at hb
  rw [chebyshevCoeff_eq_smul_fourierCoeff (f := fun x : ℝ ↦ f x)
    (fun x ↦ (hFg x).trans (by simp only [g, Complex.ofReal_cos])) (hcont.intervalIntegrable _ _),
    norm_smul]
  gcongr
  split_ifs <;> simp

end TauCeti
