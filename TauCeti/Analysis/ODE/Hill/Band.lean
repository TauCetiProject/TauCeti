/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Hill.Floquet
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.ODE.Hill.Discriminant
import TauCeti.Analysis.ODE.Hill.Variation

/-!
# The discriminant of Hill's equation on the real axis

Let `Q : ℝ → ℝ` be continuous and let `Δ(λ) = w_I(π, λ) + w_II′(π, λ)` be the discriminant of
Hill's equation `w′′ + (λ + Q(x)) w = 0` (`TauCeti.hillDiscriminant`). For real `λ` it is real,
and the set where `|Δ(λ)| ≤ 2` is the union of the bands of stability. This file proves the
monotonicity statements that turn the bands into a spectral picture: `Δ′` does not vanish on an
open band, at a critical point on the level `Δ = 2` (resp. `-2`) the second derivative is negative
(resp. positive), and `Δ(λ) → +∞` as `λ → -∞`. These are the inputs from which the periodic and
antiperiodic eigenvalues (the roots of `Δ ∓ 2`) are counted and interlaced. Periodicity of `Q` is
not used.

## Main results

* `TauCeti.hillWII_pi_re_mul_deriv_hillDiscriminant_re_neg`: for real `λ` with `|Δ(λ)| < 2`,
  `w_II(π, λ) Δ′(λ) < 0`; in particular `Δ′(λ) ≠ 0`
  (`TauCeti.deriv_hillDiscriminant_ne_zero_of_norm_lt_two`).
* `TauCeti.hillMonodromy_eq_smul_of_deriv_hillDiscriminant_eq_zero`: for real `λ` with
  `Δ(λ) = ±2` and `Δ′(λ) = 0`, the monodromy matrix is `±I`.
* `TauCeti.deriv_hillDiscriminant_eq_zero_of_hillMonodromy_eq_smul`: conversely, where the
  monodromy matrix is scalar, `Δ′(λ) = 0`.
* `TauCeti.iteratedDeriv_two_hillDiscriminant_of_hillMonodromy_eq_smul`: where the monodromy
  matrix is `s I`, `Δ′′(λ) = -2s (∫₀^π w_I² ∫₀^π w_II² - (∫₀^π w_I w_II)²)`.
* `TauCeti.iteratedDeriv_two_hillDiscriminant_re_neg`,
  `TauCeti.iteratedDeriv_two_hillDiscriminant_re_pos`: for real `λ` with `Δ′(λ) = 0`,
  `Δ′′(λ) < 0` if `Δ(λ) = 2` and `Δ′′(λ) > 0` if `Δ(λ) = -2`.
* `TauCeti.tendsto_hillDiscriminant_re_atBot_atTop`: `Δ(λ) → +∞` as `λ → -∞`.
* `TauCeti.hillDiscriminant_band`: the four statements together.

## Implementation notes

The first three statements come from the variation formula `TauCeti.deriv_hillDiscriminant`, which
writes `Δ′(λ) = -∫₀^π F` with `F = b w_I² + (d - a) w_I w_II - c w_II²`, where
`a, b, c, d` are the entries of the monodromy matrix. For real `λ`, the unit Wronskian
`ad - bc = 1` gives `4bF = (2b w_I + (d - a) w_II)² + (4 - Δ²) w_II²`, so `F` has the sign of
`b` on an open band, and on `Δ = ±2` a vanishing `Δ′` forces `b = c = 0` and `a = d`. There the
`λ`-derivatives of the entries (`TauCeti.hasDerivAt_hillWI` and its companions) and of `Δ`
(`TauCeti.hasDerivAt_hillDiscriminant`) give `Δ′′`, whose
sign is that of a Gram determinant. The limit at `-∞` is the growth bound
`TauCeti.norm_hillDiscriminant_sub_two_mul_cos_le` with `2 cos(π √λ) = 2 cosh(π √-λ)`.

## References

* B. M. Levitan, I. S. Sargsjan, *Sturm–Liouville and Dirac Operators*, Mathematics and its
  Applications (Soviet Series) 59, Kluwer, 1991, §1.4, proof of Theorem 1.4.1, pp. 18–21.
* NIST Digital Library of Mathematical Functions, §28.29, <https://dlmf.nist.gov/28.29>.
-/

public section

open Filter Set MeasureTheory
open scoped Real

namespace TauCeti

variable {Q : ℝ → ℝ}

/-- For real `λ` the basic solutions, their derivatives, the discriminant and its derivative
are real. The data are returned as real functions, with the unit Wronskian and the variation
formula restated in real terms. -/
private theorem exists_real_hillData (hQ : Continuous Q) (lam : ℝ) :
    ∃ f g f' g' : ℝ → ℝ, (∀ x, hillWI Q lam x = f x) ∧ (∀ x, hillWII Q lam x = g x) ∧
      (∀ x, deriv (hillWI Q lam) x = f' x) ∧ (∀ x, deriv (hillWII Q lam) x = g' x) ∧
      Continuous f ∧ Continuous g ∧ (∀ x, f x * g' x - f' x * g x = 1) ∧
      hillDiscriminant Q lam = ↑(f π + g' π) ∧
      deriv (hillDiscriminant Q) lam =
        ↑(-∫ x in (0 : ℝ)..π,
          (g π * f x ^ 2 + (g' π - f π) * f x * g x - f' π * g x ^ 2)) := by
  have re_eq {z : ℂ} (h : z.im = 0) : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h])
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, ∀ x, hillWI Q lam x = f x :=
    ⟨_, fun x ↦ re_eq (hillWI_ofReal_im hQ lam x)⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ x, hillWII Q lam x = g x :=
    ⟨_, fun x ↦ re_eq (hillWII_ofReal_im hQ lam x)⟩
  obtain ⟨f', hf'⟩ : ∃ f' : ℝ → ℝ, ∀ x, deriv (hillWI Q lam) x = f' x :=
    ⟨_, fun x ↦ re_eq (deriv_hillWI_ofReal_im hQ lam x)⟩
  obtain ⟨g', hg'⟩ : ∃ g' : ℝ → ℝ, ∀ x, deriv (hillWII Q lam) x = g' x :=
    ⟨_, fun x ↦ re_eq (deriv_hillWII_ofReal_im hQ lam x)⟩
  refine ⟨f, g, f', g', hf, hg, hf', hg',
    (Complex.continuous_re.comp (isHillSolution_hillWI Q lam).continuous).congr
      fun x ↦ by simp [hf],
    (Complex.continuous_re.comp (isHillSolution_hillWII Q lam).continuous).congr
      fun x ↦ by simp [hg], fun x ↦ ?_, ?_, ?_⟩
  · have h := hillWI_mul_deriv_hillWII_sub hQ lam x
    rw [hf, hg, hf', hg'] at h
    exact_mod_cast h
  · rw [hillDiscriminant_def, hf, hg']
    push_cast
    ring
  · rw [deriv_hillDiscriminant hQ]
    simp only [hf, hg, hf', hg']
    rw [Complex.ofReal_neg, ← intervalIntegral.integral_ofReal]
    congr 1
    exact intervalIntegral.integral_congr fun x _ ↦ by push_cast; ring

/-- A nonzero real combination `p w_I + r w_II` of the basic solutions at real `λ` has
`∫₀^π (p w_I + r w_II)² > 0`. -/
private theorem integral_sq_pos {lam : ℝ} (hQ : Continuous Q) {f g : ℝ → ℝ}
    (hf : ∀ x, hillWI Q lam x = f x) (hg : ∀ x, hillWII Q lam x = g x) {p r : ℝ}
    (hpr : p ≠ 0 ∨ r ≠ 0) : 0 < ∫ x in (0 : ℝ)..π, (p * f x + r * g x) ^ 2 := by
  set w := (p : ℂ) • hillWI Q lam + (r : ℂ) • hillWII Q lam
  have hw : IsHillSolution Q lam w :=
    ((isHillSolution_hillWI Q lam).smul _).add ((isHillSolution_hillWII Q lam).smul _)
  have hw0 : w ≠ 0 := by
    intro h
    have h0 : w 0 = p := by simp [w, hillWI_zero hQ, hillWII_zero]
    have h1 : deriv w 0 = r := deriv_smul_hillWI_add_smul_hillWII_zero hQ p r
    rw [h] at h0 h1
    simp only [Pi.zero_apply, eq_comm, Complex.ofReal_eq_zero] at h0
    simp only [Pi.zero_def, deriv_const', eq_comm, Complex.ofReal_eq_zero] at h1
    exact hpr.elim (· h0) (· h1)
  refine (hw.integral_norm_sq_pos hQ hw0 Real.pi_pos).trans_eq
    (intervalIntegral.integral_congr fun x _ ↦ ?_)
  simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf, hg]
  rw [show (p : ℂ) * f x + r * g x = ((p * f x + r * g x : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- If `∫₀^π F = 0` and `(p w_I + r w_II)² = k F` pointwise for real `λ`, then `p = r = 0`. -/
private theorem eq_zero_and_eq_zero_of_sq_eq_const_mul {lam : ℝ} (hQ : Continuous Q)
    {f g : ℝ → ℝ} (hf : ∀ x, hillWI Q lam x = f x) (hg : ∀ x, hillWII Q lam x = g x)
    {F : ℝ → ℝ} (hF : ∫ x in (0 : ℝ)..π, F x = 0) {p r k : ℝ}
    (h : ∀ x, (p * f x + r * g x) ^ 2 = k * F x) : p = 0 ∧ r = 0 := by
  by_contra! hne
  refine (integral_sq_pos hQ hf hg (p := p) (r := r) (not_and_or.1 fun h ↦ hne h.1 h.2)).ne' ?_
  rw [intervalIntegral.integral_congr fun x _ ↦ h x, intervalIntegral.integral_const_mul, hF,
    mul_zero]

/-- `∫ (p f + r g)² = p² ∫ f² + 2pr ∫ fg + r² ∫ g²` for continuous `f`, `g`. -/
private theorem integral_add_sq {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (p r : ℝ) :
    ∫ x in (0 : ℝ)..π, (p * f x + r * g x) ^ 2 =
      p ^ 2 * (∫ x in (0 : ℝ)..π, f x ^ 2) + 2 * p * r * (∫ x in (0 : ℝ)..π, f x * g x) +
        r ^ 2 * ∫ x in (0 : ℝ)..π, g x ^ 2 := by
  have i1 : IntervalIntegrable (fun x ↦ p ^ 2 * f x ^ 2) volume 0 π :=
    (by fun_prop : Continuous fun x ↦ p ^ 2 * f x ^ 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x ↦ 2 * p * r * (f x * g x)) volume 0 π :=
    (by fun_prop : Continuous fun x ↦ 2 * p * r * (f x * g x)).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun x ↦ r ^ 2 * g x ^ 2) volume 0 π :=
    (by fun_prop : Continuous fun x ↦ r ^ 2 * g x ^ 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr (g := fun x ↦
      p ^ 2 * f x ^ 2 + 2 * p * r * (f x * g x) + r ^ 2 * g x ^ 2) fun x _ ↦ by ring,
    intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

/-! ### The open bands -/

/-- **Monotonicity on the bands.** For continuous `Q` and real `λ` with `|Δ(λ)| < 2`,
`w_II(π, λ) Δ′(λ) < 0`: on an open band `Δ′` does not vanish and has the sign opposite to that
of `w_II(π)`. -/
theorem hillWII_pi_re_mul_deriv_hillDiscriminant_re_neg (hQ : Continuous Q) {lam : ℝ}
    (h : ‖hillDiscriminant Q lam‖ < 2) :
    (hillWII Q lam π).re * (deriv (hillDiscriminant Q) lam).re < 0 := by
  obtain ⟨f, g, f', g', -, hg, -, -, hfc, hgc, hW, hΔ, hΔ'⟩ := exists_real_hillData hQ lam
  rw [hg, hΔ', Complex.ofReal_re, Complex.ofReal_re, mul_neg, neg_lt_zero,
    ← intervalIntegral.integral_const_mul]
  rw [hΔ, Complex.norm_real, Real.norm_eq_abs] at h
  have h4 : 0 < 4 - (f π + g' π) ^ 2 := by nlinarith [abs_lt.1 h]
  have hb : g π ≠ 0 := by
    intro hb
    have := hW π
    rw [hb] at this
    nlinarith [sq_nonneg (f π - g' π)]
  refine intervalIntegral.intervalIntegral_pos_of_pos
    (Continuous.intervalIntegrable (by fun_prop) _ _) (fun x ↦ ?_) Real.pi_pos
  have key : 4 * (g π * (g π * f x ^ 2 + (g' π - f π) * f x * g x - f' π * g x ^ 2)) =
      (2 * g π * f x + (g' π - f π) * g x) ^ 2 + (4 - (f π + g' π) ^ 2) * g x ^ 2 := by
    linear_combination (4 * g x ^ 2) * hW π
  rcases eq_or_ne (g x) 0 with hgx | hgx
  · have hfx : f x ≠ 0 := by
      intro hfx
      have := hW x
      rw [hfx, hgx] at this
      norm_num at this
    rw [hgx] at key ⊢
    nlinarith [sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hb) hfx)]
  · nlinarith [sq_nonneg (2 * g π * f x + (g' π - f π) * g x),
      mul_pos h4 (sq_pos_of_ne_zero hgx)]

/-- For continuous `Q` and real `λ` with `|Δ(λ)| < 2`, `Δ′(λ) ≠ 0`. -/
theorem deriv_hillDiscriminant_ne_zero_of_norm_lt_two (hQ : Continuous Q) {lam : ℝ}
    (h : ‖hillDiscriminant Q lam‖ < 2) : deriv (hillDiscriminant Q) lam ≠ 0 := fun h0 ↦ by
  simpa [h0] using hillWII_pi_re_mul_deriv_hillDiscriminant_re_neg hQ h

/-! ### Critical points on `Δ = ±2` -/

/-- **Critical band edges.** For continuous `Q` and real `λ`, if `Δ(λ) = ±2` and `Δ′(λ) = 0`, the
monodromy matrix is `±I`: every solution `w` has `w(π) = ±w(0)` and `w′(π) = ±w′(0)`, so every
solution is `π`-periodic (resp. `π`-antiperiodic) when `Q` is `π`-periodic. -/
theorem hillMonodromy_eq_smul_of_deriv_hillDiscriminant_eq_zero (hQ : Continuous Q) {lam : ℝ}
    (h : hillDiscriminant Q lam ^ 2 = 4) (hd : deriv (hillDiscriminant Q) lam = 0) :
    hillMonodromy Q lam = (hillDiscriminant Q lam / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨f, g, f', g', hf, hg, hf', hg', hfc, hgc, hW, hΔ, hΔ'⟩ := exists_real_hillData hQ lam
  rw [hΔ] at h ⊢
  have h' : (f π + g' π) ^ 2 = 4 := by exact_mod_cast h
  rw [hΔ', Complex.ofReal_eq_zero, neg_eq_zero] at hd
  -- `4 w_II(π) F` and `-4 w_I′(π) F` are squares, so both vanish identically.
  have hb : 2 * g π = 0 ∧ g' π - f π = 0 :=
    eq_zero_and_eq_zero_of_sq_eq_const_mul hQ hf hg hd (k := 4 * g π) fun x ↦ by
      linear_combination (g x ^ 2) * h' - (4 * g x ^ 2) * hW π
  have hc : 2 * f' π = 0 :=
    (eq_zero_and_eq_zero_of_sq_eq_const_mul hQ hf hg hd (p := -(g' π - f π)) (k := -4 * f' π)
      fun x ↦ by linear_combination (f x ^ 2) * h' - (4 * f x ^ 2) * hW π).2
  have hb' : g π = 0 := by linarith [hb.1]
  have hc' : f' π = 0 := by linarith
  have had : g' π = f π := by linarith [hb.2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hillMonodromy_def, hf, hg, hf', hg', hb', hc', had]

/-- Where the monodromy matrix is scalar, `Δ′(λ) = 0`, for any complex `λ`. This is the converse
of `TauCeti.hillMonodromy_eq_smul_of_deriv_hillDiscriminant_eq_zero`. -/
theorem deriv_hillDiscriminant_eq_zero_of_hillMonodromy_eq_smul (hQ : Continuous Q) {lam s : ℂ}
    (hM : hillMonodromy Q lam = s • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    deriv (hillDiscriminant Q) lam = 0 := by
  have hM' i j := congrFun (congrFun hM i) j
  simp only [hillMonodromy_def] at hM'
  have e00 : hillWI Q lam π = s := by simpa using hM' 0 0
  have e01 : hillWII Q lam π = 0 := by simpa using hM' 0 1
  have e10 : deriv (hillWI Q lam) π = 0 := by simpa using hM' 1 0
  have e11 : deriv (hillWII Q lam) π = s := by simpa using hM' 1 1
  rw [(hasDerivAt_hillDiscriminant hQ lam).deriv, e00, e01, e10, e11]
  ring

/-- The calculus behind `Δ′′` where `M(λ) = s I`. Let `A, B, C, D` be entire functions with
`AD - CB = 1` whose derivatives are `A′ = AK - BI`, `B′ = AJ - BK`, `C′ = CK - DI`,
`D′ = CJ - DK` (the entries of the monodromy matrix and the integrals of `w_I², w_I w_II, w_II²`).
Then `I, K, J` are combinations of `A, B, C, D` and their derivatives, hence differentiable, and
where `A = D = s`, `B = C = 0`, `((A - D) K - B I + C J)′ = -2s (IJ - K²)`. -/
private theorem hasDerivAt_sub_mul_sub_mul_add_mul {A B C D I K J : ℂ → ℂ} {lam s : ℂ}
    (eA : ∀ μ, HasDerivAt A (A μ * K μ - B μ * I μ) μ)
    (eB : ∀ μ, HasDerivAt B (A μ * J μ - B μ * K μ) μ)
    (eC : ∀ μ, HasDerivAt C (C μ * K μ - D μ * I μ) μ)
    (eD : ∀ μ, HasDerivAt D (C μ * J μ - D μ * K μ) μ) (hW : ∀ μ, A μ * D μ - C μ * B μ = 1)
    (hA : A lam = s) (hB : B lam = 0) (hC : C lam = 0) (hD : D lam = s) :
    HasDerivAt (fun μ ↦ (A μ - D μ) * K μ - B μ * I μ + C μ * J μ)
      (-2 * s * (I lam * J lam - K lam ^ 2)) lam := by
  have dA : Differentiable ℂ A := fun μ ↦ (eA μ).differentiableAt
  have dB : Differentiable ℂ B := fun μ ↦ (eB μ).differentiableAt
  have dC : Differentiable ℂ C := fun μ ↦ (eC μ).differentiableAt
  have dD : Differentiable ℂ D := fun μ ↦ (eD μ).differentiableAt
  have hI : I = fun μ ↦ C μ * deriv A μ - A μ * deriv C μ := funext fun μ ↦ by
    rw [(eA μ).deriv, (eC μ).deriv]
    linear_combination (-I μ) * hW μ
  have hK : K = fun μ ↦ D μ * deriv A μ - B μ * deriv C μ := funext fun μ ↦ by
    rw [(eA μ).deriv, (eC μ).deriv]
    linear_combination (-K μ) * hW μ
  have hJ : J = fun μ ↦ D μ * deriv B μ - B μ * deriv D μ := funext fun μ ↦ by
    rw [(eB μ).deriv, (eD μ).deriv]
    linear_combination (-J μ) * hW μ
  have dI : DifferentiableAt ℂ I lam := by
    rw [hI]
    exact ((dC lam).mul (dA.deriv lam)).sub ((dA lam).mul (dC.deriv lam))
  have dK : DifferentiableAt ℂ K lam := by
    rw [hK]
    exact ((dD lam).mul (dA.deriv lam)).sub ((dB lam).mul (dC.deriv lam))
  have dJ : DifferentiableAt ℂ J lam := by
    rw [hJ]
    exact ((dD lam).mul (dB.deriv lam)).sub ((dB lam).mul (dD.deriv lam))
  refine ((((eA lam).sub (eD lam)).mul dK.hasDerivAt).sub ((eB lam).mul dI.hasDerivAt)).add
    ((eC lam).mul dJ.hasDerivAt) |>.congr_deriv ?_
  simp only [Pi.sub_apply, hA, hB, hC, hD]
  ring

/-- **The second derivative of the discriminant where `M(λ) = s I`.** For continuous `Q`, if
the monodromy matrix at `λ` is `s I`, then
`Δ′′(λ) = -2s (∫₀^π w_I² ∫₀^π w_II² - (∫₀^π w_I w_II)²)`. -/
theorem iteratedDeriv_two_hillDiscriminant_of_hillMonodromy_eq_smul (hQ : Continuous Q)
    {lam s : ℂ} (hM : hillMonodromy Q lam = s • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    iteratedDeriv 2 (hillDiscriminant Q) lam =
      -2 * s * ((∫ x in (0 : ℝ)..π, hillWI Q lam x ^ 2) * (∫ x in (0 : ℝ)..π, hillWII Q lam x ^ 2) -
        (∫ x in (0 : ℝ)..π, hillWI Q lam x * hillWII Q lam x) ^ 2) := by
  -- `Δ′ = (A - D) K - B I + C J` in terms of the entries `A, B, C, D` of the monodromy matrix and
  -- the integrals `I, K, J` of `w_I², w_I w_II, w_II²`.
  have hM' i j := congrFun (congrFun hM i) j
  simp only [hillMonodromy_def] at hM'
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    funext fun μ ↦ (hasDerivAt_hillDiscriminant hQ μ).deriv,
    (hasDerivAt_sub_mul_sub_mul_add_mul (hasDerivAt_hillWI hQ · π) (hasDerivAt_hillWII hQ · π)
      (hasDerivAt_deriv_hillWI hQ · π) (hasDerivAt_deriv_hillWII hQ · π)
      (hillWI_mul_deriv_hillWII_sub hQ · π) (by simpa using hM' 0 0) (by simpa using hM' 0 1)
      (by simpa using hM' 1 0) (by simpa using hM' 1 1)).deriv]

/-- For real `λ` with `Δ(λ) = ±2` and `Δ′(λ) = 0`, `Δ′′(λ) = -Δ(λ) G` with `G > 0` real. -/
private theorem exists_iteratedDeriv_two_hillDiscriminant_eq (hQ : Continuous Q) {lam : ℝ}
    (h : hillDiscriminant Q lam ^ 2 = 4) (hd : deriv (hillDiscriminant Q) lam = 0) :
    ∃ G : ℝ, 0 < G ∧
      iteratedDeriv 2 (hillDiscriminant Q) lam = -hillDiscriminant Q lam * G := by
  obtain ⟨f, g, f', g', hf, hg, -, -, hfc, hgc, -, -, -⟩ := exists_real_hillData hQ lam
  -- `∫ w_I² > 0` and `∫ w_I² (∫ w_I² ∫ w_II² - (∫ w_I w_II)²) = ∫ (b w_I - a w_II)² > 0`, with
  -- `a = ∫ w_I²`, `b = ∫ w_I w_II` (strict Cauchy–Schwarz).
  have ha : 0 < ∫ x in (0 : ℝ)..π, f x ^ 2 := by
    simpa [integral_add_sq hfc hgc] using integral_sq_pos hQ hf hg (p := 1) (r := 0) (by simp)
  have hG := integral_sq_pos hQ hf hg (p := ∫ x in (0 : ℝ)..π, f x * g x)
    (r := -∫ x in (0 : ℝ)..π, f x ^ 2) (Or.inr (neg_ne_zero.2 ha.ne'))
  rw [integral_add_sq hfc hgc] at hG
  refine ⟨(∫ x in (0 : ℝ)..π, f x ^ 2) * (∫ x in (0 : ℝ)..π, g x ^ 2) -
    (∫ x in (0 : ℝ)..π, f x * g x) ^ 2, pos_of_mul_pos_right (a := ∫ x in (0 : ℝ)..π, f x ^ 2)
      (by linarith) ha.le, ?_⟩
  rw [iteratedDeriv_two_hillDiscriminant_of_hillMonodromy_eq_smul hQ
    (hillMonodromy_eq_smul_of_deriv_hillDiscriminant_eq_zero hQ h hd)]
  simp only [hf, hg, ← Complex.ofReal_pow, ← Complex.ofReal_mul, intervalIntegral.integral_ofReal]
  push_cast
  ring

/-- For continuous `Q` and real `λ` with `Δ(λ) = 2` and `Δ′(λ) = 0`, `Δ′′(λ) < 0` (the
second-derivative condition for a strict local maximum of `Δ` on `ℝ`). -/
theorem iteratedDeriv_two_hillDiscriminant_re_neg (hQ : Continuous Q) {lam : ℝ}
    (h : hillDiscriminant Q lam = 2) (hd : deriv (hillDiscriminant Q) lam = 0) :
    (iteratedDeriv 2 (hillDiscriminant Q) lam).re < 0 := by
  obtain ⟨G, hG, hΔ''⟩ :=
    exists_iteratedDeriv_two_hillDiscriminant_eq hQ (by rw [h]; norm_num) hd
  rw [hΔ'', h]
  simpa using hG

/-- For continuous `Q` and real `λ` with `Δ(λ) = -2` and `Δ′(λ) = 0`, `Δ′′(λ) > 0` (the
second-derivative condition for a strict local minimum of `Δ` on `ℝ`). -/
theorem iteratedDeriv_two_hillDiscriminant_re_pos (hQ : Continuous Q) {lam : ℝ}
    (h : hillDiscriminant Q lam = -2) (hd : deriv (hillDiscriminant Q) lam = 0) :
    0 < (iteratedDeriv 2 (hillDiscriminant Q) lam).re := by
  obtain ⟨G, hG, hΔ''⟩ :=
    exists_iteratedDeriv_two_hillDiscriminant_eq hQ (by rw [h]; norm_num) hd
  rw [hΔ'', h]
  simpa using hG

/-! ### The limit at `-∞` -/

/-- For continuous `Q`, `Δ(λ) → +∞` as `λ → -∞` through the reals. -/
theorem tendsto_hillDiscriminant_re_atBot_atTop (hQ : Continuous Q) :
    Tendsto (fun lam : ℝ ↦ (hillDiscriminant Q lam).re) atBot atTop := by
  obtain ⟨C, -, hC⟩ := norm_hillDiscriminant_sub_two_mul_cos_le hQ
  have hsqrt : Tendsto (fun lam : ℝ ↦ √(-lam)) atBot atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_neg_atBot_atTop
  refine tendsto_atTop_mono' atBot ?_ hsqrt
  filter_upwards [hsqrt.eventually_ge_atTop (max 1 (2 * C))] with lam hlam
  set t := √(-lam) with t_def
  have ht : 1 ≤ t := le_of_max_le_left hlam
  have htC : 2 * C ≤ t := le_of_max_le_right hlam
  have hlam0 : lam ≤ 0 := by
    have := Real.sqrt_pos.1 (lt_of_lt_of_le one_pos ht)
    linarith
  have hnorm : 1 ≤ ‖(lam : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hlam0, ← Real.sq_sqrt (by linarith :
      0 ≤ -lam)]
    nlinarith
  have h := hC lam hnorm
  have hcos : Complex.cos (π * Complex.sqrt lam) = (Real.cosh (π * t) : ℂ) := by
    rw [Complex.sqrt_ofReal_of_nonpos hlam0, ← mul_assoc, Complex.cos_mul_I, Complex.ofReal_cosh]
    push_cast
    rw [t_def]
  rw [hcos, Complex.sqrt_ofReal_of_nonpos hlam0] at h
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
    Complex.I_re, mul_zero, add_zero, norm_mul, Complex.norm_real, Complex.norm_I,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at h
  -- `Re Δ ≥ 2 cosh(πt) - C e^{πt}/t ≥ e^{πt}/2 ≥ t`.
  have hre : 2 * Real.cosh (π * t) - (hillDiscriminant Q lam).re ≤
      C * Real.exp (π * t) / t := by
    refine le_trans ?_ h
    have := Complex.abs_re_le_norm (hillDiscriminant Q lam - 2 * (Real.cosh (π * t) : ℂ))
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.re_ofNat, Complex.im_ofNat] at this
    linarith [neg_abs_le ((hillDiscriminant Q lam).re - 2 * Real.cosh (π * t))]
  have hcosh : Real.exp (π * t) ≤ 2 * Real.cosh (π * t) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(π * t))]
  have hCt : C * Real.exp (π * t) / t ≤ Real.exp (π * t) / 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [Real.exp_pos (π * t)]
  have hexp : 2 * t ≤ Real.exp (π * t) := by
    nlinarith [Real.add_one_le_exp (π * t), mul_le_mul_of_nonneg_right Real.two_le_pi
      (by linarith : (0 : ℝ) ≤ t)]
  linarith

/-- **Monotonicity of the discriminant on the bands** (Levitan–Sargsjan, §1.4): for continuous
`Q` and real `λ`, `Δ′(λ) ≠ 0` where `|Δ(λ)| < 2`; `Δ′′(λ) < 0` where `Δ(λ) = 2` and `Δ′(λ) = 0`;
`Δ′′(λ) > 0` where `Δ(λ) = -2` and `Δ′(λ) = 0`; and `Δ(λ) → +∞` as `λ → -∞`. -/
theorem hillDiscriminant_band (hQ : Continuous Q) :
    (∀ lam : ℝ, ‖hillDiscriminant Q lam‖ < 2 → deriv (hillDiscriminant Q) lam ≠ 0) ∧
      (∀ lam : ℝ, hillDiscriminant Q lam = 2 → deriv (hillDiscriminant Q) lam = 0 →
        (iteratedDeriv 2 (hillDiscriminant Q) lam).re < 0) ∧
      (∀ lam : ℝ, hillDiscriminant Q lam = -2 → deriv (hillDiscriminant Q) lam = 0 →
        0 < (iteratedDeriv 2 (hillDiscriminant Q) lam).re) ∧
      Tendsto (fun lam : ℝ ↦ (hillDiscriminant Q lam).re) atBot atTop :=
  ⟨fun _ ↦ deriv_hillDiscriminant_ne_zero_of_norm_lt_two hQ,
    fun _ ↦ iteratedDeriv_two_hillDiscriminant_re_neg hQ,
    fun _ ↦ iteratedDeriv_two_hillDiscriminant_re_pos hQ,
    tendsto_hillDiscriminant_re_atBot_atTop hQ⟩

end TauCeti
