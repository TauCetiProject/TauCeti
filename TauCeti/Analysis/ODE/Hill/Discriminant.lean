/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Hill.Floquet
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Growth of the discriminant of Hill's equation

Let `Q : ℝ → ℝ` be continuous, and let `w_I(·, λ)`, `w_II(·, λ)` be the basic solutions of Hill's
equation `w′′ + (λ + Q(x)) w = 0` with Cauchy data `(1, 0)` and `(0, 1)` at `0`. For large `λ`
they are close to the solutions `cos(√λ x)` and `sin(√λ x)/√λ` of the equation with `Q = 0`. This
file proves this comparison for `w_I`, `w_II` and their derivatives. For the discriminant
`Δ(λ) = w_I(π, λ) + w_II′(π, λ)` it follows that `Δ(λ) - 2 cos(π√λ)` is
`O(e^{π|Im √λ|}/|√λ|)`. Periodicity of `Q` is not used.

## Main results

* `TauCeti.norm_hillWI_sub_cos_le`: for every `X` there is `C ≥ 0` with
  `‖w_I(x, λ) - cos(√λ x)‖ ≤ C e^{x|Im √λ|}/|√λ|` for `|λ| ≥ 1` and `0 ≤ x ≤ X`.
* `TauCeti.norm_deriv_hillWII_sub_cos_le`: the same bound for `w_II′(x, λ) - cos(√λ x)`.
* `TauCeti.norm_hillWII_sub_sin_div_le`: the bound `C e^{x|Im √λ|}/|λ|` for
  `w_II(x, λ) - sin(√λ x)/√λ`.
* `TauCeti.norm_deriv_hillWI_add_mul_sin_le`: the bound `C e^{x|Im √λ|}` for
  `w_I′(x, λ) + √λ sin(√λ x)`.
* `TauCeti.norm_hillDiscriminant_sub_two_mul_cos_le`: there is `C ≥ 0` with
  `‖Δ(λ) - 2 cos(π√λ)‖ ≤ C e^{π|Im √λ|}/|√λ|` for `|λ| ≥ 1`.
* `TauCeti.hillDiscriminant_growth`: `Δ` is entire and satisfies this bound, with the square
  root written as the principal power `λ ^ (1 / 2)`.

The square root is the principal one, `Complex.sqrt`. The proofs insert the growth bounds
`TauCeti.norm_hillWI_le` and `TauCeti.norm_hillWII_le_div` into the variation of constants
formulas `TauCeti.IsHillSolution.eq_cos_add_sin_div_sub_integral` and
`TauCeti.IsHillSolution.deriv_eq_neg_sin_add_cos_sub_integral`.

## References

* B. M. Levitan, I. S. Sargsjan, *Sturm–Liouville and Dirac Operators*, Mathematics and its
  Applications (Soviet Series) 59, Kluwer, 1991, Lemma 1.2.2, p. 6, and §1.4, pp. 18–21.
* NIST Digital Library of Mathematical Functions, 28.29.15, <https://dlmf.nist.gov/28.29>.
-/

public section

open Filter Set MeasureTheory
open scoped Real

namespace TauCeti

variable {Q : ℝ → ℝ}

/-- The size of the imaginary part of `μ (x - t)` for real `t ≤ x`. -/
private lemma abs_im_mul_ofReal_sub (μ : ℂ) {x t : ℝ} (h : t ≤ x) :
    |(μ * ((x : ℂ) - t)).im| = (x - t) * |μ.im| := by
  rw [← Complex.ofReal_sub, Complex.im_mul_ofReal, abs_mul, abs_of_nonneg (sub_nonneg.mpr h),
    mul_comm]

/-- The integral of a product `Q w k` over `[0, x]`, where `Q` is bounded by `M`, `w` grows at
most like `A e^{ts}` and `k` at most like `B e^{(x - t)s}`, is at most `x M A B e^{xs}`. -/
private lemma norm_integral_potential_mul_mul_le {w k : ℝ → ℂ} {x M A B s : ℝ} (hx : 0 ≤ x)
    (hQ : ∀ t ∈ Icc 0 x, |Q t| ≤ M) (hw : ∀ t ∈ Icc 0 x, ‖w t‖ ≤ A * Real.exp (t * s))
    (hk : ∀ t ∈ Icc 0 x, ‖k t‖ ≤ B * Real.exp ((x - t) * s)) :
    ‖∫ t in (0 : ℝ)..x, Q t * w t * k t‖ ≤ x * (M * A * B * Real.exp (x * s)) := by
  have hM : 0 ≤ M := (abs_nonneg (Q 0)).trans (hQ 0 ⟨le_rfl, hx⟩)
  have hA : 0 ≤ A := by
    have h := (norm_nonneg (w 0)).trans (hw 0 ⟨le_rfl, hx⟩)
    rwa [zero_mul, Real.exp_zero, mul_one] at h
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x)
    (C := M * A * B * Real.exp (x * s)) (f := fun t ↦ (Q t : ℂ) * w t * k t) fun t ht ↦ ?_
  · rw [sub_zero, abs_of_nonneg hx] at h
    exact h.trans_eq (mul_comm _ _)
  rw [uIoc_of_le hx] at ht
  have ht' : t ∈ Icc 0 x := ⟨ht.1.le, ht.2⟩
  calc ‖(Q t : ℂ) * w t * k t‖
      = |Q t| * ‖w t‖ * ‖k t‖ := by rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ M * (A * Real.exp (t * s)) * (B * Real.exp ((x - t) * s)) := by
        gcongr
        exacts [hQ t ht', hw t ht', hk t ht']
    _ = M * A * B * Real.exp (x * s) := by
        rw [show x * s = t * s + (x - t) * s by ring, Real.exp_add]
        ring

/-- **Comparison of `w_I` with the cosine.** For continuous `Q` and any `X : ℝ` there is `C ≥ 0`
such that `‖w_I(x, λ) - cos(√λ x)‖ ≤ C e^{x|Im √λ|}/|√λ|` for all `λ` with `|λ| ≥ 1` and all
`x` with `0 ≤ x ≤ X`. -/
theorem norm_hillWI_sub_cos_le (hQ : Continuous Q) (X : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℂ, 1 ≤ ‖lam‖ → ∀ x : ℝ, 0 ≤ x → x ≤ X →
      ‖hillWI Q lam x - Complex.cos (Complex.sqrt lam * x)‖ ≤
        C * Real.exp (x * |(Complex.sqrt lam).im|) / ‖Complex.sqrt lam‖ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := X)).exists_bound_of_continuousOn hQ.continuousOn
  obtain ⟨C₁, hC₁0, hC₁⟩ := norm_hillWI_le hQ X
  refine ⟨|X| * (|M| * C₁), by positivity, fun lam hlam x hx0 hxX ↦ ?_⟩
  have hμ0 : Complex.sqrt lam ≠ 0 :=
    Complex.sqrt_eq_zero_iff.not.mpr (norm_pos_iff.mp (zero_lt_one.trans_le hlam))
  have hvoc := (isHillSolution_hillWI Q lam).eq_cos_add_sin_div_sub_integral hμ0
    (Complex.sq_sqrt lam) x
  rw [hillWI_zero hQ, deriv_hillWI_zero, one_mul, zero_mul, add_zero] at hvoc
  have hint := norm_integral_potential_mul_mul_le (Q := Q) (w := hillWI Q lam)
    (k := fun t ↦ Complex.sin (Complex.sqrt lam * (x - t)) / Complex.sqrt lam) (M := |M|)
    (A := C₁) (B := ‖Complex.sqrt lam‖⁻¹) (s := |(Complex.sqrt lam).im|) hx0
    (fun t ht ↦ (hM t ⟨ht.1, ht.2.trans hxX⟩).trans (le_abs_self M))
    (fun t ht ↦ by
      simpa only [abs_of_nonneg ht.1] using
        hC₁ lam hlam t ((abs_of_nonneg ht.1).trans_le (ht.2.trans hxX)))
    (fun t ht ↦ by
      rw [norm_div, div_eq_inv_mul]
      gcongr
      exact (Complex.norm_sin_le_exp_abs_im _).trans_eq (by rw [abs_im_mul_ofReal_sub _ ht.2]))
  rw [hvoc, sub_sub_cancel_left, norm_neg]
  calc ‖∫ t in (0 : ℝ)..x, Q t * hillWI Q lam t *
        (Complex.sin (Complex.sqrt lam * (x - t)) / Complex.sqrt lam)‖
      ≤ x * (|M| * C₁ * ‖Complex.sqrt lam‖⁻¹ * Real.exp (x * |(Complex.sqrt lam).im|)) := hint
    _ ≤ |X| * (|M| * C₁ * ‖Complex.sqrt lam‖⁻¹ * Real.exp (x * |(Complex.sqrt lam).im|)) := by
        gcongr
        exact hxX.trans (le_abs_self X)
    _ = |X| * (|M| * C₁) * Real.exp (x * |(Complex.sqrt lam).im|) / ‖Complex.sqrt lam‖ := by
        ring

/-- **Comparison of `w_II′` with the cosine.** For continuous `Q` and any `X : ℝ` there is
`C ≥ 0` such that `‖w_II′(x, λ) - cos(√λ x)‖ ≤ C e^{x|Im √λ|}/|√λ|` for all `λ` with `|λ| ≥ 1`
and all `x` with `0 ≤ x ≤ X`. -/
theorem norm_deriv_hillWII_sub_cos_le (hQ : Continuous Q) (X : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℂ, 1 ≤ ‖lam‖ → ∀ x : ℝ, 0 ≤ x → x ≤ X →
      ‖deriv (hillWII Q lam) x - Complex.cos (Complex.sqrt lam * x)‖ ≤
        C * Real.exp (x * |(Complex.sqrt lam).im|) / ‖Complex.sqrt lam‖ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := X)).exists_bound_of_continuousOn hQ.continuousOn
  obtain ⟨C₂, hC₂0, hC₂⟩ := norm_hillWII_le_div hQ X
  refine ⟨|X| * (|M| * C₂), by positivity, fun lam hlam x hx0 hxX ↦ ?_⟩
  have hvoc := (isHillSolution_hillWII Q lam).deriv_eq_neg_sin_add_cos_sub_integral
    (Complex.sq_sqrt lam) x
  rw [hillWII_zero, deriv_hillWII_zero hQ, neg_zero, zero_mul, zero_mul, zero_add, one_mul]
    at hvoc
  have hint := norm_integral_potential_mul_mul_le (Q := Q) (w := hillWII Q lam)
    (k := fun t ↦ Complex.cos (Complex.sqrt lam * (x - t))) (M := |M|)
    (A := C₂ / ‖Complex.sqrt lam‖) (B := 1) (s := |(Complex.sqrt lam).im|) hx0
    (fun t ht ↦ (hM t ⟨ht.1, ht.2.trans hxX⟩).trans (le_abs_self M))
    (fun t ht ↦ (hC₂ lam hlam t ((abs_of_nonneg ht.1).trans_le (ht.2.trans hxX))).trans_eq (by
      rw [abs_of_nonneg ht.1]
      ring))
    (fun t ht ↦ by
      rw [one_mul]
      exact (Complex.norm_cos_le_exp_abs_im _).trans_eq (by rw [abs_im_mul_ofReal_sub _ ht.2]))
  rw [hvoc, sub_sub_cancel_left, norm_neg]
  calc ‖∫ t in (0 : ℝ)..x, Q t * hillWII Q lam t * Complex.cos (Complex.sqrt lam * (x - t))‖
      ≤ x * (|M| * (C₂ / ‖Complex.sqrt lam‖) * 1 *
          Real.exp (x * |(Complex.sqrt lam).im|)) := hint
    _ ≤ |X| * (|M| * (C₂ / ‖Complex.sqrt lam‖) * 1 *
          Real.exp (x * |(Complex.sqrt lam).im|)) := by
        gcongr
        exact hxX.trans (le_abs_self X)
    _ = |X| * (|M| * C₂) * Real.exp (x * |(Complex.sqrt lam).im|) / ‖Complex.sqrt lam‖ := by
        ring

/-- **Comparison of `w_II` with the sine.** For continuous `Q` and any `X : ℝ` there is `C ≥ 0`
such that `‖w_II(x, λ) - sin(√λ x)/√λ‖ ≤ C e^{x|Im √λ|}/|λ|` for all `λ` with `|λ| ≥ 1` and all
`x` with `0 ≤ x ≤ X`. -/
theorem norm_hillWII_sub_sin_div_le (hQ : Continuous Q) (X : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℂ, 1 ≤ ‖lam‖ → ∀ x : ℝ, 0 ≤ x → x ≤ X →
      ‖hillWII Q lam x - Complex.sin (Complex.sqrt lam * x) / Complex.sqrt lam‖ ≤
        C * Real.exp (x * |(Complex.sqrt lam).im|) / ‖lam‖ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := X)).exists_bound_of_continuousOn hQ.continuousOn
  obtain ⟨C₂, hC₂0, hC₂⟩ := norm_hillWII_le_div hQ X
  refine ⟨|X| * (|M| * C₂), by positivity, fun lam hlam x hx0 hxX ↦ ?_⟩
  have hμ0 : Complex.sqrt lam ≠ 0 :=
    Complex.sqrt_eq_zero_iff.not.mpr (norm_pos_iff.mp (zero_lt_one.trans_le hlam))
  have hsq : ‖lam‖ = ‖Complex.sqrt lam‖ * ‖Complex.sqrt lam‖ := by
    rw [← sq, ← norm_pow, Complex.sq_sqrt]
  have hvoc := (isHillSolution_hillWII Q lam).eq_cos_add_sin_div_sub_integral hμ0
    (Complex.sq_sqrt lam) x
  rw [hillWII_zero, deriv_hillWII_zero hQ, zero_mul, one_mul, zero_add] at hvoc
  have hint := norm_integral_potential_mul_mul_le (Q := Q) (w := hillWII Q lam)
    (k := fun t ↦ Complex.sin (Complex.sqrt lam * (x - t)) / Complex.sqrt lam) (M := |M|)
    (A := C₂ / ‖Complex.sqrt lam‖) (B := ‖Complex.sqrt lam‖⁻¹)
    (s := |(Complex.sqrt lam).im|) hx0
    (fun t ht ↦ (hM t ⟨ht.1, ht.2.trans hxX⟩).trans (le_abs_self M))
    (fun t ht ↦ (hC₂ lam hlam t ((abs_of_nonneg ht.1).trans_le (ht.2.trans hxX))).trans_eq (by
      rw [abs_of_nonneg ht.1]
      ring))
    (fun t ht ↦ by
      rw [norm_div, div_eq_inv_mul]
      gcongr
      exact (Complex.norm_sin_le_exp_abs_im _).trans_eq (by rw [abs_im_mul_ofReal_sub _ ht.2]))
  rw [hvoc, sub_sub_cancel_left, norm_neg, hsq]
  refine hint.trans ((mul_le_mul_of_nonneg_right (hxX.trans (le_abs_self X))
    (by positivity)).trans_eq ?_)
  ring

/-- **Comparison of `w_I′` with the sine.** For continuous `Q` and any `X : ℝ` there is `C ≥ 0`
such that `‖w_I′(x, λ) + √λ sin(√λ x)‖ ≤ C e^{x|Im √λ|}` for all `λ` with `|λ| ≥ 1` and all `x`
with `0 ≤ x ≤ X`. -/
theorem norm_deriv_hillWI_add_mul_sin_le (hQ : Continuous Q) (X : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℂ, 1 ≤ ‖lam‖ → ∀ x : ℝ, 0 ≤ x → x ≤ X →
      ‖deriv (hillWI Q lam) x + Complex.sqrt lam * Complex.sin (Complex.sqrt lam * x)‖ ≤
        C * Real.exp (x * |(Complex.sqrt lam).im|) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := X)).exists_bound_of_continuousOn hQ.continuousOn
  obtain ⟨C₁, hC₁0, hC₁⟩ := norm_hillWI_le hQ X
  refine ⟨|X| * (|M| * C₁), by positivity, fun lam hlam x hx0 hxX ↦ ?_⟩
  have hvoc := (isHillSolution_hillWI Q lam).deriv_eq_neg_sin_add_cos_sub_integral
    (Complex.sq_sqrt lam) x
  rw [hillWI_zero hQ, deriv_hillWI_zero, zero_mul, add_zero, neg_one_mul, neg_mul] at hvoc
  have hint := norm_integral_potential_mul_mul_le (Q := Q) (w := hillWI Q lam)
    (k := fun t ↦ Complex.cos (Complex.sqrt lam * (x - t))) (M := |M|)
    (A := C₁) (B := 1) (s := |(Complex.sqrt lam).im|) hx0
    (fun t ht ↦ (hM t ⟨ht.1, ht.2.trans hxX⟩).trans (le_abs_self M))
    (fun t ht ↦ by
      simpa only [abs_of_nonneg ht.1] using
        hC₁ lam hlam t ((abs_of_nonneg ht.1).trans_le (ht.2.trans hxX)))
    (fun t ht ↦ by
      rw [one_mul]
      exact (Complex.norm_cos_le_exp_abs_im _).trans_eq (by rw [abs_im_mul_ofReal_sub _ ht.2]))
  rw [hvoc, sub_add_eq_add_sub, neg_add_cancel, zero_sub, norm_neg]
  refine hint.trans ((mul_le_mul_of_nonneg_right (hxX.trans (le_abs_self X))
    (by positivity)).trans_eq ?_)
  ring

/-- **Growth of the discriminant.** For continuous `Q` there is `C ≥ 0` such that
`‖Δ(λ) - 2 cos(π√λ)‖ ≤ C e^{π|Im √λ|}/|√λ|` for all `λ` with `|λ| ≥ 1`, with the principal
square root. Here `2 cos(π√λ)` is the discriminant for `Q = 0`. -/
theorem norm_hillDiscriminant_sub_two_mul_cos_le (hQ : Continuous Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℂ, 1 ≤ ‖lam‖ →
      ‖hillDiscriminant Q lam - 2 * Complex.cos (π * Complex.sqrt lam)‖ ≤
        C * Real.exp (π * |(Complex.sqrt lam).im|) / ‖Complex.sqrt lam‖ := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := norm_hillWI_sub_cos_le hQ π
  obtain ⟨C₂, hC₂0, hC₂⟩ := norm_deriv_hillWII_sub_cos_le hQ π
  refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun lam hlam ↦ ?_⟩
  have h₁ := hC₁ lam hlam π Real.pi_pos.le le_rfl
  have h₂ := hC₂ lam hlam π Real.pi_pos.le le_rfl
  have hsplit : hillDiscriminant Q lam - 2 * Complex.cos (π * Complex.sqrt lam) =
      (hillWI Q lam π - Complex.cos (Complex.sqrt lam * π)) +
        (deriv (hillWII Q lam) π - Complex.cos (Complex.sqrt lam * π)) := by
    rw [hillDiscriminant_def, mul_comm (π : ℂ)]
    ring
  rw [hsplit, add_mul, add_div]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

/-- **Growth of the discriminant.** For continuous `Q` the discriminant `Δ` of Hill's equation is
entire, and there is `C` such that `‖Δ(λ) - 2 cos(π λ^{1/2})‖ ≤ C e^{π|Im λ^{1/2}|}/|λ^{1/2}|`
for all `λ` with `|λ| ≥ 1`, with the principal power `λ^{1/2}`. -/
theorem hillDiscriminant_growth (hQ : Continuous Q) :
    Differentiable ℂ (hillDiscriminant Q) ∧
      ∃ C : ℝ, ∀ lam : ℂ, 1 ≤ ‖lam‖ →
        ‖hillDiscriminant Q lam - 2 * Complex.cos (π * lam ^ (1 / 2 : ℂ))‖ ≤
          C * Real.exp (π * |(lam ^ (1 / 2 : ℂ)).im|) / ‖lam ^ (1 / 2 : ℂ)‖ := by
  obtain ⟨C, -, hC⟩ := norm_hillDiscriminant_sub_two_mul_cos_le hQ
  refine ⟨differentiable_hillDiscriminant hQ, C, fun lam hlam ↦ ?_⟩
  -- `Complex.sqrt lam` is by definition the principal power `lam ^ 2⁻¹`.
  simpa only [Complex.sqrt, one_div] using hC lam hlam

/-- On the negative real axis, the real part of the discriminant eventually dominates
half the growing exponential in the free discriminant. -/
theorem eventually_exp_div_two_le_hillDiscriminant_re (hQ : Continuous Q) :
    ∀ᶠ lam : ℝ in atBot, Real.exp (π * √(-lam)) / 2 ≤ (hillDiscriminant Q lam).re := by
  obtain ⟨C, -, hC⟩ := norm_hillDiscriminant_sub_two_mul_cos_le hQ
  have hsqrt : Tendsto (fun lam : ℝ ↦ √(-lam)) atBot atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_neg_atBot_atTop
  filter_upwards [hsqrt.eventually_ge_atTop (max 1 (2 * C))] with lam hlam
  set t := √(-lam) with t_def
  have ht : 1 ≤ t := le_of_max_le_left hlam
  have htC : 2 * C ≤ t := le_of_max_le_right hlam
  have hneg : 1 ≤ -lam := Real.one_le_sqrt.mp ht
  have hlam0 : lam ≤ 0 := by linarith
  have hnorm : 1 ≤ ‖(lam : ℂ)‖ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hlam0] using hneg
  have h := hC lam hnorm
  have hcos : Complex.cos (π * Complex.sqrt lam) = (Real.cosh (π * t) : ℂ) := by
    rw [Complex.sqrt_ofReal_of_nonpos hlam0, ← mul_assoc, Complex.cos_mul_I, Complex.ofReal_cosh]
    push_cast
    rw [t_def]
  rw [hcos, Complex.sqrt_ofReal_of_nonpos hlam0] at h
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
    Complex.I_re, mul_zero, add_zero, norm_mul, Complex.norm_real, Complex.norm_I,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at h
  -- `Re Δ ≥ 2 cosh(πt) - C e^{πt}/t ≥ e^{πt}/2`.
  have hre : 2 * Real.cosh (π * t) - (hillDiscriminant Q lam).re ≤
      C * Real.exp (π * t) / t := by
    refine le_trans ?_ h
    have := Complex.abs_re_le_norm (hillDiscriminant Q lam - 2 * (Real.cosh (π * t) : ℂ))
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.re_ofNat, Complex.im_ofNat] at this
    linarith [neg_abs_le ((hillDiscriminant Q lam).re - 2 * Real.cosh (π * t))]
  have hCt : C * Real.exp (π * t) / t ≤ Real.exp (π * t) / 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [Real.exp_pos (π * t)]
  linarith [Real.exp_le_two_mul_cosh (π * t)]

end TauCeti
