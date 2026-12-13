/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Semicircle.ResolventTransform
import TauCeti.Algebra.QuadraticDiscriminant.Sqrt

/-!
# The secular equation of a spike outside the semicircle support

Let `m(x) = ∫ (t - x)⁻¹ d(semicircleReal a v)(t)` be the real resolvent transform of the semicircle
law with centre `a` and variance `v` at a real point `x` outside its support
`[a - 2√v, a + 2√v]`. This file proves the deterministic facts behind the outliers of a rank-one
spiked Wigner matrix `H + θ u uᴴ`. By `Matrix.IsHermitian.mem_spectrum_add_smul_vecMulVec_iff`, a
real `x` off the spectrum of `H` is an eigenvalue of `H + θ u uᴴ` exactly when
`1 + θ ∑ⱼ |(Uᴴ u)ⱼ|² / (λⱼ - x) = 0`, and the squared overlap of its eigenvector with `u` is the
inverse of `θ²` times the derivative of that sum
(`Matrix.IsHermitian.norm_star_dotProduct_sq_eq_inv`). The sum is the real transform of the
spectral measure of `H` in the state `u`. When this spectral measure is close to the semicircle
law, the deterministic candidates for these quantities are the secular function `1 + θ m(x)` and
`(θ² m'(x))⁻¹`. Identifying the actual limits of the outliers and their overlaps requires the
convergence of the outliers and of the resolvent derivative at them, which this file does not
prove.

The real-axis facts about `m` are proved in
`TauCeti.Probability.Distributions.Semicircle.ResolventTransform`: above the upper edge,
`2 v m(x) + (x - a) = √((x - a)² - 4 v)`, and `m` is negative, strictly increasing and satisfies
`-1 < √v m(x)`. Consequently the equation `1 + θ m(x) = 0` has a solution above the edge exactly
when `θ > √v`, and the solution is then `ρ(θ) = a + θ + v / θ`; the sign of `1 + θ m(x)` changes
there and nowhere else. Reflecting the law through the origin, which sends centre `a` to `-a`
(`m_{-a,v}(-x) = -m_{a,v}(x)`), gives the same statements below the lower edge for `θ < -√v`, with
the same outlier location `ρ(θ)`. At `ρ(θ)`, `|θ| > √v`, the transform is `-θ⁻¹` and its
derivative is `(θ² - v)⁻¹`, so `(θ² m'(ρ(θ)))⁻¹ = 1 - v / θ²`. For the standard law (`a = 0`,
`v = 1`) these are the threshold `|θ| = 1`, the candidate outlier location `θ + 1 / θ` and the
candidate squared overlap `1 - 1 / θ²` of a spiked Wigner matrix.

## Main results

* `TauCeti.Probability.one_add_mul_resolventTransform_semicircleReal_eq_zero_iff`,
  `TauCeti.Probability.one_add_mul_resolventTransform_semicircleReal_pos_iff`,
  `TauCeti.Probability.one_add_mul_resolventTransform_semicircleReal_neg_iff`, and their
  `_of_lt_sub` forms below the lower edge: the secular equation `1 + θ m(x) = 0` of a spike and
  its sign.
* `TauCeti.Probability.resolventTransform_semicircleReal_add_add_div`: the value `-θ⁻¹` of the
  transform at the outlier location.
* `TauCeti.Probability.deriv_resolventTransform_semicircleReal_add_add_div`,
  `TauCeti.Probability.inv_sq_mul_deriv_resolventTransform_semicircleReal_add_add_div`: the
  derivative at the outlier location and the candidate squared overlap `1 - v / θ²`.

## Implementation notes

The layout follows `TauCeti.Probability.Distributions.MarchenkoPastur.Spike`, the analogue for a
spiked sample covariance. The statements below the lower edge are obtained from those above the
upper edge by the reflection `TauCeti.Probability.resolventTransform_semicircleReal_neg_neg`. The
derivative at the outlier location comes from the derivative formulas on either side of the
support.

## References

* F. Benaych-Georges, R. R. Nadakuditi, *The eigenvalues and eigenvectors of finite, low rank
  perturbations of large random matrices*, Adv. Math. 227 (2011), 494–521, §3.1.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press, 2010, §2.4.1.
-/

public section

noncomputable section

open MeasureTheory Set Filter

open scoped NNReal

namespace TauCeti.Probability

variable {a : ℝ} {v : ℝ≥0} {x θ : ℝ}

/-! ### Above the upper edge -/

/-- For `θ > √v`, the outlier location `a + θ + v / θ` lies above the upper edge `a + 2√v`. -/
theorem add_two_mul_sqrt_lt_add_add_div (hθ : √(v : ℝ) < θ) :
    a + 2 * √(v : ℝ) < a + θ + v / θ := by
  have hθ0 : 0 < θ := (Real.sqrt_nonneg _).trans_lt hθ
  have hvv := Real.sq_sqrt v.coe_nonneg
  have h : (2 * √(v : ℝ) - θ) * θ < v := by nlinarith [sq_pos_of_pos (sub_pos.2 hθ)]
  have := (lt_div_iff₀ hθ0).2 h
  linarith

/-- **The secular equation of a spike.** Above the upper edge `a + 2√v`, the equation
`1 + θ m(x) = 0` for the real transform `m` of `semicircleReal a v` holds exactly when `θ > √v`
and `x = a + θ + v / θ`. -/
theorem one_add_mul_resolventTransform_semicircleReal_eq_zero_iff (hx : a + 2 * √(v : ℝ) < x) :
    1 + θ * resolventTransform (semicircleReal a v) x = 0 ↔
      √(v : ℝ) < θ ∧ x = a + θ + v / θ := by
  set m := resolventTransform (semicircleReal a v) x
  have hq := resolventTransform_semicircleReal_quadratic_eq_zero_of_notMem_support
    (notMem_support_semicircleReal_of_lt hx)
  have hD := two_mul_mul_resolventTransform_semicircleReal_add_eq_sqrt hx
  have hDpos : 0 < √((x - a) ^ 2 - 4 * v) :=
    Real.sqrt_pos.2 (sub_sq_sub_four_mul_pos_of_add_two_mul_sqrt_lt hx)
  have hm := resolventTransform_semicircleReal_neg hx
  constructor
  · intro h
    have h1 : θ * m = -1 := by linarith
    have hθ0 : 0 < θ := by
      by_contra! hθ
      nlinarith [mul_nonneg_of_nonpos_of_nonpos hθ hm.le]
    have h2 : (v : ℝ) - (x - a) * θ + θ ^ 2 = 0 := by
      linear_combination θ ^ 2 * hq - (v * (θ * m - 1) + (x - a) * θ) * h1
    have h3 : θ * (2 * v * m + (x - a)) = θ ^ 2 - v := by
      linear_combination 2 * (v : ℝ) * h1 - h2
    rw [hD] at h3
    refine ⟨(Real.sqrt_lt' hθ0).2 (by nlinarith [mul_pos hθ0 hDpos]), ?_⟩
    have h4 : (v : ℝ) / θ = x - a - θ := by
      rw [div_eq_iff hθ0.ne']
      linear_combination h2
    linarith
  · rintro ⟨hθ, hxe⟩
    have hθ0 : 0 < θ := (Real.sqrt_nonneg _).trans_lt hθ
    have hvθ : (v : ℝ) < θ ^ 2 := (Real.sqrt_lt' hθ0).1 hθ
    have hs : (x - a) * θ = θ ^ 2 + v := by
      rw [hxe]
      field_simp
      ring
    have hfac : (θ * m + 1) * (v * m + θ) = 0 := by linear_combination θ * hq - m * hs
    rcases mul_eq_zero.1 hfac with h | h
    · linarith
    -- The other root would make `√((x - a)² - 4 v) = (v - θ²) / θ` negative.
    have h5 : θ * (2 * v * m + (x - a)) = v - θ ^ 2 := by
      linear_combination 2 * θ * h + hs
    rw [hD] at h5
    nlinarith [mul_nonneg hθ0.le (Real.sqrt_nonneg ((x - a) ^ 2 - 4 * v))]

/-- **The sign of the secular function above the edge.** Above the upper edge `a + 2√v`,
`1 + θ m(x)` is positive exactly when `θ ≤ √v` or `x` exceeds the outlier location
`a + θ + v / θ`. -/
theorem one_add_mul_resolventTransform_semicircleReal_pos_iff (hx : a + 2 * √(v : ℝ) < x) :
    0 < 1 + θ * resolventTransform (semicircleReal a v) x ↔
      θ ≤ √(v : ℝ) ∨ a + θ + v / θ < x := by
  set m : ℝ → ℝ := resolventTransform (semicircleReal a v)
  rcases le_or_gt θ √(v : ℝ) with hθ | hθ
  · -- Below the threshold, `θ m(x) ≥ √v m(x) > -1`.
    refine iff_of_true ?_ (.inl hθ)
    have := mul_le_mul_of_nonpos_right hθ (resolventTransform_semicircleReal_neg hx).le
    linarith [neg_one_lt_sqrt_mul_resolventTransform_semicircleReal hx]
  have hθ0 : 0 < θ := (Real.sqrt_nonneg _).trans_lt hθ
  have hρ := add_two_mul_sqrt_lt_add_add_div (a := a) hθ
  have hmρ : θ * m (a + θ + v / θ) = -1 := by
    have := (one_add_mul_resolventTransform_semicircleReal_eq_zero_iff hρ).2 ⟨hθ, rfl⟩
    linarith
  -- `0 < 1 + θ m(x)` says `θ m(ρ) < θ m(x)`, and `m` is strictly increasing above the edge.
  rw [or_iff_right (not_le.2 hθ),
    ← strictMonoOn_resolventTransform_semicircleReal_Ioi.lt_iff_lt hρ hx]
  exact ⟨fun h ↦ (mul_lt_mul_iff_right₀ hθ0).1 (by linarith),
    fun h ↦ by linarith [(mul_lt_mul_iff_right₀ hθ0).2 h]⟩

/-- Above the upper edge `a + 2√v`, `1 + θ m(x)` is negative exactly when `θ > √v` and `x` lies
below the outlier location `a + θ + v / θ`. -/
theorem one_add_mul_resolventTransform_semicircleReal_neg_iff (hx : a + 2 * √(v : ℝ) < x) :
    1 + θ * resolventTransform (semicircleReal a v) x < 0 ↔
      √(v : ℝ) < θ ∧ x < a + θ + v / θ := by
  constructor
  · intro h
    have hθ : √(v : ℝ) < θ := by
      by_contra! hθ
      exact lt_asymm h ((one_add_mul_resolventTransform_semicircleReal_pos_iff hx).2 (.inl hθ))
    refine ⟨hθ, lt_of_not_ge fun hle ↦ ?_⟩
    rcases hle.lt_or_eq with hlt | heq
    · exact lt_asymm h ((one_add_mul_resolventTransform_semicircleReal_pos_iff hx).2 (.inr hlt))
    · exact h.ne ((one_add_mul_resolventTransform_semicircleReal_eq_zero_iff hx).2 ⟨hθ, heq.symm⟩)
  · rintro ⟨hθ, hlt⟩
    rcases lt_trichotomy (1 + θ * resolventTransform (semicircleReal a v) x) 0 with h | h | h
    · exact h
    · exact absurd ((one_add_mul_resolventTransform_semicircleReal_eq_zero_iff hx).1 h).2 hlt.ne
    · rcases (one_add_mul_resolventTransform_semicircleReal_pos_iff hx).1 h with h' | h'
      · exact absurd hθ (not_lt.2 h')
      · exact absurd hlt (not_lt.2 h'.le)

/-! ### Below the lower edge -/

/-- For `θ < -√v`, the outlier location `a + θ + v / θ` lies below the lower edge `a - 2√v`. -/
theorem add_add_div_lt_sub_two_mul_sqrt (hθ : θ < -√(v : ℝ)) :
    a + θ + v / θ < a - 2 * √(v : ℝ) := by
  have h := add_two_mul_sqrt_lt_add_add_div (a := -a) (v := v) (θ := -θ) (by linarith)
  rw [div_neg] at h
  linarith

/-- **The secular equation of a negative spike.** Below the lower edge `a - 2√v`, the
equation `1 + θ m(x) = 0` for the real transform `m` of `semicircleReal a v` holds exactly when
`θ < -√v` and `x = a + θ + v / θ`. -/
theorem one_add_mul_resolventTransform_semicircleReal_eq_zero_iff_of_lt_sub
    (hx : x < a - 2 * √(v : ℝ)) :
    1 + θ * resolventTransform (semicircleReal a v) x = 0 ↔
      θ < -√(v : ℝ) ∧ x = a + θ + v / θ := by
  have h := one_add_mul_resolventTransform_semicircleReal_eq_zero_iff (a := -a) (v := v)
    (x := -x) (θ := -θ) (by linarith)
  rw [resolventTransform_semicircleReal_neg_neg, neg_mul_neg, div_neg] at h
  rw [h]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Below the lower edge `a - 2√v`, `1 + θ m(x)` is positive exactly when `θ ≥ -√v` or `x` lies
below the outlier location `a + θ + v / θ`. -/
theorem one_add_mul_resolventTransform_semicircleReal_pos_iff_of_lt_sub
    (hx : x < a - 2 * √(v : ℝ)) :
    0 < 1 + θ * resolventTransform (semicircleReal a v) x ↔
      -√(v : ℝ) ≤ θ ∨ x < a + θ + v / θ := by
  have h := one_add_mul_resolventTransform_semicircleReal_pos_iff (a := -a) (v := v)
    (x := -x) (θ := -θ) (by linarith)
  rw [resolventTransform_semicircleReal_neg_neg, neg_mul_neg, div_neg] at h
  rw [h]
  constructor <;> rintro (h1 | h1) <;> [left; right; left; right] <;> linarith

/-- Below the lower edge `a - 2√v`, `1 + θ m(x)` is negative exactly when `θ < -√v` and `x`
exceeds the outlier location `a + θ + v / θ`. -/
theorem one_add_mul_resolventTransform_semicircleReal_neg_iff_of_lt_sub
    (hx : x < a - 2 * √(v : ℝ)) :
    1 + θ * resolventTransform (semicircleReal a v) x < 0 ↔
      θ < -√(v : ℝ) ∧ a + θ + v / θ < x := by
  have h := one_add_mul_resolventTransform_semicircleReal_neg_iff (a := -a) (v := v)
    (x := -x) (θ := -θ) (by linarith)
  rw [resolventTransform_semicircleReal_neg_neg, neg_mul_neg, div_neg] at h
  rw [h]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-! ### The outlier location -/

/-- At the outlier location `a + θ + v / θ`, `|θ| > √v`, the real transform of
`semicircleReal a v` equals `-θ⁻¹`. -/
theorem resolventTransform_semicircleReal_add_add_div (hθ : √(v : ℝ) < |θ|) :
    resolventTransform (semicircleReal a v) (a + θ + v / θ) = -θ⁻¹ := by
  have hθ0 : θ ≠ 0 := abs_pos.1 ((Real.sqrt_nonneg _).trans_lt hθ)
  have h : 1 + θ * resolventTransform (semicircleReal a v) (a + θ + v / θ) = 0 := by
    rcases lt_abs.1 hθ with hθ | hθ
    · exact (one_add_mul_resolventTransform_semicircleReal_eq_zero_iff
        (add_two_mul_sqrt_lt_add_add_div hθ)).2 ⟨hθ, rfl⟩
    · exact (one_add_mul_resolventTransform_semicircleReal_eq_zero_iff_of_lt_sub
        (add_add_div_lt_sub_two_mul_sqrt (by linarith))).2 ⟨by linarith, rfl⟩
  rw [← mul_right_inj' hθ0, mul_neg, mul_inv_cancel₀ hθ0]
  linarith

/-- At the outlier location `a + θ + v / θ`, `|θ| > √v`, the derivative of the real transform of
`semicircleReal a v` is `(θ² - v)⁻¹`. -/
theorem deriv_resolventTransform_semicircleReal_add_add_div (hθ : √(v : ℝ) < |θ|) :
    deriv (resolventTransform (semicircleReal a v)) (a + θ + v / θ) = (θ ^ 2 - v)⁻¹ := by
  have hθ0 : θ ≠ 0 := abs_pos.1 ((Real.sqrt_nonneg _).trans_lt hθ)
  have hvθ : (v : ℝ) < θ ^ 2 := by
    simpa only [sq_abs] using (Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt hθ)).1 hθ
  have hne : θ ^ 2 - (v : ℝ) ≠ 0 := by linarith
  -- The discriminant at the outlier location is a perfect square.
  have hsq : (a + θ + v / θ - a) ^ 2 - 4 * v = ((θ ^ 2 - v) / θ) ^ 2 := by
    field_simp
    ring
  rcases lt_abs.1 hθ with hθ' | hθ'
  · rw [(hasDerivAt_resolventTransform_semicircleReal_of_lt
      (add_two_mul_sqrt_lt_add_add_div (a := a) hθ')).deriv,
      resolventTransform_semicircleReal_add_add_div hθ, hsq,
      Real.sqrt_sq (div_nonneg (by linarith) ((Real.sqrt_nonneg _).trans hθ'.le))]
    field_simp
  · rw [(hasDerivAt_resolventTransform_semicircleReal_of_lt_sub
      (add_add_div_lt_sub_two_mul_sqrt (a := a) (by linarith))).deriv,
      resolventTransform_semicircleReal_add_add_div hθ, hsq, Real.sqrt_sq_eq_abs,
      abs_of_neg (div_neg_of_pos_of_neg (by linarith) (by linarith [Real.sqrt_nonneg (v : ℝ)]))]
    field_simp

/-- **The candidate squared overlap of a spike.** At the outlier location `a + θ + v / θ`,
`|θ| > √v`, the quantity `(θ² m'(a + θ + v / θ))⁻¹` equals `1 - v / θ²`. -/
theorem inv_sq_mul_deriv_resolventTransform_semicircleReal_add_add_div (hθ : √(v : ℝ) < |θ|) :
    (θ ^ 2 * deriv (resolventTransform (semicircleReal a v)) (a + θ + v / θ))⁻¹ =
      1 - v / θ ^ 2 := by
  have hθ0 : θ ≠ 0 := abs_pos.1 ((Real.sqrt_nonneg _).trans_lt hθ)
  rw [deriv_resolventTransform_semicircleReal_add_add_div hθ]
  field_simp

end TauCeti.Probability
