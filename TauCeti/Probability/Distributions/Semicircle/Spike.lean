/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Semicircle.ResolventTransform
public import TauCeti.Analysis.Matrix.Resolvent.Secular
import TauCeti.Algebra.QuadraticDiscriminant.Sqrt
import TauCeti.MeasureTheory.Measure.ResolventTransform.Real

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
`(θ² m'(x))⁻¹`.

The last section turns these candidates into limits. For Hermitian matrices `H k` whose largest
eigenvalue tends to `2` and whose isotropic resolvent `uᴴ (H k - z)⁻¹ u` tends to `m(z)` in the
upper half-plane, the secular sum and its derivative converge at every real `x > 2`, so the largest
eigenvalue of `H k + θ u uᴴ`, `θ > 0`, tends to `θ + 1 / θ` if `θ > 1` and to `2` otherwise, and the
squared overlap of its top eigenvectors with `u` tends to `1 - 1 / θ ^ 2` if `θ > 1` and to `0`
otherwise. In the subcritical case the overlap is controlled by the blow-up of `m'(x)` as `x`
decreases to the edge.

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
* `TauCeti.Probability.continuousOn_deriv_resolventTransform_semicircleReal`,
  `TauCeti.Probability.tendsto_deriv_resolventTransform_semicircleReal_nhdsGT_two`: the derivative
  is continuous above the edge and tends to `+∞` at the edge.
* `TauCeti.Probability.tendsto_iSup_eigenvalues_add_smul_vecMulVec`: the largest eigenvalue of
  `H k + θ u uᴴ` for Hermitian matrices with a semicircular isotropic resolvent.
* `TauCeti.Probability.tendsto_norm_star_dotProduct_sq_of_one_lt`,
  `TauCeti.Probability.tendsto_norm_star_dotProduct_sq_of_le_one`: the squared overlap of its top
  eigenvectors with `u`.

## Implementation notes

The layout follows `TauCeti.Probability.Distributions.MarchenkoPastur.Spike`, the analogue for a
spiked sample covariance. The statements below the lower edge are obtained from those above the
upper edge by the reflection `TauCeti.Probability.resolventTransform_semicircleReal_neg_neg`. The
derivative at the outlier location comes from the derivative formulas on either side of the
support.

## References

* F. Benaych-Georges, R. R. Nadakuditi, *The eigenvalues and eigenvectors of finite, low rank
  perturbations of large random matrices*, Adv. Math. 227 (2011), 494–521, Theorems 2.1 and 2.3,
  §§3.1, 4 and 5.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press, 2010, §2.4.1.
-/

public section

noncomputable section

open MeasureTheory Set Filter

open scoped NNReal Topology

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

/-! ### Continuity and blow-up of the derivative above the edge -/

/-- Above the upper edge `a + 2√v`, the derivative of the real transform of `semicircleReal a v` is
continuous. -/
theorem continuousOn_deriv_resolventTransform_semicircleReal :
    ContinuousOn (deriv (resolventTransform (semicircleReal a v) : ℝ → ℝ))
      (Ioi (a + 2 * √(v : ℝ))) := by
  set m : ℝ → ℝ := resolventTransform (semicircleReal a v)
  have hderiv : EqOn (deriv m) (fun x ↦ -m x / √((x - a) ^ 2 - 4 * v))
      (Ioi (a + 2 * √(v : ℝ))) := fun x hx ↦
    (hasDerivAt_resolventTransform_semicircleReal_of_lt hx).deriv
  refine ContinuousOn.congr ?_ hderiv
  refine fun x hx ↦ ContinuousAt.continuousWithinAt ?_
  refine ContinuousAt.div (hasDerivAt_resolventTransform_semicircleReal_of_lt hx).continuousAt.neg
    (by fun_prop) ?_
  exact (Real.sqrt_pos.2 (sub_sq_sub_four_mul_pos_of_add_two_mul_sqrt_lt hx)).ne'

/-- At the upper edge `2` of the standard semicircle law, the derivative `∫ (t - x)⁻² dσ(t)` of
its real transform tends to `+∞` as `x` decreases to `2`. -/
theorem tendsto_deriv_resolventTransform_semicircleReal_nhdsGT_two :
    Tendsto (deriv (resolventTransform (semicircleReal 0 1) : ℝ → ℝ)) (𝓝[>] 2) atTop := by
  set m : ℝ → ℝ := resolventTransform (semicircleReal 0 1)
  have hedge : (0 : ℝ) + 2 * √((1 : ℝ≥0) : ℝ) = 2 := by simp
  -- On `(2, 3]`, `-m(x) ≥ -m(3) > 0`, while `√(x² - 4)` decreases to `0`.
  have hm3 : m 3 < 0 := resolventTransform_semicircleReal_neg (by rw [hedge]; norm_num)
  have hsqrt : Tendsto (fun x : ℝ ↦ √((x - 0) ^ 2 - 4 * ((1 : ℝ≥0) : ℝ))) (𝓝[>] 2) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Continuous fun x : ℝ ↦ √((x - 0) ^ 2 - 4 * ((1 : ℝ≥0) : ℝ)) := by fun_prop
      simpa [show √((2 : ℝ) ^ 2 - 4) = 0 by norm_num] using
        (this.tendsto 2).mono_left (nhdsWithin_le_nhds (s := Ioi 2))
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 2 < x)
      exact Real.sqrt_pos.2 (sub_sq_sub_four_mul_pos_of_add_two_mul_sqrt_lt (by rwa [hedge]))
  refine tendsto_atTop_mono' _ ?_ (hsqrt.inv_tendsto_nhdsGT_zero.const_mul_atTop (neg_pos.2 hm3))
  filter_upwards [Ioc_mem_nhdsGT (show (2 : ℝ) < 3 by norm_num)] with x hx
  have hx' : (0 : ℝ) + 2 * √((1 : ℝ≥0) : ℝ) < x := by rw [hedge]; exact hx.1
  rw [(hasDerivAt_resolventTransform_semicircleReal_of_lt hx').deriv, Pi.inv_apply, div_eq_mul_inv]
  have hmx : m x ≤ m 3 := strictMonoOn_resolventTransform_semicircleReal_Ioi.monotoneOn hx'
    (by rw [hedge]; norm_num) hx.2
  gcongr

/-! ### Spiked matrices with a semicircular isotropic resolvent

Let `H n` be Hermitian matrices whose largest eigenvalue tends to `2` and whose isotropic resolvent
`uᴴ (H n - z)⁻¹ u` in deterministic unit vectors `u = u n` tends to the transform `m(z)` of the
standard semicircle law at every `z` in the upper half-plane. The largest eigenvalue of the spiked
matrix `H n + θ u uᴴ`, `θ > 0`, then tends to `θ + 1 / θ` if `θ > 1` and to `2` otherwise, and the
squared overlap of its top eigenvectors with `u` tends to `1 - 1 / θ ^ 2` if `θ > 1` and to `0`
otherwise. The two inputs are the isotropic law off the real axis and the convergence of the top
of the spectrum; above the edge the resolvent is analytic and uniformly bounded, so the isotropic
law extends to the real points `x > 2` where the secular equation lives, together with its
derivative. -/

section Sequences

open Matrix Complex

/-- The secular sum `∑ j, ‖(Uᴴ u) j‖ ^ 2 / (λ j - y)` of a Hermitian matrix in the state `u`. -/
private noncomputable def secSum {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (u : n → ℂ) (y : ℝ) : ℝ :=
  ∑ j, ‖((hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ *ᵥ u) j‖ ^ 2 / (hA.eigenvalues j - y)

/-- The derivative `∑ j, ‖(Uᴴ u) j‖ ^ 2 / (λ j - y) ^ 2` of the secular sum. -/
private noncomputable def secSum₂ {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (u : n → ℂ) (y : ℝ) : ℝ :=
  ∑ j, ‖((hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ *ᵥ u) j‖ ^ 2 / (hA.eigenvalues j - y) ^ 2

/-- Moore–Osgood with an explicit rate: if `F k n → L k` as `n → ∞`, `L k → ℓ`, and eventually
`dist (f n) (F k n) ≤ e k` for all `k`, with `e k → 0`, then `f n → ℓ`. -/
private theorem tendsto_of_eventually_forall_dist_le {X : Type*} [PseudoMetricSpace X]
    {F : ℕ → ℕ → X} {f L : ℕ → X} {ℓ : X} {e : ℕ → ℝ}
    (hF : ∀ k, Tendsto (F k) atTop (𝓝 (L k))) (hL : Tendsto L atTop (𝓝 ℓ))
    (he : Tendsto e atTop (𝓝 0)) (hdist : ∀ᶠ n in atTop, ∀ k, dist (f n) (F k n) ≤ e k) :
    Tendsto f atTop (𝓝 ℓ) := by
  refine TendstoUniformlyOnFilter.tendsto_of_eventually_tendsto ?_ (Eventually.of_forall hF) hL
  refine Metric.tendstoUniformlyOnFilter_iff.2 fun ε hε ↦ ?_
  filter_upwards [(he.eventually (gt_mem_nhds hε)).prod_mk hdist] with kn hkn
  exact (hkn.2 kn.1).trans_lt hkn.1

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian)
  {u : n → ℂ}

include hA in
/-- Above the spectrum, the secular sum is the isotropic resolvent at a real point. -/
private theorem star_dotProduct_inv_sub_smul_one_mulVec_eq_secSum (u : n → ℂ) {x : ℝ}
    (hx : ∀ j, hA.eigenvalues j < x) :
    star u ⬝ᵥ (A - (x : ℂ) • 1)⁻¹ *ᵥ u = (secSum hA u x : ℂ) := by
  have hx' : (x : ℂ) ∉ spectrum ℂ A := by
    rw [show (x : ℂ) = algebraMap ℝ ℂ x from rfl, spectrum.algebraMap_mem_iff]
    exact hA.notMem_spectrum_of_forall_eigenvalues_lt hx
  rw [hA.star_dotProduct_inv_sub_smul_one_mulVec hx', secSum]
  push_cast
  rfl

include hA in
/-- Comparison of the derivative of the secular sum with a difference quotient. -/
private theorem abs_div_sub_secSum₂_le (hu : ∑ i, ‖u i‖ ^ 2 = 1) {x δ h : ℝ} (hδ : 0 < δ)
    (hh : 0 < h) (hx : ∀ j, hA.eigenvalues j ≤ x - δ) :
    |(secSum hA u (x + h) - secSum hA u x) / h - secSum₂ hA u x| ≤ h / δ ^ 3 := by
  set w : n → ℝ := fun j ↦ ‖((hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ *ᵥ u) j‖ ^ 2
  have hw : ∑ j, w j = 1 := by
    rw [← hu]
    exact hA.sum_norm_conjTranspose_eigenvectorUnitary_mulVec_sq u
  -- Each term of the error is `-w j h / ((x + h - λ j) (x - λ j) ^ 2)`.
  have hterm (j : n) : (w j / (hA.eigenvalues j - (x + h)) - w j / (hA.eigenvalues j - x)) / h -
      w j / (hA.eigenvalues j - x) ^ 2 =
      -(w j * h / ((x + h - hA.eigenvalues j) * (x - hA.eigenvalues j) ^ 2)) := by
    have h1 : x - hA.eigenvalues j ≠ 0 := by linarith [hx j]
    have h2 : x + h - hA.eigenvalues j ≠ 0 := by linarith [hx j]
    have h3 : hA.eigenvalues j - x ≠ 0 := by linarith [hx j]
    have h4 : hA.eigenvalues j - (x + h) ≠ 0 := by linarith [hx j]
    field_simp
    ring
  have hsum : (secSum hA u (x + h) - secSum hA u x) / h - secSum₂ hA u x =
      ∑ j, -(w j * h / ((x + h - hA.eigenvalues j) * (x - hA.eigenvalues j) ^ 2)) := by
    rw [secSum, secSum, secSum₂, ← Finset.sum_sub_distrib, Finset.sum_div,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hterm j
  rw [hsum, ← one_mul (h / δ ^ 3), ← hw, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hd : δ ≤ x - hA.eigenvalues j := by linarith [hx j]
  have hw0 : 0 ≤ w j := by positivity
  have hden : δ ^ 3 ≤ (x + h - hA.eigenvalues j) * (x - hA.eigenvalues j) ^ 2 :=
    calc δ ^ 3 = δ * δ ^ 2 := by ring
      _ ≤ (x + h - hA.eigenvalues j) * (x - hA.eigenvalues j) ^ 2 := by
        gcongr <;> linarith
  rw [abs_neg, mul_div_assoc,
    abs_of_nonneg (mul_nonneg hw0 (div_nonneg hh.le ((pow_pos hδ 3).le.trans hden)))]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hh.le (by positivity) hden) hw0

include hA in
/-- Above the spectrum, the derivative of the secular sum is antitone. -/
private theorem secSum₂_le_secSum₂ (u : n → ℂ) {y y' : ℝ} (hy : ∀ j, hA.eigenvalues j < y)
    (hyy : y ≤ y') : secSum₂ hA u y' ≤ secSum₂ hA u y :=
  Finset.sum_le_sum fun j _ ↦ div_le_div_of_nonneg_left (by positivity)
    (by nlinarith [hy j]) (by nlinarith [hy j])

omit [Fintype n] [DecidableEq n] in
/-- The edge `a + 2√v` of the standard semicircle law is `2`. -/
private theorem zero_add_two_mul_sqrt_one : (0 : ℝ) + 2 * √((1 : ℝ≥0) : ℝ) = 2 := by simp

variable {ι : ℕ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
  {H : ∀ k, Matrix (ι k) (ι k) ℂ} (hH : ∀ k, (H k).IsHermitian) {u : ∀ k, ι k → ℂ}

include hH in
/-- If the top of the spectrum tends to `2`, eventually every eigenvalue lies below any `y > 2`. -/
private theorem eventually_forall_eigenvalues_lt
    (h2 : Tendsto (fun k ↦ ⨆ j, (hH k).eigenvalues j) atTop (𝓝 2)) {y : ℝ} (hy : 2 < y) :
    ∀ᶠ k in atTop, ∀ j, (hH k).eigenvalues j < y := by
  filter_upwards [h2.eventually (gt_mem_nhds hy)] with k hk j
  exact (le_ciSup (Finite.bddAbove_range _) j).trans_lt hk

include hH in
/-- **The isotropic law above the edge.** If the top of the spectrum tends to `2` and the isotropic
resolvent tends to the semicircle transform in the upper half-plane, then the secular sum at every
real `x > 2` tends to the real transform `m(x)`. -/
private theorem tendsto_secSum (hu : ∀ k, ∑ i, ‖u k i‖ ^ 2 = 1)
    (h2 : Tendsto (fun k ↦ ⨆ j, (hH k).eigenvalues j) atTop (𝓝 2))
    (hiso : ∀ z : ℂ, 0 < z.im → Tendsto (fun k ↦ star (u k) ⬝ᵥ (H k - z • 1)⁻¹ *ᵥ u k) atTop
      (𝓝 (resolventTransform (semicircleReal 0 1) z)))
    (hx : 2 < x) :
    Tendsto (fun k ↦ secSum (hH k) (u k) x) atTop
      (𝓝 (resolventTransform (semicircleReal 0 1) x)) := by
  set δ := (x - 2) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hev := eventually_forall_eigenvalues_lt hH h2 (show 2 < x - δ by simp only [δ]; linarith)
  -- Approach `x` from the upper half-plane along `z l = x + i / (l + 1)`.
  set z : ℕ → ℂ := fun l ↦ (x : ℂ) + ((1 / ((l : ℝ) + 1) : ℝ) : ℂ) * I
  have hzim (l : ℕ) : 0 < (z l).im := by
    have : (z l).im = 1 / ((l : ℝ) + 1) := by
      simp only [z, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one, mul_zero, add_zero,
        zero_add]
    rw [this]
    positivity
  have hz : Tendsto z atTop (𝓝 (x : ℂ)) := by
    simpa [z] using tendsto_const_nhds.add
      (((continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat).mul_const I)
  have hcont : ContinuousAt (resolventTransform (semicircleReal 0 1) : ℂ → ℂ) (x : ℂ) := by
    refine (hasDerivAt_resolventTransform (x : ℂ) ?_).continuousAt
    rintro ⟨t, ht, htx⟩
    rw [Complex.coe_algebraMap, ofReal_inj] at htx
    exact notMem_support_semicircleReal_of_lt (by rwa [zero_add_two_mul_sqrt_one, htx]) ht
  have hC : Tendsto (fun k ↦ (secSum (hH k) (u k) x : ℂ)) atTop
      (𝓝 (resolventTransform (semicircleReal 0 1) (x : ℂ))) := by
    refine tendsto_of_eventually_forall_dist_le
      (F := fun l k ↦ star (u k) ⬝ᵥ (H k - z l • 1)⁻¹ *ᵥ u k) (fun l ↦ hiso _ (hzim l))
      (hcont.tendsto.comp hz) (e := fun l ↦ (1 / ((l : ℝ) + 1)) / δ ^ 2)
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (δ ^ 2)) ?_
    filter_upwards [hev] with k hk l
    have hxj (j : ι k) : δ ≤ x - (hH k).eigenvalues j := by linarith [hk j]
    rw [dist_eq_norm, ← star_dotProduct_inv_sub_smul_one_mulVec_eq_secSum (hH k) (u k)
      fun j ↦ (hk j).trans (by linarith)]
    refine ((hH k).norm_star_dotProduct_inv_sub_smul_one_mulVec_sub_le_parameter hδ
      (fun j ↦ ?_) (fun j ↦ ?_) (u k)).trans (le_of_eq ?_)
    · refine (hxj j).trans ((le_abs_self _).trans ?_)
      simpa [abs_sub_comm] using abs_re_le_norm (((hH k).eigenvalues j : ℂ) - x)
    · refine (hxj j).trans ((le_abs_self _).trans ?_)
      simpa [z, abs_sub_comm] using abs_re_le_norm ((hH k).eigenvalues j - z l)
    · rw [hu k, one_mul, show (x : ℂ) - z l = -(((1 / ((l : ℝ) + 1) : ℝ) : ℂ) * I) by simp [z],
        norm_neg, norm_mul, Complex.norm_I, mul_one, norm_real,
        Real.norm_of_nonneg (by positivity)]
  rw [Measure.resolventTransform_ofReal] at hC
  simpa [Function.comp_def] using (continuous_re.tendsto _).comp hC

include hH in
/-- **The derivative of the isotropic law above the edge.** Under the hypotheses of
`tendsto_secSum`, the derivative `∑ j, ‖(Uᴴ u) j‖ ^ 2 / (λ j - x) ^ 2` of the secular sum at every
real `x > 2` tends to the derivative `m'(x)` of the real transform. -/
private theorem tendsto_secSum₂ (hu : ∀ k, ∑ i, ‖u k i‖ ^ 2 = 1)
    (h2 : Tendsto (fun k ↦ ⨆ j, (hH k).eigenvalues j) atTop (𝓝 2))
    (hiso : ∀ z : ℂ, 0 < z.im → Tendsto (fun k ↦ star (u k) ⬝ᵥ (H k - z • 1)⁻¹ *ᵥ u k) atTop
      (𝓝 (resolventTransform (semicircleReal 0 1) z)))
    (hx : 2 < x) :
    Tendsto (fun k ↦ secSum₂ (hH k) (u k) x) atTop
      (𝓝 (deriv (resolventTransform (semicircleReal 0 1) : ℝ → ℝ) x)) := by
  set m : ℝ → ℝ := resolventTransform (semicircleReal 0 1)
  set δ := (x - 2) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hev := eventually_forall_eigenvalues_lt hH h2 (show 2 < x - δ by simp only [δ]; linarith)
  -- Compare with the difference quotients of the secular sum at the steps `h l = 1 / (l + 1)`.
  set h : ℕ → ℝ := fun l ↦ 1 / ((l : ℝ) + 1)
  have hh (l : ℕ) : 0 < h l := by positivity
  have hd : HasDerivAt m (deriv m x) x :=
    (hasDerivAt_resolventTransform_semicircleReal_of_lt
      (by rwa [zero_add_two_mul_sqrt_one])).differentiableAt.hasDerivAt
  have hh0 : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hh⟩
  have hL : Tendsto (fun l ↦ (m (x + h l) - m x) / h l) atTop (𝓝 (deriv m x)) := by
    simpa [Function.comp_def, smul_eq_mul, div_eq_inv_mul] using
      hd.tendsto_slope_zero_right.comp hh0
  refine tendsto_of_eventually_forall_dist_le
    (F := fun l k ↦ (secSum (hH k) (u k) (x + h l) - secSum (hH k) (u k) x) / h l)
    (fun l ↦ ((tendsto_secSum hH hu h2 hiso (by linarith [hh l])).sub
      (tendsto_secSum hH hu h2 hiso hx)).div_const _) hL (e := fun l ↦ h l / δ ^ 3)
    (by simpa [h] using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (δ ^ 3)) ?_
  filter_upwards [hev] with k hk l
  rw [Real.dist_eq, abs_sub_comm]
  exact abs_div_sub_secSum₂_le (hH k) (hu k) hδ (hh l) fun j ↦ (hk j).le

include hH in
/-- **The largest eigenvalue of a spiked matrix with a semicircular isotropic resolvent**
(Benaych-Georges–Nadakuditi, Theorem 2.1 and §3.1). Let `H k` be Hermitian matrices whose largest
eigenvalue tends to `2`, and `u k` unit vectors such that `uᴴ (H k - z)⁻¹ u` tends to the
transform `m(z)` of the standard semicircle law at every `z` in the upper half-plane. For `θ > 0`
the largest eigenvalue of `H k + θ u uᴴ` tends to `θ + θ⁻¹` if `θ > 1` and to `2` if `θ ≤ 1`. -/
theorem tendsto_iSup_eigenvalues_add_smul_vecMulVec (hu : ∀ k, ∑ i, ‖u k i‖ ^ 2 = 1)
    (h2 : Tendsto (fun k ↦ ⨆ j, (hH k).eigenvalues j) atTop (𝓝 2))
    (hiso : ∀ z : ℂ, 0 < z.im → Tendsto (fun k ↦ star (u k) ⬝ᵥ (H k - z • 1)⁻¹ *ᵥ u k) atTop
      (𝓝 (resolventTransform (semicircleReal 0 1) z)))
    (hθ : 0 < θ) (hB : ∀ k, (H k + (θ : ℂ) • vecMulVec (u k) (star (u k))).IsHermitian) :
    Tendsto (fun k ↦ ⨆ j, (hB k).eigenvalues j) atTop
      (𝓝 (if 1 < θ then θ + θ⁻¹ else 2)) := by
  set m : ℝ → ℝ := resolventTransform (semicircleReal 0 1)
  have hne (k : ℕ) : Nonempty (ι k) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using hu k
  have hsup (k : ℕ) {y : ℝ} (h : ∀ j, (hB k).eigenvalues j < y) :
      ⨆ j, (hB k).eigenvalues j < y := by
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := (hB k).eigenvalues)
    exact hj ▸ h j
  have hsec {y : ℝ} (hy : 2 < y) :
      Tendsto (fun k ↦ 1 + θ * secSum (hH k) (u k) y) atTop (𝓝 (1 + θ * m y)) :=
    tendsto_const_nhds.add ((tendsto_secSum hH hu h2 hiso hy).const_mul θ)
  have hedge {y : ℝ} (hy : 2 < y) : (0 : ℝ) + 2 * √((1 : ℝ≥0) : ℝ) < y := by
    rwa [zero_add_two_mul_sqrt_one]
  have hρ : (0 : ℝ) + θ + ((1 : ℝ≥0) : ℝ) / θ = θ + θ⁻¹ := by simp
  -- Beyond a point `y > 2` where `1 + θ m(y) > 0`, eventually no eigenvalue survives.
  have hupper {y : ℝ} (hy : 2 < y) (hpos : 0 < 1 + θ * m y) :
      ∀ᶠ k in atTop, ⨆ j, (hB k).eigenvalues j < y := by
    filter_upwards [eventually_forall_eigenvalues_lt hH h2 hy,
      (hsec hy).eventually (lt_mem_nhds hpos)] with k hk hk'
    exact hsup k fun j ↦ (hH k).eigenvalues_add_smul_vecMulVec_lt θ (u k) hk hk' (hB k) j
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · split_ifs at hb with hθ1
    · -- Below the outlier location `1 + θ m < 0`, so an eigenvalue lies beyond.
      have h2ρ : 2 < θ + θ⁻¹ := by
        simpa [zero_add_two_mul_sqrt_one, hρ] using
          add_two_mul_sqrt_lt_add_add_div (a := 0) (v := 1) (θ := θ) (by simpa using hθ1)
      set y := (max b 2 + (θ + θ⁻¹)) / 2
      have hy2 : 2 < y := by simp only [y]; linarith [le_max_right b 2]
      have hby : b < y := by simp only [y]; linarith [le_max_left b 2]
      have hneg : 1 + θ * m y < 0 :=
        (one_add_mul_resolventTransform_semicircleReal_neg_iff (hedge hy2)).2
          ⟨by simpa using hθ1, by rw [hρ]; simp only [y]; linarith [max_lt hb h2ρ]⟩
      filter_upwards [eventually_forall_eigenvalues_lt hH h2 hy2,
        (hsec hy2).eventually (gt_mem_nhds hneg)] with k hk hk'
      obtain ⟨j, hj⟩ := (hH k).exists_lt_eigenvalues_add_smul_vecMulVec θ (u k) hk hk' (hB k)
      exact hby.trans (hj.trans_le (le_ciSup (Finite.bddAbove_range _) j))
    · -- The perturbation does not decrease the largest eigenvalue, which tends to `2`.
      filter_upwards [h2.eventually (lt_mem_nhds hb)] with k hk
      exact hk.trans_le (ciSup_mono (Finite.bddAbove_range _) fun j ↦
        (hH k).eigenvalues_le_eigenvalues_add_smul_vecMulVec hθ.le (u k) (hB k) j)
  · split_ifs at hb with hθ1
    · have h2ρ : 2 < θ + θ⁻¹ := by
        simpa [zero_add_two_mul_sqrt_one, hρ] using
          add_two_mul_sqrt_lt_add_add_div (a := 0) (v := 1) (θ := θ) (by simpa using hθ1)
      set y := (θ + θ⁻¹ + b) / 2
      have hy2 : 2 < y := by simp only [y]; linarith
      have hpos : 0 < 1 + θ * m y :=
        (one_add_mul_resolventTransform_semicircleReal_pos_iff (hedge hy2)).2
          (.inr (by rw [hρ]; simp only [y]; linarith))
      filter_upwards [hupper hy2 hpos] with k hk using hk.trans (by simp only [y]; linarith)
    · set y := (2 + b) / 2
      have hy2 : 2 < y := by simp only [y]; linarith
      have hpos : 0 < 1 + θ * m y :=
        (one_add_mul_resolventTransform_semicircleReal_pos_iff (hedge hy2)).2
          (.inl (by simpa using not_lt.1 hθ1))
      filter_upwards [hupper hy2 hpos] with k hk using hk.trans (by simp only [y]; linarith)

include hH in
/-- **The overlap of a supercritical outlier eigenvector** (Benaych-Georges–Nadakuditi,
Theorem 2.3 and §3.1). Under the hypotheses of
`TauCeti.Probability.tendsto_iSup_eigenvalues_add_smul_vecMulVec`, for `θ > 1` and any unit
eigenvectors `e k` of `H k + θ u uᴴ` for its largest eigenvalue, the squared overlap
`‖uᴴ e k‖ ^ 2` tends to `1 - 1 / θ ^ 2`. -/
theorem tendsto_norm_star_dotProduct_sq_of_one_lt (hu : ∀ k, ∑ i, ‖u k i‖ ^ 2 = 1)
    (h2 : Tendsto (fun k ↦ ⨆ j, (hH k).eigenvalues j) atTop (𝓝 2))
    (hiso : ∀ z : ℂ, 0 < z.im → Tendsto (fun k ↦ star (u k) ⬝ᵥ (H k - z • 1)⁻¹ *ᵥ u k) atTop
      (𝓝 (resolventTransform (semicircleReal 0 1) z)))
    (hθ : 1 < θ) (hB : ∀ k, (H k + (θ : ℂ) • vecMulVec (u k) (star (u k))).IsHermitian)
    {e : ∀ k, ι k → ℂ} (he : ∀ k, (H k + (θ : ℂ) • vecMulVec (u k) (star (u k))) *ᵥ e k =
      ((⨆ j, (hB k).eigenvalues j : ℝ) : ℂ) • e k) (he₁ : ∀ k, star (e k) ⬝ᵥ e k = 1) :
    Tendsto (fun k ↦ ‖star (u k) ⬝ᵥ e k‖ ^ 2) atTop (𝓝 (1 - 1 / θ ^ 2)) := by
  set m : ℝ → ℝ := resolventTransform (semicircleReal 0 1)
  set μ : ℕ → ℝ := fun k ↦ ⨆ j, (hB k).eigenvalues j
  set ρ := θ + θ⁻¹
  have hθ0 : 0 < θ := one_pos.trans hθ
  have hμ : Tendsto μ atTop (𝓝 ρ) := by
    simpa [hθ] using tendsto_iSup_eigenvalues_add_smul_vecMulVec hH hu h2 hiso hθ0 hB
  have hθv : √((1 : ℝ≥0) : ℝ) < |θ| := by simpa [abs_of_pos hθ0] using hθ
  have hρ : (0 : ℝ) + θ + ((1 : ℝ≥0) : ℝ) / θ = ρ := by simp [ρ]
  have h2ρ : 2 < ρ := by
    simpa [zero_add_two_mul_sqrt_one, hρ] using
      add_two_mul_sqrt_lt_add_add_div (a := 0) (v := 1) (θ := θ) (by simpa using hθ)
  -- Eventually the outlier lies above the spectrum of `H k`.
  have hsep : ∀ᶠ k in atTop, ∀ j, (hH k).eigenvalues j < μ k := by
    filter_upwards [eventually_forall_eigenvalues_lt hH h2 (show 2 < (2 + ρ) / 2 by linarith),
      hμ.eventually (lt_mem_nhds (show (2 + ρ) / 2 < ρ by linarith))] with k hk hk' j
    exact (hk j).trans hk'
  have hcont : ContinuousAt (deriv m) ρ :=
    continuousOn_deriv_resolventTransform_semicircleReal.continuousAt
      (Ioi_mem_nhds (by rwa [zero_add_two_mul_sqrt_one]))
  -- The derivative of the secular sum at the outlier tends to `m'(ρ)`, by monotonicity.
  have hQ : Tendsto (fun k ↦ secSum₂ (hH k) (u k) (μ k)) atTop (𝓝 (deriv m ρ)) := by
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨y, hay, hy⟩ := (((hcont.eventually (lt_mem_nhds ha)).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi ρ))).exists
      filter_upwards [hsep, hμ.eventually (gt_mem_nhds (show ρ < y from hy)),
        (tendsto_secSum₂ hH hu h2 hiso (h2ρ.trans hy)).eventually (lt_mem_nhds hay)]
        with k hk hk' hk''
      exact hk''.trans_le (secSum₂_le_secSum₂ (hH k) (u k) hk hk'.le)
    · obtain ⟨y, hby, hy⟩ := (((hcont.eventually (gt_mem_nhds hb)).filter_mono
        nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT h2ρ)).exists
      filter_upwards [eventually_forall_eigenvalues_lt hH h2 hy.1,
        hμ.eventually (lt_mem_nhds hy.2),
        (tendsto_secSum₂ hH hu h2 hiso hy.1).eventually (gt_mem_nhds hby)] with k hk hk' hk''
      exact (secSum₂_le_secSum₂ (hH k) (u k) hk hk'.le).trans_lt hk''
  have hd : deriv m ρ = ((θ : ℝ) ^ 2 - 1)⁻¹ := by
    simpa [hρ] using deriv_resolventTransform_semicircleReal_add_add_div (a := 0) hθv
  have hd0 : θ ^ 2 * deriv m ρ ≠ 0 := by
    rw [hd]
    have : 1 < θ ^ 2 := by nlinarith
    exact mul_ne_zero (by positivity) (inv_ne_zero (by linarith))
  have hlim : (θ ^ 2 * deriv m ρ)⁻¹ = 1 - 1 / θ ^ 2 := by
    simpa [hρ] using inv_sq_mul_deriv_resolventTransform_semicircleReal_add_add_div (a := 0) hθv
  rw [← hlim]
  refine ((tendsto_const_nhds.mul hQ).inv₀ hd0).congr' ?_
  filter_upwards [hsep] with k hk
  rw [(hH k).norm_star_dotProduct_sq_eq_inv θ ((hH k).notMem_spectrum_of_forall_eigenvalues_lt hk)
    (he k) (he₁ k)]
  rfl

include hH in
/-- **The overlap of a subcritical top eigenvector** (Benaych-Georges–Nadakuditi, Theorem 2.3 and
§3.1). Under the hypotheses of `TauCeti.Probability.tendsto_iSup_eigenvalues_add_smul_vecMulVec`,
for `0 < θ ≤ 1` and any unit eigenvectors `e k` of `H k + θ u uᴴ` for its largest eigenvalue, the
squared overlap `‖uᴴ e k‖ ^ 2` tends to `0`. -/
theorem tendsto_norm_star_dotProduct_sq_of_le_one (hu : ∀ k, ∑ i, ‖u k i‖ ^ 2 = 1)
    (h2 : Tendsto (fun k ↦ ⨆ j, (hH k).eigenvalues j) atTop (𝓝 2))
    (hiso : ∀ z : ℂ, 0 < z.im → Tendsto (fun k ↦ star (u k) ⬝ᵥ (H k - z • 1)⁻¹ *ᵥ u k) atTop
      (𝓝 (resolventTransform (semicircleReal 0 1) z)))
    (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hB : ∀ k, (H k + (θ : ℂ) • vecMulVec (u k) (star (u k))).IsHermitian)
    {e : ∀ k, ι k → ℂ} (he : ∀ k, (H k + (θ : ℂ) • vecMulVec (u k) (star (u k))) *ᵥ e k =
      ((⨆ j, (hB k).eigenvalues j : ℝ) : ℂ) • e k) (he₁ : ∀ k, star (e k) ⬝ᵥ e k = 1) :
    Tendsto (fun k ↦ ‖star (u k) ⬝ᵥ e k‖ ^ 2) atTop (𝓝 0) := by
  set μ : ℕ → ℝ := fun k ↦ ⨆ j, (hB k).eigenvalues j
  have hμ : Tendsto μ atTop (𝓝 2) := by
    simpa [not_lt.2 hθ1] using
      tendsto_iSup_eigenvalues_add_smul_vecMulVec hH hu h2 hiso hθ hB
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun k ↦ ha.trans_le (by positivity),
    fun b hb ↦ ?_⟩
  -- Choose `y > 2` with `m'(y) > (θ² b)⁻¹`, using `m' → +∞` at the edge.
  have hpos : 0 < θ ^ 2 * b := by positivity
  obtain ⟨y, hby, hy⟩ := ((tendsto_deriv_resolventTransform_semicircleReal_nhdsGT_two.eventually
    (eventually_gt_atTop (θ ^ 2 * b)⁻¹)).and self_mem_nhdsWithin).exists
  filter_upwards [hμ.eventually (gt_mem_nhds (show 2 < y from hy)),
    (tendsto_secSum₂ hH hu h2 hiso hy).eventually (lt_mem_nhds hby)] with k hk hk'
  -- The top eigenvalue of the spiked matrix is at least every eigenvalue of `H k`.
  have hμH (j : ι k) : (hH k).eigenvalues j ≤ μ k :=
    ((hH k).eigenvalues_le_eigenvalues_add_smul_vecMulVec hθ.le (u k) (hB k) j).trans
      (le_ciSup (Finite.bddAbove_range _) j)
  have hbound := (hH k).sq_mul_norm_star_dotProduct_sq_mul_sum_le_one θ hμH hk (he k) (he₁ k)
  have h1 : 1 < θ ^ 2 * b * secSum₂ (hH k) (u k) y := by
    have := mul_lt_mul_of_pos_left hk' hpos
    rwa [mul_inv_cancel₀ hpos.ne'] at this
  change θ ^ 2 * ‖star (u k) ⬝ᵥ e k‖ ^ 2 * secSum₂ (hH k) (u k) y ≤ 1 at hbound
  by_contra! hle
  have hQ : 0 ≤ θ ^ 2 * secSum₂ (hH k) (u k) y := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hle hQ]

end Sequences

end TauCeti.Probability
