/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Semicircle.ResolventTransform
public import TauCeti.Analysis.Matrix.Resolvent.Outlier
import TauCeti.Algebra.QuadraticDiscriminant.Sqrt
import TauCeti.Analysis.Matrix.Eigenvalues.Order
import TauCeti.MeasureTheory.Measure.ResolventTransform.Real
import TauCeti.Topology.Order.Lattice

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

The last section turns these candidates into limits for the standard law (`a = 0`, `v = 1`),
whose transform we write `m₀`. For Hermitian matrices `H k` whose largest eigenvalue tends to `2`
and whose isotropic resolvent `uᴴ (H k - z)⁻¹ u` tends to `m₀(z)` in the upper half-plane, the
general theorems of `TauCeti.Analysis.Matrix.Resolvent.Outlier` apply: the largest eigenvalue of
`H k + θ u uᴴ`, `θ ≥ 0`, tends to `θ + 1 / θ` if `θ > 1` and to `2` otherwise, and for `θ > 0` the
squared overlap of its top eigenvectors with `u` tends to `1 - 1 / θ ^ 2` if `θ > 1` and to `0`
otherwise. In the subcritical case the overlap is controlled by the blow-up of `m₀'(x)` as `x`
decreases to the edge `2`
(`TauCeti.Probability.tendsto_deriv_resolventTransform_semicircleReal_nhdsGT`).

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
* `TauCeti.Probability.tendsto_star_dotProduct_inv_sub_ofReal_smul_one_mulVec_semicircleReal`: the
  isotropic semicircle law extends from the upper half-plane to the real axis above the edge.
* `TauCeti.Probability.tendsto_iSup_eigenvalues_add_smul_vecMulVec`: the largest eigenvalue of
  `H k + θ u uᴴ` for Hermitian matrices whose isotropic resolvent tends to that of the standard
  semicircle law.
* `TauCeti.Probability.tendsto_norm_star_dotProduct_sq_of_one_lt`,
  `TauCeti.Probability.tendsto_norm_star_dotProduct_sq_of_le_one`: the squared overlap of its top
  eigenvectors with `u`, for the same matrices.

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

/-! ### The standard semicircle law -/

/-- The edge `a + 2√v` of the standard semicircle law is `2`. -/
private theorem zero_add_two_mul_sqrt_one : (0 : ℝ) + 2 * √((1 : ℝ≥0) : ℝ) = 2 := by simp

/-- For `θ > 1`, the outlier location `θ + θ⁻¹` of the standard semicircle law lies beyond its
edge `2`. -/
private theorem two_lt_add_inv_of_one_lt (hθ : 1 < θ) : 2 < θ + θ⁻¹ := by
  simpa [zero_add_two_mul_sqrt_one] using
    add_two_mul_sqrt_lt_add_add_div (a := 0) (v := 1) (θ := θ) (by simpa using hθ)

/-! ### Spiked matrices with a semicircular isotropic resolvent

Let `H n` be Hermitian matrices whose largest eigenvalue tends to `2` and whose isotropic resolvent
`uᴴ (H n - z)⁻¹ u` in deterministic unit vectors `u = u n` tends to the transform `m(z)` of the
standard semicircle law at every `z` in the upper half-plane. The largest eigenvalue of the spiked
matrix `H n + θ u uᴴ`, `θ ≥ 0`, then tends to `θ + 1 / θ` if `θ > 1` and to `2` otherwise, and for
`θ > 0` the squared overlap of its top eigenvectors with `u` tends to `1 - 1 / θ ^ 2` if `θ > 1`
and to `0` otherwise. These are the semicircular cases of the theorems of
`TauCeti.Analysis.Matrix.Resolvent.Outlier`. -/

section Sequences

open Matrix Complex

variable {ι : ℕ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
  {H : ∀ k, Matrix (ι k) (ι k) ℂ} (hH : ∀ k, (H k).IsHermitian) {u : ∀ k, ι k → ℂ}

include hH in
/-- **The isotropic semicircle law above the edge.** Let `H k` be Hermitian matrices whose
eigenvalues eventually lie below every `y > 2`, and `u k` eventually bounded vectors such that
`uᴴ (H k - z)⁻¹ u` tends to the transform `m(z)` of the standard semicircle law at every `z` in the
upper half-plane. Then `uᴴ (H k - x)⁻¹ u` tends to `m(x)` at every real `x > 2`. -/
theorem tendsto_star_dotProduct_inv_sub_ofReal_smul_one_mulVec_semicircleReal {C : ℝ}
    (hu : ∀ᶠ k in atTop, ∑ i, ‖u k i‖ ^ 2 ≤ C)
    (h2 : ∀ y, 2 < y → ∀ᶠ k in atTop, ∀ j, (hH k).eigenvalues j < y)
    (hiso : ∀ z : ℂ, 0 < z.im → Tendsto (fun k ↦ star (u k) ⬝ᵥ (H k - z • 1)⁻¹ *ᵥ u k) atTop
      (𝓝 (resolventTransform (semicircleReal 0 1) z)))
    (x : ℝ) (hx : 2 < x) :
    Tendsto (fun k ↦ star (u k) ⬝ᵥ (H k - (x : ℂ) • 1)⁻¹ *ᵥ u k) atTop
      (𝓝 ((resolventTransform (semicircleReal 0 1) x : ℝ) : ℂ)) := by
  have hcont : ContinuousAt (resolventTransform (semicircleReal 0 1) : ℂ → ℂ) (x : ℂ) := by
    refine (hasDerivAt_resolventTransform (x : ℂ) ?_).continuousAt
    rintro ⟨t, ht, htx⟩
    rw [Complex.coe_algebraMap, ofReal_inj] at htx
    exact notMem_support_semicircleReal_of_lt (by rwa [zero_add_two_mul_sqrt_one, htx]) ht
  have hne : (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, Complex.closure_setOfPred_lt_im]
    simp
  rw [← Measure.resolventTransform_ofReal]
  exact tendsto_star_dotProduct_inv_sub_smul_one_mulVec_of_le_nhds hH
    (l' := 𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) hu h2 hx nhdsWithin_le_nhds
    (eventually_nhdsWithin_of_forall hiso) (hcont.tendsto.mono_left nhdsWithin_le_nhds)

include hH in
/-- **The largest eigenvalue of a spiked matrix with a semicircular isotropic resolvent**
(Benaych-Georges–Nadakuditi, Theorem 2.1 and §3.1). Let `H k` be Hermitian matrices whose largest
eigenvalue tends to `2`, and `u k` unit vectors such that `uᴴ (H k - z)⁻¹ u` tends to the
transform `m(z)` of the standard semicircle law at every `z` in the upper half-plane. For `θ ≥ 0`
the largest eigenvalue of `H k + θ u uᴴ` tends to `θ + θ⁻¹` if `θ > 1` and to `2` if `θ ≤ 1`. -/
theorem tendsto_iSup_eigenvalues_add_smul_vecMulVec (hu : ∀ k, ∑ i, ‖u k i‖ ^ 2 = 1)
    (h2 : Tendsto (fun k ↦ ⨆ j, (hH k).eigenvalues j) atTop (𝓝 2))
    (hiso : ∀ z : ℂ, 0 < z.im → Tendsto (fun k ↦ star (u k) ⬝ᵥ (H k - z • 1)⁻¹ *ᵥ u k) atTop
      (𝓝 (resolventTransform (semicircleReal 0 1) z)))
    (hθ : 0 ≤ θ) (hB : ∀ k, (H k + (θ : ℂ) • vecMulVec (u k) (star (u k))).IsHermitian) :
    Tendsto (fun k ↦ ⨆ j, (hB k).eigenvalues j) atTop
      (𝓝 (if 1 < θ then θ + θ⁻¹ else 2)) := by
  have hedge {y : ℝ} (hy : 2 < y) : (0 : ℝ) + 2 * √((1 : ℝ≥0) : ℝ) < y := by
    rwa [zero_add_two_mul_sqrt_one]
  have hρ : (0 : ℝ) + θ + ((1 : ℝ≥0) : ℝ) / θ = θ + θ⁻¹ := by simp
  have h2ρ : 2 ≤ if 1 < θ then θ + θ⁻¹ else 2 := by
    split_ifs with hθ1
    exacts [(two_lt_add_inv_of_one_lt hθ1).le, le_rfl]
  refine tendsto_iSup_eigenvalues_add_smul_vecMulVec_of_tendsto_resolvent hH h2
    (tendsto_star_dotProduct_inv_sub_ofReal_smul_one_mulVec_semicircleReal hH
      (.of_forall fun k ↦ (hu k).le) (fun _ ↦ eventually_forall_lt_of_tendsto_ciSup h2) hiso) hθ h2ρ
    (fun y hy hyρ ↦ ?_) (fun y hy ↦ ?_) hB
  · split_ifs at hyρ with hθ1
    · exact (one_add_mul_resolventTransform_semicircleReal_neg_iff (hedge hy)).2
        ⟨by simpa using hθ1, by rwa [hρ]⟩
    · exact absurd hyρ hy.le.not_gt
  · refine (one_add_mul_resolventTransform_semicircleReal_pos_iff (hedge (h2ρ.trans_lt hy))).2 ?_
    split_ifs at hy with hθ1
    exacts [.inr (by rwa [hρ]), .inl (by simpa using not_lt.1 hθ1)]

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
  have hθ0 : 0 < θ := one_pos.trans hθ
  have hθv : √((1 : ℝ≥0) : ℝ) < |θ| := by simpa [abs_of_pos hθ0] using hθ
  have hρ : (0 : ℝ) + θ + ((1 : ℝ≥0) : ℝ) / θ = θ + θ⁻¹ := by simp
  have h2ρ := two_lt_add_inv_of_one_lt hθ
  have hedge : Ioi (0 + 2 * √((1 : ℝ≥0) : ℝ)) ∈ 𝓝 (θ + θ⁻¹) :=
    Ioi_mem_nhds (by rwa [zero_add_two_mul_sqrt_one])
  have hd : deriv (resolventTransform (semicircleReal 0 1) : ℝ → ℝ) (θ + θ⁻¹) =
      (θ ^ 2 - 1)⁻¹ := by
    simpa [hρ] using deriv_resolventTransform_semicircleReal_add_add_div (a := 0) hθv
  have hlim : (θ ^ 2 * deriv (resolventTransform (semicircleReal 0 1) : ℝ → ℝ) (θ + θ⁻¹))⁻¹ =
      1 - 1 / θ ^ 2 := by
    simpa [hρ] using inv_sq_mul_deriv_resolventTransform_semicircleReal_add_add_div (a := 0) hθv
  rw [← hlim]
  refine tendsto_norm_star_dotProduct_sq_of_tendsto_resolvent hH
    (μ := fun k ↦ ⨆ j, (hB k).eigenvalues j) (fun _ ↦ eventually_forall_lt_of_tendsto_ciSup h2)
    (tendsto_star_dotProduct_inv_sub_ofReal_smul_one_mulVec_semicircleReal hH
      (.of_forall fun k ↦ (hu k).le) (fun _ ↦ eventually_forall_lt_of_tendsto_ciSup h2) hiso)
    hθ0.ne' h2ρ (continuousOn_deriv_resolventTransform_semicircleReal.continuousAt hedge)
    (hd ▸ inv_ne_zero (by nlinarith)) ?_ (.of_forall he) (.of_forall he₁)
  simpa [hθ] using tendsto_iSup_eigenvalues_add_smul_vecMulVec hH hu h2 hiso hθ0.le hB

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
  have hblow := tendsto_deriv_resolventTransform_semicircleReal_nhdsGT (a := 0) (v := 1)
  rw [zero_add_two_mul_sqrt_one] at hblow
  refine tendsto_norm_star_dotProduct_sq_zero_of_tendsto_resolvent hH
    (μ := fun k ↦ ⨆ j, (hB k).eigenvalues j)
    (tendsto_star_dotProduct_inv_sub_ofReal_smul_one_mulVec_semicircleReal hH
      (.of_forall fun k ↦ (hu k).le) (fun _ ↦ eventually_forall_lt_of_tendsto_ciSup h2) hiso)
    hθ.ne' hblow ?_ (.of_forall fun k j ↦ ?_) (.of_forall he) (.of_forall he₁)
  · simpa [not_lt.2 hθ1] using
      tendsto_iSup_eigenvalues_add_smul_vecMulVec hH hu h2 hiso hθ.le hB
  · -- The top eigenvalue of the spiked matrix is at least every eigenvalue of `H k`.
    exact ((hH k).eigenvalues_le_eigenvalues_add_smul_vecMulVec hθ.le (u k) (hB k) j).trans
      (le_ciSup (Finite.bddAbove_range _) j)

end Sequences

end TauCeti.Probability
