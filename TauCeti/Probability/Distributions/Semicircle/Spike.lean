/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Data.Fin.Tuple.Sort
public import TauCeti.LinearAlgebra.Matrix.Hermitian.Basic
public import TauCeti.Probability.Distributions.Semicircle.ResolventTransform
import TauCeti.Algebra.QuadraticDiscriminant.Sqrt
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Gap
import TauCeti.Analysis.Matrix.Resolvent.Basic
import TauCeti.Analysis.Matrix.Resolvent.FiniteRank.Delocalization
import TauCeti.Analysis.Matrix.Resolvent.FiniteRank.Eigenvalues
import TauCeti.Analysis.Matrix.Resolvent.FiniteRank.Eigenvectors
import TauCeti.Analysis.Matrix.Resolvent.FiniteRank.SpectralProjector
import TauCeti.Analysis.Real.Inequalities
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Spikes outside the semicircle support

Let `m(z) = ∫ (t - z)⁻¹ d(semicircleReal a v)(t)` be the resolvent transform of the semicircle law
with centre `a`, variance `v` and support `[a - 2√v, a + 2√v]`. This file proves the deterministic
facts behind the outliers of spiked Wigner matrices `H k + U Θ Uᴴ`, where `U = U k` has a fixed
number of columns and `Θ = diagonal θ` is real. Let the eigenvalues of the Hermitian matrices `H k`
eventually lie in every open interval that contains the support, and let the compressed resolvents
`Uᴴ (H k - x)⁻¹ U` tend to `m(x) • 1` at every real `x` off the support. Then, off the support, the
eigenvalues of `H k + U Θ Uᴴ` accumulate exactly at the solutions `x` of the secular equations
`1 + θ i * m(x) = 0`, and the overlaps of their eigenvectors with the columns of `U` are governed by
the derivative `m'(x)`.

The first part studies the secular equation `1 + θ m(x) = 0` of one spike `θ`. The real-axis facts
about `m` are proved in `TauCeti.Probability.Distributions.Semicircle.ResolventTransform`: above the
upper edge, `2 v m(x) + (x - a) = √((x - a)² - 4 v)`, and `m` is negative, strictly increasing and
satisfies `-1 < √v m(x)`. Consequently the equation has a solution above the edge exactly when
`θ > √v`, and the solution is then `ρ(θ) = a + θ + v / θ`; the sign of `1 + θ m(x)` changes there
and nowhere else. Reflecting the law through the origin, which sends centre `a` to `-a`
(`m_{-a,v}(-x) = -m_{a,v}(x)`), gives the same statements below the lower edge for `θ < -√v`, with
the same outlier location `ρ(θ)`. At `ρ(θ)`, `|θ| > √v`, the transform is `-θ⁻¹` and its
derivative is `(θ² - v)⁻¹`, so `(θ² m'(ρ(θ)))⁻¹ = 1 - v / θ²`.

The second part studies the spiked transform `m(z) / (1 + θ m(z))` in the upper half-plane, for
`v ≠ 0`. As `z = x + i η` approaches a real point `x`, its product with `η` tends to `0`, unless
`|θ| > √v` and `x = ρ(θ)`. So for `v ≠ 0` the law with this transform has no atom other than the
outlier. For `v = 0` the semicircle law itself is the point mass at `a`.

The last part turns these facts into limits for Hermitian matrices `H k` with
`Uᴴ (H k - z)⁻¹ U → m(z) • 1`, by the general theorems for finite-rank perturbations in
`TauCeti.Analysis.Matrix.Resolvent.FiniteRank`. For the standard law (`a = 0`, `v = 1`) the
threshold is `|θ| = 1` and the outlier location is `θ + 1 / θ`. For an eigenvector at this outlier,
the squared overlaps with all columns of `U` whose spike is `θ` have a sum that tends to
`1 - 1 / θ²`, which is the theorem of Benaych-Georges and Nadakuditi for spiked Wigner matrices. If
only one column has the spike `θ`, this is the limit of its squared overlap. The compressed spectral
projectors describe in the same way the spectral subspace spanned by all eigenvectors whose
eigenvalues lie in a window around the outlier.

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
* `TauCeti.Probability.add_add_div_notMem_Icc`: the outlier location lies off the support.
* `TauCeti.Probability.tendsto_mul_resolventTransform_semicircleReal_div_one_add_mul`: for `v ≠ 0`,
  the limit `0` of `η * (m(x + η i) / (1 + θ m(x + η i)))` away from the outlier.
* `TauCeti.Probability.tendsto_eigenvalues₀_of_tendsto_resolvent_semicircleReal`,
  `TauCeti.Probability.tendsto_eigenvalues₀_rev_of_tendsto_resolvent_semicircleReal`: the largest
  and the smallest eigenvalues of `H k + U Θ Uᴴ`, for spikes `θ i` in any order.
* `TauCeti.Probability.eventually_forall_eigenvalues_notMem_of_tendsto_resolvent_semicircleReal`:
  there are no other outliers.
* `tendsto_conjTranspose_mul_cfc_indicator_mul_of_tendsto_resolvent_semicircleReal`: the compressed
  spectral projectors at an outlier.
* `tendsto_sum_norm_star_col_dotProduct_sq_of_tendsto_resolvent_semicircleReal`,
  `tendsto_norm_star_col_dotProduct_sq_zero_of_tendsto_resolvent_semicircleReal`: the overlaps of
  eigenvectors with the columns of `U`, at an outlier and away from it.

The isotropic law `Uᴴ (H k - x)⁻¹ U → m(x) • 1` at real points `x` off the support follows from the
one in the upper half-plane, by
`Matrix.tendsto_conjTranspose_mul_inv_sub_ofReal_smul_one_mul_semicircleReal` in
`TauCeti.Analysis.Matrix.Resolvent.Semicircle`.

## Implementation notes

The layout of the first part, on the secular equation, the outlier location and the derivative
there, follows `TauCeti.Probability.Distributions.MarchenkoPastur.Spike`, the analogue for a spiked
sample covariance.

The statements below the lower edge are obtained from those above the upper edge by the reflection
`TauCeti.Probability.resolventTransform_semicircleReal_neg_neg`, applied to `-H k`, `-Θ` and the
centre `-a`. The derivative at the outlier location comes from the derivative formulas on either
side of the support.

## References

* F. Benaych-Georges, R. R. Nadakuditi, *The eigenvalues and eigenvectors of finite, low rank
  perturbations of large random matrices*, Adv. Math. 227 (2011), 494–521, Theorems 2.1–2.3,
  §§3.1, 4 and 5.
* S. T. Belinschi, H. Bercovici, M. Capitaine, M. Février, *Outliers in the spectrum of large
  deformed unitarily invariant models*, Ann. Probab. 45 (2017), 3571–3625, Theorem 2.1.
* N. Noiry, *Spectral measures of spiked random matrices*, J. Theoret. Probab. 34 (2021), 923–952,
  Proposition 2.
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

/-! ### The spiked transform near the real axis -/

section Spiked

open Complex

variable {z : ℂ}

/-- Off the real axis, the function `m(z) / (1 + θ m(z))` times `v + θ ^ 2 - θ (z - a)` is
`v m(z) + θ`. This is the quadratic equation of `m` in terms of the spiked transform. -/
private theorem div_one_add_mul_mul_eq (hz : z.im ≠ 0) :
    resolventTransform (semicircleReal a v) z /
        (1 + θ * resolventTransform (semicircleReal a v) z) * (v + θ ^ 2 - θ * (z - a)) =
      v * resolventTransform (semicircleReal a v) z + θ := by
  rw [div_mul_eq_mul_div, div_eq_iff (one_add_mul_resolventTransform_ne_zero θ hz)]
  linear_combination -(θ : ℂ) * resolventTransform_semicircleReal_quadratic_eq_zero (a := a)
    (v := v) (z := z) (by rintro ⟨x, -, rfl⟩; simp at hz)

/-- At a point `x + η i` above any `x`, the spiked transform times `|v + θ ^ 2 - θ (x - a)|` is
bounded by a constant. For `θ ≠ 0` this factor vanishes exactly at `x = a + θ + v / θ`, whether or
not the spike is large enough to create an outlier there. -/
private theorem norm_div_one_add_mul_mul_le {η : ℝ} (hη : 0 < η) :
    ‖resolventTransform (semicircleReal a v) (x + η * I : ℂ) /
      (1 + θ * resolventTransform (semicircleReal a v) (x + η * I : ℂ))‖ *
        |v + θ ^ 2 - θ * (x - a)| ≤ √(v : ℝ) + |θ| := by
  have hz : (x + η * I : ℂ).im ≠ 0 := by simpa using hη.ne'
  have hre : |v + θ ^ 2 - θ * (x - a)| ≤ ‖(v + θ ^ 2 - θ * ((x + η * I : ℂ) - a) : ℂ)‖ := by
    refine (congrArg abs ?_).trans_le (abs_re_le_norm _)
    simp [← ofReal_pow]
  refine (mul_le_mul_of_nonneg_left hre (norm_nonneg _)).trans ?_
  rw [← norm_mul, div_one_add_mul_mul_eq hz]
  refine (norm_add_le _ _).trans (add_le_add (Real.le_sqrt_of_sq_le ?_) (norm_real θ).le)
  have hnorm (m : ℂ) : ‖(v * m : ℂ)‖ ^ 2 = v * (v * normSq m) := by
    simp only [norm_mul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs, normSq_eq_norm_sq]
    ring
  rw [hnorm]
  exact mul_le_of_le_one_right v.coe_nonneg
    (mul_normSq_resolventTransform_semicircleReal_lt_one hz).le

/-- Let `θ ^ 2 ≤ v`, so that the spike `θ` creates no outlier. At the points `x + η i` above a zero
`x` of `v + θ ^ 2 - θ (x - a)`, the squared modulus of the spiked transform times `|θ| η` is at most
`1`. -/
private theorem norm_div_one_add_mul_sq_mul_le (hθ : θ ^ 2 ≤ v)
    (hx : v + θ ^ 2 - θ * (x - a) = 0) {η : ℝ} (hη : 0 < η) :
    ‖resolventTransform (semicircleReal a v) (x + η * I : ℂ) /
      (1 + θ * resolventTransform (semicircleReal a v) (x + η * I : ℂ))‖ ^ 2 * (|θ| * η) ≤ 1 := by
  have hz : (x + η * I : ℂ).im ≠ 0 := by simpa using hη.ne'
  have hw := div_one_add_mul_mul_eq (a := a) (v := v) (θ := θ) hz
  have hq := mul_normSq_resolventTransform_semicircleReal_lt_one (a := a) (v := v) hz
  have hne := one_add_mul_resolventTransform_ne_zero (μ := semicircleReal a v) θ hz
  set m := resolventTransform (semicircleReal a v) (x + η * I : ℂ)
  set w := m / (1 + θ * m)
  rw [← normSq_eq_norm_sq]
  have hP : normSq w * normSq (1 + θ * m) = normSq m := by
    rw [← normSq_mul, div_mul_cancel₀ _ hne]
  have hQ : normSq w * (|θ| * η) ^ 2 = normSq (v * m + θ) := by
    have hx' : (v + θ ^ 2 - θ * ((x + η * I : ℂ) - a) : ℂ) = ((-(θ * η) : ℝ) : ℂ) * I := by
      have h := congrArg (fun t : ℝ ↦ (t : ℂ)) hx
      push_cast at h ⊢
      linear_combination h
    rw [← hw, hx', mul_pow, sq_abs]
    simp only [normSq_mul, normSq_I, normSq_ofReal]
    ring
  have hQP : normSq (v * m + θ) ≤ v * normSq (1 + θ * m) := by
    have h := mul_nonneg (sub_nonneg.2 hθ) (sub_nonneg.2 hq.le)
    simp only [normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, one_re,
      one_im] at h ⊢
    linear_combination h
  refine (sq_le_one_iff₀ (mul_nonneg (normSq_nonneg _) (by positivity))).1 ?_
  calc (normSq w * (|θ| * η)) ^ 2 = normSq w * normSq (v * m + θ) := by rw [← hQ]; ring
    _ ≤ normSq w * (v * normSq (1 + θ * m)) := mul_le_mul_of_nonneg_left hQP (normSq_nonneg _)
    _ = v * normSq m := by rw [← hP]; ring
    _ ≤ 1 := hq.le

/-- **The spiked transform has no atom away from the outlier.** Let `m` be the resolvent transform
of `semicircleReal a v`, `v ≠ 0`. Then `η * (m(x + η i) / (1 + θ m(x + η i)))` tends to `0` as
`η ↓ 0`, unless `|θ| > √v` and `x` is the outlier location `a + θ + v / θ`. For `a = 0` and `v = 1`,
`m / (1 + θ m)` is the Stieltjes transform of the limiting spectral measure of a rank-one spiked
Wigner matrix in the direction of the spike, which Noiry computes (Proposition 2 and its proof): an
absolutely continuous law on `[-2, 2]`, and for `|θ| > 1` an atom at `θ + 1 / θ`. -/
theorem tendsto_mul_resolventTransform_semicircleReal_div_one_add_mul (hv : v ≠ 0)
    (h : |θ| ≤ √(v : ℝ) ∨ x ≠ a + θ + v / θ) :
    Tendsto (fun η : ℝ ↦ (η : ℂ) * (resolventTransform (semicircleReal a v) (x + η * I : ℂ) /
      (1 + θ * resolventTransform (semicircleReal a v) (x + η * I : ℂ)))) (𝓝[>] 0) (𝓝 0) := by
  have hzero {f : ℝ → ℝ} (hf : Continuous f) (hf₀ : f 0 = 0) : Tendsto f (𝓝[>] 0) (𝓝 0) :=
    (hf.tendsto' 0 0 hf₀).mono_left nhdsWithin_le_nhds
  by_cases hx : v + θ ^ 2 - θ * (x - a) = 0
  · have hθ : θ ≠ 0 := by
      rintro rfl
      simp [hv] at hx
    have hθv : θ ^ 2 ≤ v := by
      rw [← sq_abs, ← Real.le_sqrt (abs_nonneg θ) v.coe_nonneg]
      refine h.resolve_right (not_not.2 ?_)
      field_simp
      linarith
    refine squeeze_zero_norm' ?_ (hzero (f := fun η ↦ √(η / |θ|)) (by fun_prop) (by simp))
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    refine Real.le_sqrt_of_sq_le ((le_div_iff₀ (abs_pos.2 hθ)).2 ?_)
    rw [norm_mul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs]
    linear_combination η * norm_div_one_add_mul_sq_mul_le hθv hx hη
  · refine squeeze_zero_norm' ?_ (hzero (f := fun η ↦ η * ((√(v : ℝ) + |θ|) /
      |v + θ ^ 2 - θ * (x - a)|)) (by fun_prop) (by simp))
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    rw [norm_mul, norm_real, Real.norm_of_nonneg hη.le]
    gcongr
    exact (le_div_iff₀ (abs_pos.2 hx)).2 (norm_div_one_add_mul_mul_le hη)

end Spiked

/-! ### Finite-rank perturbations with a semicircular isotropic resolvent -/

section FiniteRank

open Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {κ : Type*} {l : Filter κ} {ι : κ → Type*} [∀ k, Fintype (ι k)]
  [∀ k, DecidableEq (ι k)] {H : ∀ k, Matrix (ι k) (ι k) 𝕜} (hH : ∀ k, (H k).IsHermitian)

/-- The closed form of the outlier location: with `t = max θ √v`, the number `a + t + v / t` is the
outlier location `a + θ + v / θ` if `θ > √v` and the upper edge `a + 2√v` if `θ ≤ √v`. -/
private theorem add_max_add_div_max (a : ℝ) (v : ℝ≥0) (θ : ℝ) :
    a + max θ √(v : ℝ) + v / max θ √(v : ℝ) =
      if √(v : ℝ) < θ then a + θ + v / θ else a + 2 * √(v : ℝ) := by
  rw [add_assoc, Real.max_sqrt_add_div_max_sqrt, add_ite, add_assoc]

/-- Above the edge, `1 + θ m(x)` is negative below the point `a + t + v / t`, `t = max θ √v`. -/
private theorem one_add_mul_neg_of_lt_add_max (hx : a + 2 * √(v : ℝ) < x)
    (h : x < a + max θ √(v : ℝ) + v / max θ √(v : ℝ)) :
    1 + θ * resolventTransform (semicircleReal a v) x < 0 := by
  rw [add_max_add_div_max] at h
  split_ifs at h with hθ
  exacts [(one_add_mul_resolventTransform_semicircleReal_neg_iff hx).2 ⟨hθ, h⟩,
    absurd h hx.not_gt]

/-- Above the edge, `1 + θ m(x)` is positive above the point `a + t + v / t`, `t = max θ √v`. -/
private theorem one_add_mul_pos_of_add_max_lt (hx : a + 2 * √(v : ℝ) < x)
    (h : a + max θ √(v : ℝ) + v / max θ √(v : ℝ) < x) :
    0 < 1 + θ * resolventTransform (semicircleReal a v) x := by
  rw [add_max_add_div_max] at h
  refine (one_add_mul_resolventTransform_semicircleReal_pos_iff hx).2 ?_
  split_ifs at h with hθ
  exacts [.inr h, .inl (not_lt.1 hθ)]

include hH in
/-- **The top eigenvalues of a finite-rank perturbation in the semicircular case**
(Benaych-Georges–Nadakuditi, Theorem 2.1). Let the eigenvalues of the Hermitian matrices `H k`
eventually lie below every `y` above the edge `a + 2√v` of `semicircleReal a v`. Let
`Uᴴ (H k - x)⁻¹ U` tend to `m(x) • 1` at every real `x` above the edge, where `m` is the resolvent
transform of `semicircleReal a v` and `U = U k` has `r` columns. The real numbers `θ i` may come in
any order; let `θ'` be the value with index `j` in their nonincreasing rearrangement, counted from
`0`. Then the eigenvalue with index `j` of `H k + U Θ Uᴴ`, `Θ = diagonal θ`, in decreasing order,
tends to `a + t + v / t` with `t = max θ' √v` if `j < r`, and to `a + 2√v` if `j ≥ r`. The first
limit is the outlier location `a + θ' + v / θ'` if `θ' > √v`, and the edge otherwise. If the limit
is the edge, it is also assumed that for every `y` below the edge eventually more than
`j + #{i | θ i < 0}` eigenvalues of `H k` exceed `y`. -/
theorem tendsto_eigenvalues₀_of_tendsto_resolvent_semicircleReal {r : ℕ}
    {U : ∀ k, Matrix (ι k) (Fin r) 𝕜} {θ : Fin r → ℝ}
    (hb : ∀ y, a + 2 * √(v : ℝ) < y → ∀ᶠ k in l, ∀ j, (hH k).eigenvalues j < y) {j : ℕ}
    (hbulk : (∀ h : j < r, θ (Tuple.sort θ (Fin.rev ⟨j, h⟩)) ≤ √(v : ℝ)) →
      ∀ y, y < a + 2 * √(v : ℝ) → ∀ᶠ k in l,
        j + Finset.card {i | θ i < 0} < Finset.card {i | y < (hH k).eigenvalues₀ i})
    (hiso : ∀ x : ℝ, a + 2 * √(v : ℝ) < x → Tendsto (fun k ↦
      (U k)ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * U k) l
        (𝓝 (((resolventTransform (semicircleReal a v) x : ℝ) : 𝕜) • 1)))
    {μ : κ → ℝ} (hμ : ∀ᶠ k in l, ∃ h : j < Fintype.card (ι k),
      ((hH k).add_mul_diagonal_ofReal_mul_conjTranspose (U k) θ).eigenvalues₀ ⟨j, h⟩ = μ k) :
    Tendsto μ l (𝓝 (if h : j < r then
      a + max (θ (Tuple.sort θ (Fin.rev ⟨j, h⟩))) √(v : ℝ) +
        v / max (θ (Tuple.sort θ (Fin.rev ⟨j, h⟩))) √(v : ℝ) else a + 2 * √(v : ℝ))) := by
  set ρ := fun i ↦ a + max (θ i) √(v : ℝ) + v / max (θ i) √(v : ℝ)
  have hB (k : κ) := (hH k).add_mul_diagonal_ofReal_mul_conjTranspose (U k) θ
  have hneg (i : Fin r) (x : ℝ) := one_add_mul_neg_of_lt_add_max (a := a) (v := v) (x := x)
    (θ := θ i)
  have hpos (i : Fin r) (x : ℝ) := one_add_mul_pos_of_add_max_lt (a := a) (v := v) (x := x)
    (θ := θ i)
  split_ifs with hj
  · -- The limits `ρ i` are nonincreasing after the same rearrangement as the `θ i`.
    set σ : Equiv.Perm (Fin r) := Fin.revPerm.trans (Tuple.sort θ)
    have hρ : Antitone (ρ ∘ σ) := fun i i' hi ↦ by
      have h := Real.monotoneOn_add_div_Ici_sqrt v.coe_nonneg (le_max_right (θ (σ i')) _)
        (le_max_right (θ (σ i)) _)
        (max_le_max_right _ (Tuple.monotone_sort θ (Fin.rev_le_rev.2 hi)))
      simpa only [ρ, Function.comp_apply, add_assoc, add_le_add_iff_left] using h
    have hcard (p : ℝ → Prop) [DecidablePred p] :
        Finset.card {i | p ((ρ ∘ σ) i)} = Finset.card {i | p (ρ i)} :=
      Finset.card_equiv σ (by simp)
    have hedge : a + 2 * √(v : ℝ) ≤ ρ (σ ⟨j, hj⟩) := by
      simp only [ρ, add_max_add_div_max]
      split_ifs with h
      exacts [(add_two_mul_sqrt_lt_add_add_div h).le, le_rfl]
    refine tendsto_eigenvalues₀_of_tendsto_resolvent hH (ρ := ρ) (r := j) hB hb hiso hneg hpos
      hedge (fun h ↦ hbulk fun _ ↦ ?_) ?_ (fun _ ↦ ?_) hμ
    · -- A spike above the threshold has a limit above the edge.
      refine not_lt.1 fun (hlt : √(v : ℝ) < θ (σ ⟨j, hj⟩)) ↦ ?_
      simp only [ρ, add_max_add_div_max, ite_eq_left hlt] at h
      exact (add_two_mul_sqrt_lt_add_add_div hlt).ne' h
    · rw [← hcard]
      exact not_lt.1 (mt (Tuple.lt_card_gt_iff_apply_gt_of_antitone hρ (j := ⟨j, hj⟩)).1
        (lt_irrefl _))
    · rw [← hcard]
      exact (Tuple.lt_card_ge_iff_apply_ge_of_antitone hρ (j := ⟨j, hj⟩)).2 le_rfl
  · refine tendsto_eigenvalues₀_of_tendsto_resolvent hH (r := j) hB hb hiso hneg hpos le_rfl
      (fun _ ↦ hbulk fun h ↦ absurd h hj) ?_ (fun h ↦ absurd h (lt_irrefl _)) hμ
    exact (Finset.card_le_univ _).trans (by simpa using not_lt.1 hj)

/-! #### Reflection -/

/-- Below the lower edge, the isotropic law for `H k` is the isotropic law for `-H k` above the
upper edge of the reflected semicircle law. -/
private theorem tendsto_conjTranspose_mul_inv_neg_sub_smul_one_mul {m : Type*} [DecidableEq m]
    {U : ∀ k, Matrix (ι k) m 𝕜}
    (hiso : ∀ x : ℝ, x < a - 2 * √(v : ℝ) → Tendsto (fun k ↦
      (U k)ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * U k) l
        (𝓝 (((resolventTransform (semicircleReal a v) x : ℝ) : 𝕜) • 1)))
    (x : ℝ) (hx : -a + 2 * √(v : ℝ) < x) :
    Tendsto (fun k ↦ (U k)ᴴ * (-H k - (x : 𝕜) • 1)⁻¹ * U k) l
      (𝓝 (((resolventTransform (semicircleReal (-a) v) x : ℝ) : 𝕜) • 1)) := by
  simp only [inv_neg_sub_smul_one, ← RCLike.ofReal_neg, Matrix.mul_neg, Matrix.neg_mul]
  refine (hiso (-x) (by linarith)).neg.trans_eq ?_
  rw [← neg_smul, ← RCLike.ofReal_neg, ← resolventTransform_semicircleReal_neg_neg, neg_neg]

/-- The reflected perturbation `-(H + U Θ Uᴴ)` is the perturbation of `-H` with the spikes
`-θ i`. -/
private theorem neg_add_mul_diagonal_ofReal_mul_conjTranspose {n m : Type*} [Fintype m]
    [DecidableEq m] (H : Matrix n n 𝕜) (U : Matrix n m 𝕜) (θ : m → ℝ) :
    -(H + U * diagonal (fun i ↦ (θ i : 𝕜)) * Uᴴ) =
      -H + U * diagonal (fun i ↦ ((-θ i : ℝ) : 𝕜)) * Uᴴ := by
  simpa only [RCLike.ofReal_neg] using neg_add_mul_diagonal_mul H U _ Uᴴ

/-- If the eigenvalues of `H k` eventually lie above every `y` below the lower edge, then those of
`-H k` eventually lie below every `y` above the upper edge of the reflected semicircle law. -/
private theorem eventually_forall_eigenvalues_neg_lt
    (hb : ∀ y, y < a - 2 * √(v : ℝ) → ∀ᶠ k in l, ∀ j, y < (hH k).eigenvalues j) (y : ℝ)
    (hy : -a + 2 * √(v : ℝ) < y) : ∀ᶠ k in l, ∀ j, (hH k).neg.eigenvalues j < y := by
  filter_upwards [hb (-y) (by linarith)] with k hk j
  obtain ⟨i, hi⟩ := (hH k).exists_eigenvalues_eq_neg (hH k).neg rfl j
  linarith [hk i]

/-- The nonincreasing rearrangement of the numbers `-θ i` is the negative of the nondecreasing
rearrangement of the numbers `θ i`. -/
private theorem apply_sort_neg_rev {r : ℕ} (θ : Fin r → ℝ) (j : Fin r) :
    θ (Tuple.sort (fun i ↦ -θ i) (Fin.rev j)) = θ (Tuple.sort θ j) := by
  refine congrFun (Tuple.comp_sort_eq_comp_iff_monotone
    (σ := Fin.revPerm.trans (Tuple.sort fun i ↦ -θ i)).2 fun i i' hi ↦ ?_) j
  exact neg_le_neg_iff.1 (Tuple.monotone_sort (fun i ↦ -θ i) (Fin.rev_le_rev.2 hi))

include hH in
/-- **The bottom eigenvalues of a finite-rank perturbation in the semicircular case**
(Benaych-Georges–Nadakuditi, Theorem 2.1). This is the reflection of
`TauCeti.Probability.tendsto_eigenvalues₀_of_tendsto_resolvent_semicircleReal` at the lower edge
`a - 2√v`. Let `θ'` be the value with index `j` in the nondecreasing rearrangement of the numbers
`θ i`, counted from `0`. Then the eigenvalue with index `j` of `H k + U Θ Uᴴ`, `Θ = diagonal θ`, in
increasing order, tends to `a + t + v / t` with `t = min θ' (-√v)` if `j < r`, and to `a - 2√v` if
`j ≥ r`. The first limit is the outlier location `a + θ' + v / θ'` if `θ' < -√v`, and the edge
otherwise. If the limit is the edge, it is also assumed that for every `y` above the edge eventually
more than `j + #{i | 0 < θ i}` eigenvalues of `H k` lie below `y`. -/
theorem tendsto_eigenvalues₀_rev_of_tendsto_resolvent_semicircleReal {r : ℕ}
    {U : ∀ k, Matrix (ι k) (Fin r) 𝕜} {θ : Fin r → ℝ}
    (hb : ∀ y, y < a - 2 * √(v : ℝ) → ∀ᶠ k in l, ∀ j, y < (hH k).eigenvalues j) {j : ℕ}
    (hbulk : (∀ h : j < r, -√(v : ℝ) ≤ θ (Tuple.sort θ ⟨j, h⟩)) →
      ∀ y, a - 2 * √(v : ℝ) < y → ∀ᶠ k in l,
        j + Finset.card {i | 0 < θ i} < Finset.card {i | (hH k).eigenvalues₀ i < y})
    (hiso : ∀ x : ℝ, x < a - 2 * √(v : ℝ) → Tendsto (fun k ↦
      (U k)ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * U k) l
        (𝓝 (((resolventTransform (semicircleReal a v) x : ℝ) : 𝕜) • 1)))
    {μ : κ → ℝ} (hμ : ∀ᶠ k in l, ∃ h : j < Fintype.card (ι k),
      ((hH k).add_mul_diagonal_ofReal_mul_conjTranspose (U k) θ).eigenvalues₀
        (Fin.rev ⟨j, h⟩) = μ k) :
    Tendsto μ l (𝓝 (if h : j < r then
      a + min (θ (Tuple.sort θ ⟨j, h⟩)) (-√(v : ℝ)) +
        v / min (θ (Tuple.sort θ ⟨j, h⟩)) (-√(v : ℝ)) else a - 2 * √(v : ℝ))) := by
  have key := tendsto_eigenvalues₀_of_tendsto_resolvent_semicircleReal (fun k ↦ (hH k).neg)
    (a := -a) (v := v) (θ := fun i ↦ -θ i) (j := j) (μ := fun k ↦ -μ k)
    (eventually_forall_eigenvalues_neg_lt hH hb) (fun hj y hy ↦ ?_)
    (tendsto_conjTranspose_mul_inv_neg_sub_smul_one_mul hiso) ?_
  · refine (key.neg.congr fun k ↦ neg_neg (μ k)).trans_eq (congrArg 𝓝 ?_)
    split_ifs with h
    · rw [apply_sort_neg_rev θ, ← neg_neg √(v : ℝ), max_neg_neg, neg_neg, div_neg]
      ring
    · ring
  · filter_upwards [hbulk (fun h ↦ neg_le.1 (apply_sort_neg_rev θ ⟨j, h⟩ ▸ hj h)) (-y)
      (by linarith)] with k hk
    simp only [Left.neg_neg_iff]
    refine hk.trans_eq (Finset.card_equiv Fin.revPerm fun i ↦ ?_)
    simp [(hH k).eigenvalues₀_neg, lt_neg]
  · filter_upwards [hμ] with k ⟨h, hk⟩
    exact ⟨h, by rw [← hk, ← IsHermitian.eigenvalues₀_neg, IsHermitian.eigenvalues₀_congr
      (neg_add_mul_diagonal_ofReal_mul_conjTranspose (H k) (U k) θ)]⟩

/-! #### Outliers on both sides of the support -/

/-- At the outlier location `a + t + v / t`, `|t| > √v`, the secular function `1 + θ m` vanishes
exactly for `θ = t`. -/
private theorem one_add_mul_resolventTransform_add_add_div_eq_zero_iff {t θ : ℝ}
    (ht : √(v : ℝ) < |t|) :
    1 + θ * resolventTransform (semicircleReal a v) (a + t + v / t) = 0 ↔ θ = t := by
  have ht₀ : t ≠ 0 := abs_pos.1 ((Real.sqrt_nonneg _).trans_lt ht)
  rw [resolventTransform_semicircleReal_add_add_div ht, mul_neg, ← sub_eq_add_neg, sub_eq_zero,
    eq_comm, mul_inv_eq_one₀ ht₀]

/-- The outlier location `a + t + v / t`, `|t| > √v`, lies off the support. -/
theorem add_add_div_notMem_Icc {t : ℝ} (ht : √(v : ℝ) < |t|) :
    a + t + v / t ∉ Icc (a - 2 * √(v : ℝ)) (a + 2 * √(v : ℝ)) := fun h ↦
  (Real.two_mul_sqrt_lt_abs_add_div v.coe_nonneg ht).not_ge
    (abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩)

/-- At the outlier location `a + t + v / t`, `|t| > √v`, the transform has a positive derivative. -/
private theorem hasDerivAt_resolventTransform_add_add_div {t : ℝ} (ht : √(v : ℝ) < |t|) :
    0 < deriv (resolventTransform (semicircleReal a v) : ℝ → ℝ) (a + t + v / t) ∧
      HasDerivAt (resolventTransform (semicircleReal a v) : ℝ → ℝ)
        (deriv (resolventTransform (semicircleReal a v)) (a + t + v / t)) (a + t + v / t) := by
  have h : 0 < deriv (resolventTransform (semicircleReal a v) : ℝ → ℝ) (a + t + v / t) := by
    rw [deriv_resolventTransform_semicircleReal_add_add_div ht]
    exact inv_pos.2 (sub_pos.2 (by
      simpa only [sq_abs] using (Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt ht)).1 ht))
  exact ⟨h, (differentiableAt_of_deriv_ne_zero h.ne').hasDerivAt⟩

variable {m : Type*} [Fintype m] [DecidableEq m] {U : ∀ k, Matrix (ι k) m 𝕜} {θ : m → ℝ}

include hH in
/-- `eventually_forall_eigenvalues_notMem_of_tendsto_resolvent_semicircleReal` for a closed set `K`
above the upper edge. -/
private theorem eventually_forall_eigenvalues_notMem_of_lt
    (hb : ∀ y, a + 2 * √(v : ℝ) < y → ∀ᶠ k in l, ∀ j, (hH k).eigenvalues j < y)
    (hiso : ∀ x : ℝ, a + 2 * √(v : ℝ) < x → Tendsto (fun k ↦
      (U k)ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * U k) l
        (𝓝 (((resolventTransform (semicircleReal a v) x : ℝ) : 𝕜) • 1)))
    {K : Set ℝ} (hK : IsClosed K) (hKb : ∀ x ∈ K, a + 2 * √(v : ℝ) < x)
    (hKθ : ∀ i, √(v : ℝ) < θ i → a + θ i + v / θ i ∉ K) :
    ∀ᶠ k in l, ∀ j,
      ((hH k).add_mul_diagonal_ofReal_mul_conjTranspose (U k) θ).eigenvalues j ∉ K := by
  refine eventually_forall_eigenvalues_notMem_of_tendsto_resolvent hH _ hb hiso
    (fun i x ↦ one_add_mul_neg_of_lt_add_max) (fun i x ↦ one_add_mul_pos_of_add_max_lt) hK hKb
    fun i hi ↦ ?_
  rw [add_max_add_div_max] at hi
  split_ifs at hi with h
  exacts [hKθ i h hi, lt_irrefl _ (hKb _ hi)]

section Outliers

variable (hb : ∀ y, a + 2 * √(v : ℝ) < y → ∀ᶠ k in l, ∀ j, (hH k).eigenvalues j < y)
  (hb' : ∀ y, y < a - 2 * √(v : ℝ) → ∀ᶠ k in l, ∀ j, y < (hH k).eigenvalues j)
  (hiso : ∀ x : ℝ, x ∉ Icc (a - 2 * √(v : ℝ)) (a + 2 * √(v : ℝ)) → Tendsto (fun k ↦
    (U k)ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * U k) l
      (𝓝 (((resolventTransform (semicircleReal a v) x : ℝ) : 𝕜) • 1)))

include hH hb hb' hiso

/-- **No other outliers in the semicircular case** (Benaych-Georges–Nadakuditi, Theorem 2.1). Let
the eigenvalues of the Hermitian matrices `H k` eventually lie in every open interval that contains
the support `[a - 2√v, a + 2√v]` of `semicircleReal a v`, and let `Uᴴ (H k - x)⁻¹ U` tend to
`m(x) • 1` at every real `x` off the support, where `m` is the resolvent transform of
`semicircleReal a v`. Then a closed set `K` off the support that contains no outlier location
`a + θ i + v / θ i`, `|θ i| > √v`, eventually contains no eigenvalue of `H k + U Θ Uᴴ`,
`Θ = diagonal θ`. -/
theorem eventually_forall_eigenvalues_notMem_of_tendsto_resolvent_semicircleReal
    {K : Set ℝ} (hK : IsClosed K) (hKI : Disjoint K (Icc (a - 2 * √(v : ℝ)) (a + 2 * √(v : ℝ))))
    (hKθ : ∀ i, √(v : ℝ) < |θ i| → a + θ i + v / θ i ∉ K) :
    ∀ᶠ k in l, ∀ j,
      ((hH k).add_mul_diagonal_ofReal_mul_conjTranspose (U k) θ).eigenvalues j ∉ K := by
  have hv := Real.sqrt_nonneg (v : ℝ)
  have h₁ := eventually_forall_eigenvalues_notMem_of_lt (K := K ∩ Ici (a + 2 * √(v : ℝ))) hH hb
    (fun x hx ↦ hiso x fun h ↦ hx.not_ge h.2) (hK.inter isClosed_Ici)
    (fun x hx ↦ lt_of_le_of_ne hx.2 (by
      rintro rfl
      exact Set.disjoint_left.1 hKI hx.1 ⟨by linarith, le_rfl⟩))
    fun i hi h ↦ hKθ i (hi.trans_le (le_abs_self _)) h.1
  have h₂ := eventually_forall_eigenvalues_notMem_of_lt (fun k ↦ (hH k).neg) (a := -a) (v := v)
    (θ := fun i ↦ -θ i) (K := Neg.neg ⁻¹' (K ∩ Iic (a - 2 * √(v : ℝ))))
    (eventually_forall_eigenvalues_neg_lt hH hb')
    (tendsto_conjTranspose_mul_inv_neg_sub_smul_one_mul fun x hx ↦ hiso x fun h ↦ hx.not_ge h.1)
    ((hK.inter isClosed_Iic).preimage continuous_neg) (fun x hx ↦ ?_) fun i hi h ↦ ?_
  · filter_upwards [h₁, h₂] with k hk₁ hk₂ j hj
    rcases le_or_gt (a + 2 * √(v : ℝ))
      (((hH k).add_mul_diagonal_ofReal_mul_conjTranspose (U k) θ).eigenvalues j) with h | h
    · exact hk₁ j ⟨hj, h⟩
    · obtain ⟨i, hi⟩ := ((hH k).neg.add_mul_diagonal_ofReal_mul_conjTranspose (U k)
        fun i ↦ -θ i).exists_eigenvalues_eq_neg
          ((hH k).add_mul_diagonal_ofReal_mul_conjTranspose (U k) θ)
          (by rw [← neg_add_mul_diagonal_ofReal_mul_conjTranspose, neg_neg]) j
      refine hk₂ i ?_
      rw [Set.mem_preimage, hi, neg_neg]
      exact ⟨hj, not_lt.1 fun h' ↦ Set.disjoint_left.1 hKI hj ⟨h'.le, h.le⟩⟩
  · have h : -x ≠ a - 2 * √(v : ℝ) := fun h ↦
      Set.disjoint_left.1 hKI hx.1 (h ▸ ⟨le_rfl, by linarith⟩)
    linarith [lt_of_le_of_ne hx.2 h]
  · refine hKθ i (hi.trans_le (neg_le_abs _)) (Set.mem_of_eq_of_mem ?_ h.1)
    rw [div_neg]
    ring

/-- **The spectral projector at an outlier in the semicircular case.** This extends the limits of
the overlaps of individual eigenvectors (Benaych-Georges–Nadakuditi, Theorem 2.2) to the compression
of the whole spectral projector, as in Belinschi–Bercovici–Capitaine–Février, Theorem 2.1 (3). Let
the eigenvalues of the Hermitian matrices `H k` eventually lie in every open interval that contains
the support `[a - 2√v, a + 2√v]` of `semicircleReal a v`, and let `Uᴴ (H k - x)⁻¹ U` tend to
`m(x) • 1` at every real `x` off the support, where `m` is the resolvent transform of
`semicircleReal a v`. Let `|t| > √v`, and let `Ω` be a neighbourhood of the outlier location
`ρ = a + t + v / t` whose closure lies off the support and contains no outlier location of a
`θ i ≠ t`. If `f` is continuous at `ρ`, then `Uᴴ (1_Ω f)(H k + U Θ Uᴴ) U`, `Θ = diagonal θ`, tends
to the diagonal matrix with entries `f ρ * (1 - v / t ^ 2)` at the indices `i` with `θ i = t`, and
`0` at the others. For `f = 1` the middle factor is the spectral projector on `Ω`. -/
theorem tendsto_conjTranspose_mul_cfc_indicator_mul_of_tendsto_resolvent_semicircleReal {t : ℝ}
    (ht : √(v : ℝ) < |t|) {Ω : Set ℝ} (hΩ : Ω ∈ 𝓝 (a + t + v / t))
    (hΩI : Disjoint (closure Ω) (Icc (a - 2 * √(v : ℝ)) (a + 2 * √(v : ℝ))))
    (hΩθ : ∀ i, √(v : ℝ) < |θ i| → a + θ i + v / θ i ∈ closure Ω → θ i = t) {f : ℝ → ℝ}
    (hf : ContinuousAt f (a + t + v / t)) :
    Tendsto (fun k ↦ (U k)ᴴ * cfc (Ω.indicator f)
      (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ) * U k) l (𝓝 (diagonal fun i ↦
        if θ i = t then ((f (a + t + v / t) * (1 - v / t ^ 2) : ℝ) : 𝕜) else 0)) := by
  obtain ⟨hpos, hderiv⟩ := hasDerivAt_resolventTransform_add_add_div (a := a) ht
  have hρ := add_add_div_notMem_Icc (a := a) ht
  obtain ⟨δ, hδ, hgap⟩ := exists_eventually_le_norm_eigenvalues_sub_ofReal hH hb hb' hρ
  have key := tendsto_conjTranspose_mul_cfc_indicator_mul_of_forall_eventually_abs_le hH
    (fun k ↦ (hH k).add_mul_diagonal_ofReal_mul_conjTranspose (U k) θ) hδ hgap
    ((isClosed_Icc.isOpen_compl.eventually_mem hρ).mono hiso) hderiv hpos.ne' hΩ
    (fun ε hε ↦ ?_) hf
  · refine key.trans_eq (congrArg 𝓝 (congrArg diagonal (funext fun i ↦ ?_)))
    simp only [one_add_mul_resolventTransform_add_add_div_eq_zero_iff ht]
    refine ite_congr rfl (fun h ↦ ?_) fun _ ↦ rfl
    rw [h, div_eq_mul_inv, inv_sq_mul_deriv_resolventTransform_semicircleReal_add_add_div ht]
  · -- The part of the closure of `Ω` away from `ρ` is a closed set without outliers.
    filter_upwards [eventually_forall_eigenvalues_notMem_of_tendsto_resolvent_semicircleReal hH
      hb hb' hiso (isClosed_closure.sdiff (Metric.isOpen_ball (x := a + t + v / t) (ε := ε)))
      (hΩI.mono_left Set.sdiff_subset) fun i hi h ↦
        h.2 (by rw [hΩθ i hi h.1]; exact Metric.mem_ball_self hε)] with k hk j hj
    by_contra! hlt
    exact hk j ⟨subset_closure hj, fun h ↦
      hlt.not_gt (by rwa [Metric.mem_ball, Real.dist_eq] at h)⟩

end Outliers

include hH in
/-- **The overlap of an outlier eigenvector in the semicircular case** (Benaych-Georges–Nadakuditi,
Theorem 2.2). Let `|t| > √v`, let the eigenvalues of the Hermitian matrices `H k` eventually have
distance at least `δ > 0` from the outlier location `ρ = a + t + v / t`, and let `Uᴴ (H k - x)⁻¹ U`
tend to `m(x) • 1` at every real `x` in a neighbourhood of `ρ`, where `m` is the resolvent transform
of `semicircleReal a v`. Let `e k` be unit eigenvectors of `H k + U Θ Uᴴ`, `Θ = diagonal θ`, for
eigenvalues that tend to `ρ`. Then the sum of the squared overlaps of `e k` with the columns `i` of
`U k` such that `θ i = t` tends to `1 - v / t ^ 2`. Nothing is assumed about the eigenvalues of
`H k` at the edges of the support, or about the other eigenvalues of `H k + U Θ Uᴴ`. -/
theorem tendsto_sum_norm_star_col_dotProduct_sq_of_tendsto_resolvent_semicircleReal {t δ : ℝ}
    (ht : √(v : ℝ) < |t|) (hδ : 0 < δ) (hgap : ∀ᶠ k in l, ∀ j,
      δ ≤ ‖((hH k).eigenvalues j : 𝕜) - ((a + t + v / t : ℝ) : 𝕜)‖)
    (hiso : ∀ᶠ x : ℝ in 𝓝 (a + t + v / t), Tendsto (fun k ↦
      (U k)ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * U k) l
        (𝓝 (((resolventTransform (semicircleReal a v) x : ℝ) : 𝕜) • 1)))
    {μ : κ → ℝ} (hμ : Tendsto μ l (𝓝 (a + t + v / t))) {e : ∀ k, ι k → 𝕜}
    (he : ∀ᶠ k in l,
      (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ) *ᵥ e k = (μ k : 𝕜) • e k)
    (he₁ : ∀ᶠ k in l, star (e k) ⬝ᵥ e k = 1) :
    Tendsto (fun k ↦ ∑ i with θ i = t, ‖star ((U k).col i) ⬝ᵥ e k‖ ^ 2) l
      (𝓝 (1 - v / t ^ 2)) := by
  obtain ⟨hpos, hderiv⟩ := hasDerivAt_resolventTransform_add_add_div (a := a) ht
  have key := tendsto_sum_norm_star_col_dotProduct_sq_of_tendsto_resolvent hH hδ hgap hiso hderiv
    hpos.ne' hμ he he₁
  simp only [one_add_mul_resolventTransform_add_add_div_eq_zero_iff ht] at key
  refine key.trans_eq (congrArg 𝓝 ?_)
  rw [← inv_sq_mul_deriv_resolventTransform_semicircleReal_add_add_div (a := a) ht,
    resolventTransform_semicircleReal_add_add_div ht, neg_sq, inv_pow, mul_inv, div_eq_mul_inv]

end FiniteRank

section UpperHalfPlane

open Matrix Complex

/-- **Vanishing overlaps in the semicircular case.** Let the matrices `H k` be eventually Hermitian,
and let `Uᴴ (H k - z)⁻¹ U` tend to `m(z) • 1` at every `z` in the upper half-plane, where `m` is the
resolvent transform of `semicircleReal a v`, `v ≠ 0`. Let `e k` be unit eigenvectors of
`H k + U Θ Uᴴ`, `Θ = diagonal θ`, for eigenvalues that tend to `x`. Then the squared overlap of
`e k` with the column `i` of `U k` tends to `0`, unless `|θ i| > √v` and `x` is the outlier location
`a + θ i + v / θ i`. The point `x` may lie on the support or at its edge, and nothing is assumed
about the other eigenvalues.

Benaych-Georges and Nadakuditi prove this at the outliers of other spikes (Theorem 2.2) and, for
rank-one perturbations, at the edge (Theorem 2.3). -/
theorem tendsto_norm_star_col_dotProduct_sq_zero_of_tendsto_resolvent_semicircleReal
    {κ : Type*} {l : Filter κ} {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    {H : ∀ k, Matrix (ι k) (ι k) ℂ} (hH : ∀ᶠ k in l, (H k).IsHermitian) {m : Type*} [Fintype m]
    [DecidableEq m] {U : ∀ k, Matrix (ι k) m ℂ} (hiso : ∀ z : ℂ, 0 < z.im → Tendsto (fun k ↦
      (U k)ᴴ * (H k - z • 1)⁻¹ * U k) l (𝓝 (resolventTransform (semicircleReal a v) z • 1)))
    (hv : v ≠ 0) {θ : m → ℝ} {i : m} (hi : |θ i| ≤ √(v : ℝ) ∨ x ≠ a + θ i + v / θ i) {μ : κ → ℝ}
    (hμ : Tendsto μ l (𝓝 x)) {e : ∀ k, ι k → ℂ}
    (he : ∀ᶠ k in l,
      (H k + U k * diagonal (fun i ↦ (θ i : ℂ)) * (U k)ᴴ) *ᵥ e k = (μ k : ℂ) • e k)
    (he₁ : ∀ᶠ k in l, star (e k) ⬝ᵥ e k = 1) :
    Tendsto (fun k ↦ ‖star ((U k).col i) ⬝ᵥ e k‖ ^ 2) l (𝓝 0) := by
  have hz {η : ℝ} (hη : 0 < η) : 0 < (x + η * I : ℂ).im := by simpa using hη
  refine tendsto_norm_star_col_dotProduct_sq_zero_of_tendsto_im_of_smul_one hH
    (σ := fun η ↦ resolventTransform (semicircleReal a v) (x + η * I : ℂ))
    (eventually_nhdsWithin_of_forall fun η hη ↦ hiso _ (hz hη))
    (eventually_nhdsWithin_of_forall fun η hη j ↦
      one_add_mul_resolventTransform_ne_zero (θ j) (hz hη).ne') ?_ hμ he he₁
  simpa [Function.comp_def] using (Complex.continuous_im.tendsto 0).comp
    (tendsto_mul_resolventTransform_semicircleReal_div_one_add_mul hv hi)

end UpperHalfPlane

end TauCeti.Probability
