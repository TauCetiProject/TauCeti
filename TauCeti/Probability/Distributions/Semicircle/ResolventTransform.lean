/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.ResolventTransform.Expansion
public import TauCeti.Probability.Distributions.Semicircle.Moments
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.QuadraticDiscriminant.Sqrt
import TauCeti.Analysis.Calculus.Deriv.Quadratic
import TauCeti.Basic.Complex.OfRealSub
import TauCeti.Analysis.SpecificLimits.Catalan
import TauCeti.MeasureTheory.Measure.ResolventTransform.Real

/-!
# The resolvent transform of the semicircle law

For the semicircle law `semicircleReal a v` with centre `a` and variance `v`, the resolvent
transform `m(z) = ∫ (x - z)⁻¹ d(semicircleReal a v)(x)` (Mathlib's
`MeasureTheory.resolventTransform` with base field `ℝ`, values in `ℂ`) satisfies the quadratic
equation

`v * (m(z) * m(z)) + (z - a) * m(z) + 1 = 0`

at every `z` off the support `[a - 2√v, a + 2√v]`. For the standard law `semicircleReal 0 1` this
is `m² + z m + 1 = 0`. In the upper half-plane `m(z)` is the unique root with positive imaginary
part: for `v > 0` the other root `1 / (v m(z))` has negative imaginary part, and for zero variance
the equation is linear, with `m(z) = 1 / (a - z)` its only root. This is the self-consistent
equation that the resolvent method for Wigner matrices identifies in the limit; the sign of the
imaginary part selects the root without a pointwise choice of complex square root. The quadratic
is written as `v * (m * m) + (z - a) * m + 1`, the shape used by Mathlib's `discrim` API.

At a real point `x` off the support, the real transform
`m(x) = ∫ (t - x)⁻¹ d(semicircleReal a v)(t)` satisfies the same quadratic. Above the upper edge
it is the root that vanishes at infinity, `2 v m(x) + (x - a) = √((x - a)² - 4 v)`; there it is
negative, strictly increasing and satisfies `-1 < √v m(x)` (for `v > 0`, `m(x) > -1 / √v`).
Reflecting the law through the origin, which sends centre `a` to `-a`
(`m_{-a,v}(-x) = -m_{a,v}(x)`), gives the other root below the lower edge, where `m` is positive
and strictly increasing. These are the facts behind the outliers of spiked Wigner matrices.

## Main results

* `TauCeti.Probability.hasSum_resolventTransform_semicircleReal`: the expansion of `m` at infinity,
  `m(z) = -∑ₙ vⁿ Cₙ (z - a)^(-(2n+1))` for `|z - a| > 2√v`, whose coefficients are the
  Catalan moments.
* `TauCeti.Probability.resolventTransform_semicircleReal_quadratic_eq_zero`: the quadratic
  equation off the support.
* `TauCeti.Probability.eq_resolventTransform_semicircleReal_iff`: in the upper half-plane, `m(z)`
  is the only root of the quadratic with positive imaginary part.
* `TauCeti.Probability.resolventTransform_semicircleReal_mul_normSq_add_conj_eq_zero`: the quadratic
  equation multiplied by the conjugate of `m(z)`.
* `TauCeti.Probability.mul_normSq_resolventTransform_semicircleReal_lt_one`: the bound
  `v |m(z)|² < 1` off the real axis.
* `TauCeti.Probability.deriv_resolventTransform_semicircleReal`: the derivative
  `m'(z) = -m(z) / (2 v m(z) + (z - a))` off the support, whose denominator does not vanish
  (`TauCeti.Probability.two_mul_mul_resolventTransform_semicircleReal_add_ne_zero`).
* `TauCeti.Probability.hasDerivWithinAt_resolventTransform_semicircleReal_variance`: Burgers'
  equation, the variance derivative of `m(z)` is `m(z) m'(z)`.
* `TauCeti.Probability.resolventTransform_semicircleReal_zero_one_I`: for the standard law,
  `m(i) = i (√5 - 1) / 2`.
* `TauCeti.Probability.resolventTransform_semicircleReal_quadratic_eq_zero_of_notMem_support`:
  the quadratic equation of the real transform off the support.
* `TauCeti.Probability.two_mul_mul_resolventTransform_semicircleReal_add_eq_sqrt`,
  `TauCeti.Probability.two_mul_mul_resolventTransform_semicircleReal_add_eq_neg_sqrt`: the choice
  of root above and below the support.
* `TauCeti.Probability.hasDerivAt_resolventTransform_semicircleReal_of_notMem_support`: the
  derivative `m'(x) = -m(x) / (2 v m(x) + (x - a))` of the real transform off the support.
* `TauCeti.Probability.hasDerivAt_resolventTransform_semicircleReal_of_lt`,
  `TauCeti.Probability.strictMonoOn_resolventTransform_semicircleReal_Ioi`: the derivative
  `m'(x) = -m(x) / √((x - a)² - 4 v)` and the monotonicity of `m` above the edge.
* `TauCeti.Probability.continuousOn_deriv_resolventTransform_semicircleReal`,
  `TauCeti.Probability.tendsto_deriv_resolventTransform_semicircleReal_nhdsGT`: the derivative is
  continuous above the edge and tends to `+∞` as `x` decreases to the edge.
* `TauCeti.Probability.hasDerivAt_resolventTransform_semicircleReal_of_lt_sub`,
  `TauCeti.Probability.strictMonoOn_resolventTransform_semicircleReal_Iio`: the derivative
  `m'(x) = m(x) / √((x - a)² - 4 v)` and the monotonicity of `m` below the edge.
* `TauCeti.Probability.resolventTransform_semicircleReal_neg`,
  `TauCeti.Probability.neg_one_lt_sqrt_mul_resolventTransform_semicircleReal`,
  `TauCeti.Probability.resolventTransform_semicircleReal_pos`: the bounds `m(x) < 0` and
  `-1 < √v m(x)` above the edge, and `0 < m(x)` below it.
* `TauCeti.Probability.resolventTransform_semicircleReal_neg_neg`: reflection through the origin
  (`semicircleReal a v` to `semicircleReal (-a) v`).

## Implementation notes

Outside the disc `|z - a| ≤ 2√v` the transform is the integral of a geometric series, and the
quadratic equation is the quadratic equation of the Catalan generating function. The transform is
analytic off the support, so the identity theorem on each half-plane, which meets the exterior of
the disc, extends the equation to every non-real `z`.

On the real half-line above the upper edge, `2 v m(x) + (x - a)` is continuous and its square is
`(x - a)² - 4 v > 0`, so it has constant sign there (`IsPreconnected.eq_or_eq_neg_of_sq_eq`); far
from the edge the bound `m(x) ≥ -1 / (x - a - 2√v)` makes it positive. Differentiating the
quadratic (`HasDerivAt.eq_neg_div_of_quadratic_eq_zero`) gives
`m'(z) (2 v m(z) + (z - a)) = -m(z)` off the support, both for the complex transform and for the
real transform on the real axis; the factor `2 v m(z) + (z - a)` cannot vanish, since `m(z) ≠ 0`
there. The strict monotonicity on either side of the support is the case of
`MeasureTheory.strictMonoOn_resolventTransform`, which holds for every nonzero finite measure.
In the lower half-plane the variance statements follow from the upper half-plane ones by
conjugation (`MeasureTheory.Measure.resolventTransform_conj`).

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press, 2010, §2.4.1.
-/

public section

noncomputable section

open MeasureTheory Complex Set Filter
open scoped NNReal Topology ComplexConjugate

namespace Real

/-- If `q = a² + b²`, `a(q + 1) = -xq`, and `x² ≤ 4`, then
`q(1 - q)² ≤ b²(q + 1)²`. -/
theorem mul_one_sub_sq_le_sq_mul_add_one_sq_of_sq_le_four {a b q x : ℝ}
    (hqdef : q = a ^ 2 + b ^ 2) (hreal : a * (q + 1) = -x * q) (hx2 : x ^ 2 ≤ 4) :
    q * (1 - q) ^ 2 ≤ b ^ 2 * (q + 1) ^ 2 := by
  have hq : 0 ≤ q := by rw [hqdef]; exact add_nonneg (sq_nonneg a) (sq_nonneg b)
  have hreal_sq : a ^ 2 * (q + 1) ^ 2 = x ^ 2 * q ^ 2 := by
    have h := congrArg (fun t : ℝ ↦ t ^ 2) hreal
    nlinarith [h]
  have hfactor :
      b ^ 2 * (q + 1) ^ 2 = q * ((q + 1) ^ 2 - x ^ 2 * q) := by
    nlinarith [hreal_sq, hqdef]
  have hfactor_le : (1 - q) ^ 2 ≤ (q + 1) ^ 2 - x ^ 2 * q := by
    have h4x : 0 ≤ 4 - x ^ 2 := by linarith
    nlinarith [mul_nonneg hq h4x]
  rw [hfactor]
  exact mul_le_mul_of_nonneg_left hfactor_le hq

end Real

namespace TauCeti.Probability

variable {a : ℝ} {v : ℝ≥0} {z : ℂ}

/-- Outside the disc `|z - a| ≤ 2√v`, the resolvent transform of `semicircleReal a v` is the
Laurent series `-∑ₙ vⁿ Cₙ (z - a)^(-(2n+1))` whose coefficients are the even central moments. -/
theorem hasSum_resolventTransform_semicircleReal (hz : 2 * √(v : ℝ) < ‖z - a‖) :
    HasSum (fun n ↦ -((v : ℂ) ^ n * catalan n) * (z - a)⁻¹ ^ (2 * n + 1))
      (resolventTransform (semicircleReal a v) z) := by
  have hnorm : ∀ᵐ x : ℝ ∂semicircleReal a v, ‖(x : ℂ) - a‖ ≤ 2 * √(v : ℝ) := by
    filter_upwards [ae_mem_Icc_semicircleReal a v] with x hx
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_sub_le_iff]
    constructor <;> linarith [hx.1, hx.2]
  have hint := hasSum_resolventTransform_of_ae_norm_le hnorm hz
  -- Compute each term from the central moments; the odd ones vanish.
  have hterm (n : ℕ) : -(∫ x, ((x : ℂ) - a) ^ n ∂semicircleReal a v) * (z - a)⁻¹ ^ (n + 1) =
      -((∫ x, (x - a) ^ n ∂semicircleReal a v : ℝ) : ℂ) * (z - a)⁻¹ ^ (n + 1) := by
    simp only [← integral_complex_ofReal, ofReal_pow, ofReal_sub]
  simp only [hterm] at hint
  refine ((Function.Injective.hasSum_iff (g := fun n ↦ 2 * n)
    (fun _ _ h ↦ by simpa using h) fun n hn ↦ ?_).2 hint).congr_fun fun n ↦ ?_
  · obtain ⟨k, rfl⟩ := (Nat.even_or_odd n).resolve_left fun ⟨k, hk⟩ ↦ hn ⟨k, by dsimp only; omega⟩
    simp
  · simp

/-- The quadratic equation outside the disc `|z - a| ≤ 2√v`, from the Catalan generating
function. -/
private lemma quadratic_eq_zero_of_lt_norm (hz : 2 * √(v : ℝ) < ‖z - a‖) :
    (v : ℂ) * (resolventTransform (semicircleReal a v) z *
      resolventTransform (semicircleReal a v) z) +
      (z - a) * resolventTransform (semicircleReal a v) z + 1 = 0 := by
  set w := z - a
  set q := (v : ℂ) * w⁻¹ ^ 2 with hqdef
  have hw : w ≠ 0 := norm_pos_iff.1 ((by positivity : 0 ≤ 2 * √(v : ℝ)).trans_lt hz)
  have hq : ‖q‖ < 4⁻¹ := by
    have h4 : 4 * (v : ℝ) < ‖w‖ ^ 2 := by
      have := pow_lt_pow_left₀ hz (by positivity) two_ne_zero
      rw [mul_pow, Real.sq_sqrt v.coe_nonneg] at this
      linarith
    have hqn : ‖q‖ = v / ‖w‖ ^ 2 := by simp [q, div_eq_mul_inv]
    rw [hqn, div_lt_iff₀ (by positivity)]
    linarith
  set c := ∑' n, (catalan n : ℂ) * q ^ n
  have hm : resolventTransform (semicircleReal a v) z = -w⁻¹ * c := by
    refine (hasSum_resolventTransform_semicircleReal hz).unique ?_
    convert ((Summable.of_norm (summable_norm_catalan_mul_pow hq)).hasSum.mul_left (-w⁻¹))
      using 2 with n
    simp only [q]
    ring
  have hc : c ^ 2 * q + 1 = c := tsum_catalan_mul_pow_sq_mul_add_one hq
  rw [hqdef] at hc
  have hww : w * w⁻¹ = 1 := mul_inv_cancel₀ hw
  rw [hm]
  linear_combination hc - c * hww

/-- The quadratic equation propagates by analytic continuation through an open convex set of
non-real points which meets the exterior of the disc `|z - a| ≤ 2√v`. -/
private lemma quadratic_eq_zero_of_convex {H : Set ℂ} (hHo : IsOpen H) (hHc : Convex ℝ H)
    (hHim : ∀ z ∈ H, z.im ≠ 0) {z₀ : ℂ} (hz₀ : z₀ ∈ H) (hR₀ : 2 * √(v : ℝ) < ‖z₀ - a‖)
    (hz : z ∈ H) :
    (v : ℂ) * (resolventTransform (semicircleReal a v) z *
      resolventTransform (semicircleReal a v) z) +
      (z - a) * resolventTransform (semicircleReal a v) z + 1 = 0 := by
  have hHU : H ⊆ (algebraMap ℝ ℂ '' (semicircleReal a v).support)ᶜ := by
    rintro z hz ⟨x, -, rfl⟩
    exact hHim _ hz (by simp)
  have hm : AnalyticOnNhd ℂ (resolventTransform (semicircleReal a v) : ℂ → ℂ) H :=
    hHo.analyticOn_iff_analyticOnNhd.1 (analyticOn_resolventTransform.mono hHU)
  have hext : {z : ℂ | 2 * √(v : ℝ) < ‖z - a‖} ∈ 𝓝 z₀ :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds hR₀
  simpa using ((analyticOnNhd_const.mul (hm.mul hm)).add
    ((analyticOnNhd_id.sub analyticOnNhd_const).mul hm) |>.add analyticOnNhd_const)
    |>.eqOn_zero_of_preconnected_of_eventuallyEq_zero hHc.isPreconnected hz₀
      (Filter.eventually_of_mem hext fun _ ↦ quadratic_eq_zero_of_lt_norm) hz

/-- The point `a + t i` lies outside the disc `|z - a| ≤ 2√v` when `2√v < |t|`. -/
private lemma lt_norm_mk_sub {t : ℝ} (ht : 2 * √(v : ℝ) < |t|) :
    2 * √(v : ℝ) < ‖(⟨a, t⟩ : ℂ) - a‖ := by
  simpa [mk_eq_add_mul_I] using ht

/-- The resolvent transform `m` of `semicircleReal a v` satisfies
`v * (m * m) + (z - a) * m + 1 = 0` off the support `[a - 2√v, a + 2√v]`; for the standard law
this is `m² + z m + 1 = 0`. -/
theorem resolventTransform_semicircleReal_quadratic_eq_zero
    (hz : z ∉ ((↑) : ℝ → ℂ) '' Icc (a - 2 * √(v : ℝ)) (a + 2 * √(v : ℝ))) :
    (v : ℂ) * (resolventTransform (semicircleReal a v) z *
      resolventTransform (semicircleReal a v) z) +
      (z - a) * resolventTransform (semicircleReal a v) z + 1 = 0 := by
  set R := 2 * √(v : ℝ)
  by_cases hzR : R < ‖z - a‖
  · exact quadratic_eq_zero_of_lt_norm hzR
  -- A point inside the disc is not real, so it lies in a half-plane meeting the exterior.
  have hR0 : 0 ≤ R := by positivity
  rcases lt_trichotomy z.im 0 with him | him | him
  · refine quadratic_eq_zero_of_convex (isOpen_lt continuous_im continuous_const)
      (convex_halfSpace_im_lt 0) (fun _ h ↦ h.ne) (z₀ := ⟨a, -(R + 1)⟩)
      (show -(R + 1) < (0 : ℝ) by linarith) (lt_norm_mk_sub (lt_abs.2 (.inr (by linarith)))) him
  · refine absurd ⟨z.re, ?_, Complex.ext rfl (by simp [him])⟩ hz
    have h := abs_le.1 ((abs_re_le_norm (z - a)).trans (not_lt.1 hzR))
    simp only [sub_re, ofReal_re] at h
    constructor <;> linarith [h.1, h.2]
  · refine quadratic_eq_zero_of_convex (isOpen_lt continuous_const continuous_im)
      (convex_halfSpace_im_gt 0) (fun _ h ↦ h.ne') (z₀ := ⟨a, R + 1⟩)
      (show (0 : ℝ) < R + 1 by linarith) (lt_norm_mk_sub (lt_abs.2 (.inl (by linarith)))) him

/-- In the upper half-plane, the resolvent transform of `semicircleReal a v` is the unique root of
`v * (w * w) + (z - a) * w + 1 = 0` with positive imaginary part. -/
theorem eq_resolventTransform_semicircleReal_iff (hz : 0 < z.im) {w : ℂ} :
    w = resolventTransform (semicircleReal a v) z ↔
      0 < w.im ∧ (v : ℂ) * (w * w) + (z - a) * w + 1 = 0 := by
  set m := resolventTransform (semicircleReal a v) z
  have hzU : z ∉ ((↑) : ℝ → ℂ) '' Icc (a - 2 * √(v : ℝ)) (a + 2 * √(v : ℝ)) := by
    rintro ⟨x, -, rfl⟩
    simp at hz
  have hm : (v : ℂ) * (m * m) + (z - a) * m + 1 = 0 :=
    resolventTransform_semicircleReal_quadratic_eq_zero hzU
  have hmim : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  refine ⟨fun h ↦ h ▸ ⟨hmim, hm⟩, fun ⟨_, hw⟩ ↦ ?_⟩
  by_contra hne
  -- The other root `w` satisfies `w * (v * m) = 1`, so its imaginary part is not positive.
  have hprod : w * ((v : ℂ) * m) = 1 := by
    have h : (w - m) * ((v : ℂ) * (w + m) + (z - a)) = 0 := by linear_combination hw - hm
    have h' := (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hne)
    linear_combination m * h' - hm
  have hinv : w = ((v : ℂ) * m)⁻¹ := eq_inv_of_mul_eq_one_left hprod
  have : w.im ≤ 0 := by
    rw [hinv, inv_im, im_ofReal_mul]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (mul_nonneg v.coe_nonneg hmim.le))
      (normSq_nonneg _)
  linarith

/-- The resolvent transform `m` of `semicircleReal a v` satisfies
`v |m|² m + (z - a) |m|² + conj m = 0` off the support. This is its quadratic equation multiplied by
`conj m`. -/
theorem resolventTransform_semicircleReal_mul_normSq_add_conj_eq_zero
    (hz : z ∉ ((↑) : ℝ → ℂ) '' Icc (a - 2 * √(v : ℝ)) (a + 2 * √(v : ℝ))) :
    (v : ℂ) * normSq (resolventTransform (semicircleReal a v) z) *
        resolventTransform (semicircleReal a v) z +
      (z - a) * normSq (resolventTransform (semicircleReal a v) z) +
      starRingEnd ℂ (resolventTransform (semicircleReal a v) z) = 0 := by
  have h := resolventTransform_semicircleReal_quadratic_eq_zero hz
  rw [normSq_eq_conj_mul_self]
  linear_combination starRingEnd ℂ (resolventTransform (semicircleReal a v) z) * h

/-- Off the real axis, the resolvent transform `m` of `semicircleReal a v` satisfies
`v * |m| ^ 2 < 1`. -/
theorem mul_normSq_resolventTransform_semicircleReal_lt_one (hz : z.im ≠ 0) :
    v * normSq (resolventTransform (semicircleReal a v) z) < 1 := by
  wlog hz' : 0 < z.im generalizing z
  · simpa [normSq_conj] using this (z := starRingEnd ℂ z) (by simpa using hz)
      (by simpa using lt_of_le_of_ne (not_lt.1 hz') hz)
  have hmim := im_resolventTransform_pos (μ := semicircleReal a v)
    (IsProbabilityMeasure.ne_zero _) hz'
  have hm := congrArg Complex.im (resolventTransform_semicircleReal_mul_normSq_add_conj_eq_zero
    (a := a) (v := v) (z := z) (by rintro ⟨x, -, rfl⟩; simp at hz))
  set m := resolventTransform (semicircleReal a v) z
  have h : m.im * (1 - v * normSq m) = z.im * normSq m := by
    simp at hm
    linear_combination -hm
  have hpos : 0 < z.im * normSq m := mul_pos hz' (normSq_pos.2 fun h ↦ by simp [h] at hmim)
  linarith [pos_of_mul_pos_right (h ▸ hpos) hmim.le]

/-- On the closed upper half-plane of candidate values, the error from the semicircle
transform is controlled by the quadratic residual at a nonreal upper-half-plane parameter. -/
theorem norm_sub_resolventTransform_semicircleReal_le
    (hz : 0 < z.im) {w : ℂ} (hw : 0 ≤ w.im) :
    ‖w - resolventTransform (semicircleReal a v) z‖ ≤
      ‖(v : ℂ) * (w * w) + (z - a) * w + 1‖ / z.im := by
  let s := resolventTransform (semicircleReal a v) z
  obtain ⟨hs, hquad⟩ := (eq_resolventTransform_semicircleReal_iff hz).mp (rfl : s = s)
  have hfactor : (v : ℂ) * (w * w) + (z - a) * w + 1 =
      (w - s) * ((v : ℂ) * (w + s) + (z - a)) := by
    linear_combination hquad
  have him : z.im ≤ ((v : ℂ) * (w + s) + (z - a)).im := by
    simp only [add_im, sub_im, ofReal_im, sub_zero, im_ofReal_mul]
    exact le_add_of_nonneg_left (mul_nonneg v.coe_nonneg (add_nonneg hw hs.le))
  rw [hfactor, norm_mul, le_div_iff₀ hz]
  exact mul_le_mul_of_nonneg_left (him.trans (im_le_norm _)) (norm_nonneg _)

/-- Changing the semicircle variance at fixed centre changes the upper-half-plane
transform by at most the variance difference divided by `(Im z)^3`. -/
theorem norm_resolventTransform_semicircleReal_sub_le
    (hz : 0 < z.im) (v' : ℝ≥0) :
    ‖resolventTransform (semicircleReal a v') z -
      resolventTransform (semicircleReal a v) z‖ ≤ |(v' : ℝ) - v| / z.im ^ 3 := by
  let w := resolventTransform (semicircleReal a v') z
  obtain ⟨hw, hquad⟩ := (eq_resolventTransform_semicircleReal_iff hz).mp (rfl : w = w)
  have h := norm_sub_resolventTransform_semicircleReal_le (a := a) (v := v) hz hw.le
  have hres : (v : ℂ) * (w * w) + (z - a) * w + 1 = ((v : ℂ) - v') * (w * w) := by
    linear_combination hquad
  rw [hres, norm_mul, norm_mul, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_sub_comm] at h
  have hb : ‖w‖ ≤ z.im⁻¹ := by
    simpa only [abs_of_pos hz, probReal_univ, mul_one] using
      norm_resolventTransform_le (μ := semicircleReal a v') hz.ne'
  calc
    _ ≤ |(v' : ℝ) - v| * (‖w‖ * ‖w‖) / z.im := h
    _ ≤ |(v' : ℝ) - v| * (z.im⁻¹ * z.im⁻¹) / z.im := by gcongr
    _ = _ := by simp only [div_eq_mul_inv, ← inv_pow]; ring

/-- Off the support the transform of `semicircleReal a v` satisfies its quadratic near `z`. -/
private lemma eventually_resolventTransform_semicircleReal_quadratic_eq_zero
    (hz : z ∉ ((↑) : ℝ → ℂ) '' (semicircleReal a v).support) :
    ∀ᶠ w in 𝓝 z, (v : ℂ) * (resolventTransform (semicircleReal a v) w *
      resolventTransform (semicircleReal a v) w) +
      (w - a) * resolventTransform (semicircleReal a v) w + 1 = 0 := by
  rw [support_semicircleReal] at hz
  filter_upwards [(isCompact_Icc.image continuous_ofReal).isClosed.isOpen_compl.mem_nhds hz]
    with w hw
  exact resolventTransform_semicircleReal_quadratic_eq_zero hw

/-- Off the support the factor `2 v m(z) + (z - a)` of the transform `m` of `semicircleReal a v`
does not vanish. -/
theorem two_mul_mul_resolventTransform_semicircleReal_add_ne_zero
    (hz : z ∉ ((↑) : ℝ → ℂ) '' (semicircleReal a v).support) :
    2 * (v : ℂ) * resolventTransform (semicircleReal a v) z + (z - a) ≠ 0 :=
  (hasDerivAt_resolventTransform z hz).differentiableAt.hasDerivAt
    |>.two_mul_mul_add_sub_ne_zero_of_quadratic_eq_zero
      (eventually_resolventTransform_semicircleReal_quadratic_eq_zero hz)

/-- Off the support the derivative of the transform `m` of `semicircleReal a v` is
`m'(z) = -m(z) / (2 v m(z) + (z - a))`. -/
theorem deriv_resolventTransform_semicircleReal
    (hz : z ∉ ((↑) : ℝ → ℂ) '' (semicircleReal a v).support) :
    deriv (resolventTransform (semicircleReal a v)) z =
      -resolventTransform (semicircleReal a v) z /
        (2 * (v : ℂ) * resolventTransform (semicircleReal a v) z + (z - a)) :=
  (hasDerivAt_resolventTransform z hz).differentiableAt.hasDerivAt
    |>.eq_neg_div_of_quadratic_eq_zero
      (eventually_resolventTransform_semicircleReal_quadratic_eq_zero hz)

/-- At a nonreal point the transform of `semicircleReal a v` is continuous in the variance `v`. -/
theorem continuous_resolventTransform_semicircleReal_variance (hz : z.im ≠ 0) :
    Continuous fun v : ℝ≥0 ↦ resolventTransform (semicircleReal a v) z := by
  -- In the lower half-plane, conjugate the statement at `conj z`.
  wlog hz' : 0 < z.im generalizing z
  · refine (continuous_conj.comp (this (z := conj z) (by simpa using hz)
      (by simpa using hz.lt_of_le (not_lt.1 hz')))).congr fun v ↦ ?_
    simp
  refine (LipschitzWith.of_dist_le_mul fun v' v ↦ ?_).continuous (K := Real.toNNReal (z.im ^ 3)⁻¹)
  rw [dist_eq_norm, NNReal.dist_eq, Real.coe_toNNReal _ (by positivity), ← div_eq_inv_mul]
  exact norm_resolventTransform_semicircleReal_sub_le hz' v'

/-- At a nonreal point the derivative of the transform of `semicircleReal a v` is continuous in
the variance `v`. -/
theorem continuous_deriv_resolventTransform_semicircleReal_variance (hz : z.im ≠ 0) :
    Continuous fun v : ℝ≥0 ↦ deriv (resolventTransform (semicircleReal a v)) z := by
  have hz' (s : Set ℝ) : z ∉ ((↑) : ℝ → ℂ) '' s := notMem_image_ofReal_of_im_ne_zero hz
  simp_rw [deriv_resolventTransform_semicircleReal (hz' _)]
  have hm := continuous_resolventTransform_semicircleReal_variance (a := a) hz
  exact hm.neg.div ((continuous_const.mul (continuous_ofReal.comp NNReal.continuous_coe)).mul hm
    |>.add continuous_const) fun _ ↦
      two_mul_mul_resolventTransform_semicircleReal_add_ne_zero (hz' _)

/-- **Burgers' equation for the semicircle laws.** At a nonreal point `z` the transform `m_v(z)`
of `semicircleReal a v` has right derivative `m_v(z) m_v'(z)` in the variance `v ≥ 0`. -/
theorem hasDerivWithinAt_resolventTransform_semicircleReal_variance (hz : z.im ≠ 0) {u : ℝ}
    (hu : 0 ≤ u) :
    HasDerivWithinAt (fun s : ℝ ↦ resolventTransform (semicircleReal a s.toNNReal) z)
      (resolventTransform (semicircleReal a u.toNNReal) z *
        deriv (resolventTransform (semicircleReal a u.toNNReal)) z) (Ici u) u := by
  -- In the lower half-plane, conjugate the statement at `conj z`.
  wlog hz' : 0 < z.im generalizing z
  · convert (this (z := conj z) (by simpa using hz)
      (by simpa using hz.lt_of_le (not_lt.1 hz'))).star using 1
    · ext s
      simp [Measure.resolventTransform_conj]
    · simp [Measure.resolventTransform_conj, Measure.deriv_resolventTransform_conj]
  replace hz := hz'
  set m : ℝ → ℂ := fun s ↦ resolventTransform (semicircleReal a s.toNNReal) z with hm_def
  have hmc : Continuous m :=
    (continuous_resolventTransform_semicircleReal_variance hz.ne').comp continuous_real_toNNReal
  have hquad {s : ℝ} (hs : 0 ≤ s) : (s : ℂ) * (m s * m s) + (z - a) * m s + 1 = 0 := by
    simpa [hm_def, Real.coe_toNNReal s hs] using
      ((eq_resolventTransform_semicircleReal_iff (v := s.toNNReal) hz).1 rfl).2
  have hE (s : ℝ) : (u : ℂ) * (m s + m u) + (z - a) ≠ 0 := by
    have h₁ := im_resolventTransform_pos
      (IsProbabilityMeasure.ne_zero (semicircleReal a s.toNNReal)) hz
    have h₂ := im_resolventTransform_pos
      (IsProbabilityMeasure.ne_zero (semicircleReal a u.toNNReal)) hz
    have : 0 ≤ u * ((m s).im + (m u).im) := mul_nonneg hu (add_nonneg h₁.le h₂.le)
    refine fun h ↦ (lt_irrefl (0 : ℝ)) ?_
    have him := congrArg im h
    simp only [add_im, sub_im, ofReal_im, sub_zero, im_ofReal_mul, zero_im] at him
    linarith
  have hval : resolventTransform (semicircleReal a u.toNNReal) z *
      deriv (resolventTransform (semicircleReal a u.toNNReal)) z =
        -m u ^ 2 / ((u : ℂ) * (m u + m u) + (z - a)) := by
    rw [deriv_resolventTransform_semicircleReal (notMem_image_ofReal_of_im_ne_zero hz.ne'),
      Real.coe_toNNReal u hu]
    ring
  rw [hval]
  refine HasDerivWithinAt.Ici_of_Ioi ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl u)).2 ?_)
  -- For `s > u` the two quadratics give the slope `-m(s)² / (u (m s + m u) + (z - a))`.
  have hlim : Tendsto (fun s ↦ -m s ^ 2 / ((u : ℂ) * (m s + m u) + (z - a))) (𝓝[>] u)
      (𝓝 (-m u ^ 2 / ((u : ℂ) * (m u + m u) + (z - a)))) :=
    (((hmc.continuousAt.pow 2).neg).div (continuousAt_const.mul
      (hmc.continuousAt.add continuousAt_const) |>.add continuousAt_const)
        (hE u)).tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hsu : (s : ℂ) - u ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (ne_of_gt hs))
  have key : (m s - m u) * ((u : ℂ) * (m s + m u) + (z - a)) = -((s : ℂ) - u) * m s ^ 2 := by
    linear_combination hquad (hu.trans (le_of_lt hs)) - hquad hu
  have hE' := hE s
  simp only [slope_def_module, Complex.real_smul, ofReal_inv, ofReal_sub]
  field_simp
  linear_combination -key

/-- The transform of the standard semicircle law at `i` is `i (√5 - 1) / 2`, the root of
`m² + i m + 1 = 0` with positive imaginary part; the other root is `-i (√5 + 1) / 2`. -/
theorem resolventTransform_semicircleReal_zero_one_I :
    resolventTransform (semicircleReal 0 1) I = ((√5 - 1) / 2 : ℝ) * I := by
  have h5 : (1 : ℝ) < √5 := (Real.lt_sqrt zero_le_one).2 (by norm_num)
  have h5c : ((√5 : ℝ) : ℂ) ^ 2 = 5 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  refine ((eq_resolventTransform_semicircleReal_iff (by simp)).2
    ⟨by rw [mul_I_im, ofReal_re]; linarith, ?_⟩).symm
  push_cast
  linear_combination (-1 / 4 : ℂ) * h5c + (((√5 : ℂ) - 1) / 2 * (((√5 : ℂ) - 1) / 2) +
    ((√5 : ℂ) - 1) / 2) * I_sq

private def standardSemicircleResolventAt (x ε : ℝ) : ℂ :=
  resolventTransform (semicircleReal 0 1) ((x : ℂ) + (ε : ℂ) * Complex.I)

private def standardSemicircleResolventNormSq (x ε : ℝ) : ℝ :=
  Complex.normSq (standardSemicircleResolventAt x ε)

private theorem standard_boundary_identities (x ε : ℝ) (hε : 0 < ε) :
    (standardSemicircleResolventAt x ε).re * (standardSemicircleResolventNormSq x ε + 1) =
        -x * standardSemicircleResolventNormSq x ε ∧
      (standardSemicircleResolventAt x ε).im * (1 - standardSemicircleResolventNormSq x ε) =
        ε * standardSemicircleResolventNormSq x ε := by
  have h := resolventTransform_semicircleReal_mul_normSq_add_conj_eq_zero (a := 0) (v := 1)
    (z := x + ε * Complex.I) (by
      rintro ⟨y, -, hy⟩
      simpa [hε.ne] using congrArg Complex.im hy)
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp at hre him
  rw [standardSemicircleResolventNormSq, standardSemicircleResolventAt]
  constructor
  · linear_combination hre
  · linear_combination -him

private theorem standard_boundary_normSq_lt_one {x ε : ℝ} (hε : 0 < ε) :
    standardSemicircleResolventNormSq x ε < 1 := by
  simpa [standardSemicircleResolventNormSq, standardSemicircleResolventAt] using
    mul_normSq_resolventTransform_semicircleReal_lt_one (a := 0) (v := 1)
      (z := x + ε * Complex.I) (by simpa using hε.ne')

/-- If `0 < q < 1`, `q * (1 - q) ^ 2 ≤ b ^ 2 * (q + 1) ^ 2` and `b * (1 - q) = ε * q` with
`0 < ε`, then `(1 - q) ^ 2 ≤ 2 * ε`. -/
private theorem one_sub_sq_le_two_mul_of_mul_one_sub_sq_le {q b ε : ℝ} (hε : 0 < ε)
    (hq : 0 < q) (hq_lt : q < 1) (hbound : q * (1 - q) ^ 2 ≤ b ^ 2 * (q + 1) ^ 2)
    (himag : b * (1 - q) = ε * q) :
    (1 - q) ^ 2 ≤ 2 * ε := by
  have himag_sq : b ^ 2 * (1 - q) ^ 2 = ε ^ 2 * q ^ 2 := by
    have h := congrArg (fun t : ℝ ↦ t ^ 2) himag
    nlinarith [h]
  -- Multiplying the scalar bound by `(1 - q)^2` lets the imaginary identity
  -- replace `b^2 * (1 - q)^2` by `ε^2 * q^2`.
  have hfour : (1 - q) ^ 4 ≤ ε ^ 2 * q * (q + 1) ^ 2 := by
    apply le_of_mul_le_mul_left ?_ hq
    calc
      q * (1 - q) ^ 4 ≤ b ^ 2 * (q + 1) ^ 2 * (1 - q) ^ 2 := by
        calc
          q * (1 - q) ^ 4 = (q * (1 - q) ^ 2) * (1 - q) ^ 2 := by ring
          _ ≤ (b ^ 2 * (q + 1) ^ 2) * (1 - q) ^ 2 :=
            mul_le_mul_of_nonneg_right hbound (sq_nonneg _)
          _ = b ^ 2 * (q + 1) ^ 2 * (1 - q) ^ 2 := by ring
      _ = (b ^ 2 * (1 - q) ^ 2) * (q + 1) ^ 2 := by ring
      _ = (ε ^ 2 * q ^ 2) * (q + 1) ^ 2 := by rw [himag_sq]
      _ = q * (ε ^ 2 * q * (q + 1) ^ 2) := by ring
  have hprod : q * (q + 1) ^ 2 ≤ 4 := by nlinarith [hq.le, hq_lt.le]
  have hfour' : (1 - q) ^ 4 ≤ (2 * ε) ^ 2 := by
    calc
      (1 - q) ^ 4 ≤ ε ^ 2 * (q * (q + 1) ^ 2) := by nlinarith [hfour]
      _ ≤ ε ^ 2 * 4 := mul_le_mul_of_nonneg_left hprod (sq_nonneg ε)
      _ = (2 * ε) ^ 2 := by ring
  have hfour'' : ((1 - q) ^ 2) ^ 2 ≤ (2 * ε) ^ 2 := by
    convert hfour' using 1
    ring
  exact (sq_le_sq₀ (sq_nonneg (1 - q)) (by positivity)).1 hfour''

private theorem standard_boundary_normSq_bound_of_mem_Icc {x ε : ℝ}
    (hx : x ∈ Icc (-2) 2) (hε : 0 < ε) :
    (1 - standardSemicircleResolventNormSq x ε) ^ 2 ≤ 2 * ε := by
  let a : ℝ := (standardSemicircleResolventAt x ε).re
  let b : ℝ := (standardSemicircleResolventAt x ε).im
  let q : ℝ := standardSemicircleResolventNormSq x ε
  have hids := standard_boundary_identities x ε hε
  have hreal : a * (q + 1) = -x * q := by simpa [a, q] using hids.1
  have himag : b * (1 - q) = ε * q := by simpa [b, q] using hids.2
  have hb : 0 < b := im_resolventTransform_pos (μ := semicircleReal 0 1)
    (IsProbabilityMeasure.ne_zero _) (by simpa using hε)
  have hqdef : q = a ^ 2 + b ^ 2 := by
    dsimp only [q, standardSemicircleResolventNormSq]
    rw [Complex.normSq_apply]
    simp [a, b, pow_two]
  have hq : 0 < q := by
    dsimp only [q, standardSemicircleResolventNormSq]
    apply Complex.normSq_pos.mpr
    intro hm
    have hm_im := congrArg Complex.im hm
    exact hb.ne' (by simpa [b] using hm_im)
  have hq_lt : q < 1 := by
    have := standard_boundary_normSq_lt_one (x := x) hε
    simpa [q] using this
  have hx2 : x ^ 2 ≤ 4 := by
    have h := sq_le_sq' hx.1 hx.2
    norm_num at h
    exact h
  have hbound_b : q * (1 - q) ^ 2 ≤ b ^ 2 * (q + 1) ^ 2 := by
    exact Real.mul_one_sub_sq_le_sq_mul_add_one_sq_of_sq_le_four hqdef hreal hx2
  exact one_sub_sq_le_two_mul_of_mul_one_sub_sq_le hε hq hq_lt hbound_b himag

private theorem tendsto_standard_resolvent_normSq_of_mem_Icc {x : ℝ}
    (hx : x ∈ Icc (-2) 2) :
    Tendsto (fun ε : ℝ ↦ standardSemicircleResolventNormSq x ε) (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · have hδ : 0 < 1 - c := sub_pos.mpr hc
    have hδsq : (0 : ℝ) < (1 - c) ^ 2 / 2 :=
      div_pos (sq_pos_of_pos hδ) (by norm_num)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδsq)]
      with ε hε hεsmall
    let q : ℝ := standardSemicircleResolventNormSq x ε
    have hqpos : 0 < 1 - q := by
      have h := standard_boundary_normSq_lt_one (x := x) hε
      simpa [q] using sub_pos.mpr h
    have hqbound : (1 - q) ^ 2 ≤ 2 * ε := by
      simpa [q] using standard_boundary_normSq_bound_of_mem_Icc hx hε
    simp only [Set.mem_Iio] at hεsmall
    have hεsq : 2 * ε < (1 - c) ^ 2 := by linarith
    have hsq : (1 - q) ^ 2 < (1 - c) ^ 2 := lt_of_le_of_lt hqbound hεsq
    have hdelta : 1 - q < 1 - c := (sq_lt_sq₀ hqpos.le hδ.le).mp hsq
    have hqgt : c < q := by linarith
    simpa [q] using hqgt
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    let q : ℝ := standardSemicircleResolventNormSq x ε
    have hqbound : q < 1 := by
      simpa [q] using standard_boundary_normSq_lt_one (x := x) hε
    have hc1 : 1 < c := by linarith
    have : q < c := hqbound.trans hc1
    simpa [q] using this

/-- The real part of the standard semicircle resolvent tends to `-x / 2` on its support. -/
private theorem tendsto_standard_resolvent_re_of_mem_Icc {x : ℝ}
    (hx : x ∈ Icc (-2) 2) :
    Tendsto (fun ε : ℝ ↦ (standardSemicircleResolventAt x ε).re)
      (𝓝[>] 0) (𝓝 (-x / 2)) := by
  let Q : ℝ → ℝ := fun ε ↦ standardSemicircleResolventNormSq x ε
  let A : ℝ → ℝ := fun ε ↦ (standardSemicircleResolventAt x ε).re
  let F : ℝ → ℝ := fun t ↦ -x * t / (t + 1)
  have hQ : Tendsto Q (𝓝[>] 0) (𝓝 1) := tendsto_standard_resolvent_normSq_of_mem_Icc hx
  have hcont : ContinuousAt F 1 := by
    fun_prop (disch := norm_num)
  have hF := hcont.tendsto.comp hQ
  have hEq : ∀ᶠ ε : ℝ in 𝓝[>] 0, A ε = F (Q ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    let a : ℝ := (standardSemicircleResolventAt x ε).re
    let q : ℝ := standardSemicircleResolventNormSq x ε
    have hids := standard_boundary_identities x ε hε
    have hreal : a * (q + 1) = -x * q := by simpa [a, q] using hids.1
    have hqnonneg : 0 ≤ q := by
      dsimp [q, standardSemicircleResolventNormSq]
      exact Complex.normSq_nonneg _
    have hformula : a = -x * q / (q + 1) := by
      have hqp : q + 1 ≠ 0 := by linarith
      field_simp [hqp]
      nlinarith [hreal]
    simpa [A, F, Q, a, q, standardSemicircleResolventAt] using hformula
  have hA := Filter.Tendsto.congr' (EventuallyEq.symm hEq) hF
  have hF1 : F 1 = -x / 2 := by dsimp [F]; ring
  rw [← hF1]
  simpa [A] using hA

/-- The imaginary part of the standard semicircle resolvent tends to its boundary value on the
support. -/
private theorem tendsto_standard_resolvent_im_of_mem_Icc {x : ℝ}
    (hx : x ∈ Icc (-2) 2) :
    Tendsto (fun ε : ℝ ↦ (standardSemicircleResolventAt x ε).im)
      (𝓝[>] 0) (𝓝 (Real.sqrt (1 - x ^ 2 / 4))) := by
  let Q : ℝ → ℝ := fun ε ↦ standardSemicircleResolventNormSq x ε
  let A : ℝ → ℝ := fun ε ↦ (standardSemicircleResolventAt x ε).re
  have hQ : Tendsto Q (𝓝[>] 0) (𝓝 1) :=
    tendsto_standard_resolvent_normSq_of_mem_Icc hx
  have hA : Tendsto A (𝓝[>] 0) (𝓝 (-x / 2)) :=
    tendsto_standard_resolvent_re_of_mem_Icc hx
  have hsq : Tendsto (fun ε : ℝ ↦ Q ε - A ε ^ 2) (𝓝[>] 0)
      (𝓝 (1 - x ^ 2 / 4)) := by
    convert hQ.sub (hA.mul hA) using 1 <;> ring_nf
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  have hEq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (standardSemicircleResolventAt x ε).im = Real.sqrt (Q ε - A ε ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    let a : ℝ := (standardSemicircleResolventAt x ε).re
    let b : ℝ := (standardSemicircleResolventAt x ε).im
    let q : ℝ := standardSemicircleResolventNormSq x ε
    have hb : 0 < b := im_resolventTransform_pos (μ := semicircleReal 0 1)
      (IsProbabilityMeasure.ne_zero _) (by simpa using hε)
    have hq : q = a ^ 2 + b ^ 2 := by
      dsimp only [q, standardSemicircleResolventNormSq]
      rw [Complex.normSq_apply]
      simp [a, b, pow_two]
    have hsub : q - a ^ 2 = b ^ 2 := by nlinarith [hq]
    have hEq' : b = Real.sqrt (q - a ^ 2) := by
      rw [hsub, Real.sqrt_sq_eq_abs, abs_of_pos hb]
    simpa [A, Q, a, b, q] using hEq'
  exact Filter.Tendsto.congr' (EventuallyEq.symm hEq) hroot

/-- On `[-2, 2]`, the standard semicircle resolvent has boundary value
`-x / 2 + i √(1 - x² / 4)` when approached from the upper half-plane. -/
theorem tendsto_resolventTransform_semicircleReal_zero_one_of_mem_Icc {x : ℝ}
    (hx : x ∈ Icc (-2) 2) :
    Tendsto
      (fun ε : ℝ ↦ resolventTransform (semicircleReal 0 1)
        ((x : ℂ) + (ε : ℂ) * Complex.I))
      (𝓝[>] 0)
      (𝓝 (((-x / 2 : ℝ) : ℂ) + (Real.sqrt (1 - x ^ 2 / 4) : ℂ) * Complex.I)) := by
  have hRe := tendsto_standard_resolvent_re_of_mem_Icc hx
  have hIm := tendsto_standard_resolvent_im_of_mem_Icc hx
  simpa only [Complex.re_add_im, standardSemicircleResolventAt] using
    hRe.ofReal.add (hIm.ofReal.mul_const Complex.I)

/-! ### The real transform off the support -/

section RealAxis

variable {x : ℝ}

/-- The real resolvent transform of `semicircleReal a v` satisfies
`v * (m * m) + (x - a) * m + 1 = 0` at every real point off the support. -/
theorem resolventTransform_semicircleReal_quadratic_eq_zero_of_notMem_support
    (hx : x ∉ (semicircleReal a v).support) :
    (v : ℝ) * (resolventTransform (semicircleReal a v) x *
      resolventTransform (semicircleReal a v) x) +
      (x - a) * resolventTransform (semicircleReal a v) x + 1 = 0 := by
  rw [support_semicircleReal] at hx
  have hz : (x : ℂ) ∉ ((↑) : ℝ → ℂ) '' Icc (a - 2 * √(v : ℝ)) (a + 2 * √(v : ℝ)) := by
    rintro ⟨y, hy, hyx⟩
    exact hx (Complex.ofReal_injective hyx ▸ hy)
  have h := resolventTransform_semicircleReal_quadratic_eq_zero hz
  rw [Measure.resolventTransform_ofReal] at h
  exact_mod_cast h

/-- Off the support, the real transform of `semicircleReal a v` is differentiable. -/
private lemma hasDerivAt_deriv_resolventTransform_semicircleReal
    (hx : x ∉ (semicircleReal a v).support) :
    HasDerivAt (resolventTransform (semicircleReal a v))
      (deriv (resolventTransform (semicircleReal a v)) x) x :=
  (hasDerivAt_resolventTransform x (by simpa using hx)).differentiableAt.hasDerivAt

/-- Off the support the real transform `m` of `semicircleReal a v` has derivative
`m'(x) = -m(x) / (2 v m(x) + (x - a))`. -/
theorem hasDerivAt_resolventTransform_semicircleReal_of_notMem_support
    (hx : x ∉ (semicircleReal a v).support) :
    HasDerivAt (resolventTransform (semicircleReal a v))
      (-resolventTransform (semicircleReal a v) x /
        (2 * v * resolventTransform (semicircleReal a v) x + (x - a))) x := by
  have hd := hasDerivAt_deriv_resolventTransform_semicircleReal hx
  rwa [← hd.eq_neg_div_of_quadratic_eq_zero ?_]
  filter_upwards [Measure.isClosed_support.isOpen_compl.mem_nhds hx] with y hy
  exact resolventTransform_semicircleReal_quadratic_eq_zero_of_notMem_support hy

/-- Above the upper edge `a + 2√v`, the real transform `m` of `semicircleReal a v` is the root of
`v m² + (x - a) m + 1 = 0` that vanishes at infinity:
`2 v m(x) + (x - a) = √((x - a)² - 4 v)`. -/
theorem two_mul_mul_resolventTransform_semicircleReal_add_eq_sqrt
    (hx : a + 2 * √(v : ℝ) < x) :
    2 * v * resolventTransform (semicircleReal a v) x + (x - a) = √((x - a) ^ 2 - 4 * v) := by
  set m : ℝ → ℝ := resolventTransform (semicircleReal a v)
  set S := Ioi (a + 2 * √(v : ℝ))
  have hd {y} (hy : y ∈ S) : 0 < (y - a) ^ 2 - 4 * v :=
    sub_sq_sub_four_mul_pos_of_add_two_mul_sqrt_lt hy
  have hf : ContinuousOn (fun y ↦ 2 * v * m y + (y - a)) S := fun y hy ↦
    (((hasDerivAt_deriv_resolventTransform_semicircleReal
      (notMem_support_semicircleReal_of_lt hy)).continuousAt.const_mul _).add
      (continuousAt_id.sub continuousAt_const)).continuousWithinAt
  have hg : ContinuousOn (fun y ↦ √((y - a) ^ 2 - 4 * v)) S := by fun_prop
  have hsq : EqOn ((fun y ↦ 2 * v * m y + (y - a)) ^ 2) ((fun y ↦ √((y - a) ^ 2 - 4 * v)) ^ 2)
      S := fun y hy ↦ by
    have hq := discrim_eq_sq_of_quadratic_eq_zero
      (resolventTransform_semicircleReal_quadratic_eq_zero_of_notMem_support
        (notMem_support_semicircleReal_of_lt hy))
    rw [discrim, mul_one] at hq
    simp only [Pi.pow_apply]
    rw [Real.sq_sqrt (hd hy).le, hq]
  have hne : ∀ {y}, y ∈ S → √((y - a) ^ 2 - 4 * v) ≠ 0 := fun hy ↦ (Real.sqrt_pos.2 (hd hy)).ne'
  refine ((isPreconnected_Ioi.eq_or_eq_neg_of_sq_eq hf hg hsq hne).resolve_right fun hneg ↦ ?_) hx
  -- Far from the edge, the lower bound `m(y) ≥ -1 / (y - a - 2√v)` makes the left side positive.
  set y := a + 2 * √(v : ℝ) + (2 * v + 1)
  have hy : y ∈ S := lt_add_of_pos_right _ (by positivity)
  have hm := neg_div_sub_le_resolventTransform_of_ae_le
    (ae_le_add_two_mul_sqrt_semicircleReal a v) hy
  have hgap : y - (a + 2 * √(v : ℝ)) = 2 * v + 1 := by simp only [y]; ring
  rw [probReal_univ, hgap] at hm
  have hc : 2 * (v : ℝ) * (1 / (2 * v + 1)) + 1 / (2 * v + 1) = 1 := by field_simp
  have ht : 0 < 1 / (2 * (v : ℝ) + 1) := by positivity
  have hprod := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ 2 * v)
  have hpos : 0 < 2 * v * m y + (y - a) := by
    simp only [y]
    nlinarith [Real.sqrt_nonneg (v : ℝ), v.coe_nonneg]
  have := hneg hy
  simp only [Pi.neg_apply] at this
  linarith [Real.sqrt_nonneg ((y - a) ^ 2 - 4 * v)]

/-- Above the upper edge the real transform of `semicircleReal a v` is negative. -/
theorem resolventTransform_semicircleReal_neg (hx : a + 2 * √(v : ℝ) < x) :
    resolventTransform (semicircleReal a v) x < 0 := by
  refine (resolventTransform_nonpos_of_ae_le (ae_le_add_two_mul_sqrt_semicircleReal a v)
    hx).lt_of_ne fun h ↦ ?_
  have hq := resolventTransform_semicircleReal_quadratic_eq_zero_of_notMem_support
    (notMem_support_semicircleReal_of_lt hx)
  rw [h] at hq
  norm_num at hq

/-- Above the upper edge the real transform `m` of `semicircleReal a v` satisfies `-1 < √v m(x)`;
for `v > 0` this is `m(x) > -1 / √v`. -/
theorem neg_one_lt_sqrt_mul_resolventTransform_semicircleReal (hx : a + 2 * √(v : ℝ) < x) :
    -1 < √(v : ℝ) * resolventTransform (semicircleReal a v) x := by
  set m := resolventTransform (semicircleReal a v) x
  rcases (Real.sqrt_nonneg (v : ℝ)).eq_or_lt with hv | hv
  · rw [← hv, zero_mul]
    norm_num
  have hvv := Real.mul_self_sqrt v.coe_nonneg
  have hD := two_mul_mul_resolventTransform_semicircleReal_add_eq_sqrt hx
  -- `√((x - a)² - 4 v) > x - a - 2√v`, since the difference of squares is `4√v (x - a - 2√v)`.
  have hkey : x - a - 2 * √(v : ℝ) < √((x - a) ^ 2 - 4 * v) := by
    rw [Real.lt_sqrt (by linarith)]
    nlinarith
  by_contra! h
  nlinarith [mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 * √(v : ℝ))]

/-- Above the upper edge the real transform `m` of `semicircleReal a v` has derivative
`m'(x) = -m(x) / √((x - a)² - 4 v)`. -/
theorem hasDerivAt_resolventTransform_semicircleReal_of_lt (hx : a + 2 * √(v : ℝ) < x) :
    HasDerivAt (resolventTransform (semicircleReal a v))
      (-resolventTransform (semicircleReal a v) x / √((x - a) ^ 2 - 4 * v)) x := by
  rw [← two_mul_mul_resolventTransform_semicircleReal_add_eq_sqrt hx]
  exact hasDerivAt_resolventTransform_semicircleReal_of_notMem_support
    (notMem_support_semicircleReal_of_lt hx)

/-- The real transform of `semicircleReal a v` is strictly increasing above the upper edge. -/
theorem strictMonoOn_resolventTransform_semicircleReal_Ioi :
    StrictMonoOn (resolventTransform (semicircleReal a v)) (Ioi (a + 2 * √(v : ℝ))) :=
  strictMonoOn_resolventTransform (IsProbabilityMeasure.ne_zero _) (convex_Ioi _)
    (disjoint_left.2 fun _ ↦ notMem_support_semicircleReal_of_lt)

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

/-- At the upper edge `a + 2√v` of `semicircleReal a v`, the derivative `∫ (t - x)⁻² dσ(t)` of
its real transform tends to `+∞` as `x` decreases to the edge. -/
theorem tendsto_deriv_resolventTransform_semicircleReal_nhdsGT :
    Tendsto (deriv (resolventTransform (semicircleReal a v) : ℝ → ℝ))
      (𝓝[>] (a + 2 * √(v : ℝ))) atTop := by
  set m : ℝ → ℝ := resolventTransform (semicircleReal a v)
  set e := a + 2 * √(v : ℝ)
  -- On `(e, e + 1]`, `-m(x) ≥ -m(e + 1) > 0`, while `√((x - a)² - 4 v)` decreases to `0`.
  have hm : m (e + 1) < 0 := resolventTransform_semicircleReal_neg (by linarith)
  have hsqrt : Tendsto (fun x : ℝ ↦ √((x - a) ^ 2 - 4 * v)) (𝓝[>] e) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have he : (e - a) ^ 2 - 4 * (v : ℝ) = 0 := by
        rw [show e - a = 2 * √(v : ℝ) by ring, mul_pow, Real.sq_sqrt v.coe_nonneg]
        ring
      have h := ((show Continuous fun x : ℝ ↦ √((x - a) ^ 2 - 4 * v) by fun_prop).tendsto e)
      rw [he, Real.sqrt_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : e < x)
      exact Real.sqrt_pos.2 (sub_sq_sub_four_mul_pos_of_add_two_mul_sqrt_lt hx)
  refine tendsto_atTop_mono' _ ?_ (hsqrt.inv_tendsto_nhdsGT_zero.const_mul_atTop (neg_pos.2 hm))
  filter_upwards [Ioc_mem_nhdsGT (show e < e + 1 by linarith)] with x hx
  rw [(hasDerivAt_resolventTransform_semicircleReal_of_lt hx.1).deriv, Pi.inv_apply,
    div_eq_mul_inv]
  have hmx : m x ≤ m (e + 1) := strictMonoOn_resolventTransform_semicircleReal_Ioi.monotoneOn
    hx.1 (show e < e + 1 by linarith) hx.2
  gcongr

/-- **Reflection.** The real transform of `semicircleReal (-a) v` at `-x` is the negative of the
real transform of `semicircleReal a v` at `x`. -/
theorem resolventTransform_semicircleReal_neg_neg (a : ℝ) (v : ℝ≥0) (x : ℝ) :
    resolventTransform (semicircleReal (-a) v) (-x) =
      -resolventTransform (semicircleReal a v) x := by
  have h := map_affine_semicircleReal a 0 (-1) v
  simp only [zero_add, neg_one_mul, neg_one_sq, Real.toNNReal_one, one_mul] at h
  rw [← h, Measure.resolventTransform_map_neg]

/-- Below the lower edge `a - 2√v`, the real transform `m` of `semicircleReal a v` satisfies
`2 v m(x) + (x - a) = -√((x - a)² - 4 v)`. -/
theorem two_mul_mul_resolventTransform_semicircleReal_add_eq_neg_sqrt
    (hx : x < a - 2 * √(v : ℝ)) :
    2 * v * resolventTransform (semicircleReal a v) x + (x - a) = -√((x - a) ^ 2 - 4 * v) := by
  have h := two_mul_mul_resolventTransform_semicircleReal_add_eq_sqrt (a := -a) (v := v)
    (x := -x) (by linarith)
  have hsq : (-x - -a) ^ 2 = (x - a) ^ 2 := by ring
  rw [resolventTransform_semicircleReal_neg_neg, hsq] at h
  linarith

/-- Below the lower edge the real transform of `semicircleReal a v` is positive. -/
theorem resolventTransform_semicircleReal_pos (hx : x < a - 2 * √(v : ℝ)) :
    0 < resolventTransform (semicircleReal a v) x := by
  have h := resolventTransform_semicircleReal_neg (a := -a) (v := v) (x := -x) (by linarith)
  rw [resolventTransform_semicircleReal_neg_neg] at h
  linarith

/-- Below the lower edge the real transform `m` of `semicircleReal a v` has derivative
`m'(x) = m(x) / √((x - a)² - 4 v)`. -/
theorem hasDerivAt_resolventTransform_semicircleReal_of_lt_sub (hx : x < a - 2 * √(v : ℝ)) :
    HasDerivAt (resolventTransform (semicircleReal a v))
      (resolventTransform (semicircleReal a v) x / √((x - a) ^ 2 - 4 * v)) x := by
  rw [← neg_div_neg_eq, ← two_mul_mul_resolventTransform_semicircleReal_add_eq_neg_sqrt hx]
  exact hasDerivAt_resolventTransform_semicircleReal_of_notMem_support
    (notMem_support_semicircleReal_of_lt_sub hx)

/-- The real transform of `semicircleReal a v` is strictly increasing below the lower edge. -/
theorem strictMonoOn_resolventTransform_semicircleReal_Iio :
    StrictMonoOn (resolventTransform (semicircleReal a v)) (Iio (a - 2 * √(v : ℝ))) :=
  strictMonoOn_resolventTransform (IsProbabilityMeasure.ne_zero _) (convex_Iio _)
    (disjoint_left.2 fun _ ↦ notMem_support_semicircleReal_of_lt_sub)

end RealAxis

end TauCeti.Probability
