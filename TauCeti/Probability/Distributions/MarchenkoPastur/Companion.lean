/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Measure.ResolventTransform
public import TauCeti.Probability.Distributions.MarchenkoPastur.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.MeasureTheory.Measure.ResolventTransform.Real
import TauCeti.Probability.Distributions.MarchenkoPastur.ResolventTransform

/-!
# The companion transform of the Marchenko–Pastur law

Let `m(x) = ∫ (t - x)⁻¹ d(marchenkoPastur y)(t)` be the real resolvent transform of the
Marchenko–Pastur law at a real point `x` outside its support. Its companion
transform is `s(x) = y m(x) - (1 - y) / x`
(`TauCeti.Probability.marchenkoPasturCompanion`): it is the limit of the resolvent transforms
of the companion matrices `XᴴX/n` of sample covariance matrices `XXᴴ/n` with aspect ratio `y`.

Off the support and away from `0`, `s` solves `x s² + (x + 1 - y) s + 1 = 0`. Above the upper
edge `(1 + √y)²` it is the root to the right of the midpoint of the two roots,
`2 x s + (x + 1 - y) = √((x + 1 - y)² - 4x)`, and it takes values in `(-(1 + √y)⁻¹, 0)`.
There `x = -s⁻¹ + y / (1 + s)`, and `s` is strictly increasing.

## Main results

* `TauCeti.Probability.marchenkoPasturCompanion_quadratic_eq_zero`: the quadratic equation of
  the companion transform at real points off the support.
* `TauCeti.Probability.two_mul_mul_marchenkoPasturCompanion_add_eq_sqrt`,
  `TauCeti.Probability.two_mul_mul_marchenkoPasturCompanion_add_pos`: the choice of root
  above the edge, which gives the closed form of the companion transform there.
* `TauCeti.Probability.neg_inv_one_add_sqrt_lt_marchenkoPasturCompanion`,
  `TauCeti.Probability.marchenkoPasturCompanion_neg`,
  `TauCeti.Probability.neg_inv_add_div_one_add_marchenkoPasturCompanion`,
  `TauCeti.Probability.strictMonoOn_marchenkoPasturCompanion`: range, inversion and monotonicity
  above the edge.
* `TauCeti.Probability.marchenkoPasturCompanion_quadratic_eq_zero_of_notMem_image_support`,
  `TauCeti.Probability.im_marchenkoPasturCompanion_pos`: at nonzero complex points off the
  embedded support of `MP_y` the companion transform solves the same quadratic equation, and it
  maps the upper half-plane into itself.
* `TauCeti.Probability.hasDerivAt_marchenkoPasturCompanion`,
  `TauCeti.Probability.deriv_marchenkoPasturCompanion_mul_two_mul_mul_marchenkoPasturCompanion_add`:
  the derivative of the companion transform, and the relation obtained by differentiating its
  quadratic equation.
* `TauCeti.Probability.continuousOn_deriv_marchenkoPasturCompanion`,
  `TauCeti.Probability.tendsto_deriv_marchenkoPasturCompanion_nhdsGT`: the derivative is continuous
  above the edge and, for `y > 0`, tends to `+∞` as `x` decreases to the edge.

## References

* J. W. Silverstein, Z. D. Bai, *On the empirical distribution of eigenvalues of a class of large
  dimensional random matrices*, J. Multivariate Anal. 54 (1995), 175–192.
* J. Yao, S. Zheng, Z. Bai, *Large Sample Covariance Matrices and High-Dimensional Data Analysis*,
  Cambridge University Press, 2015.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace TauCeti.Probability

/-- The companion transform `y m(z) - (1 - y) z⁻¹` of the Marchenko–Pastur law `MP_y`, where `m`
is its resolvent transform, with values in `ℝ` or `ℂ`. It is the limit of the resolvent transforms
of the companion matrices `XᴴX/n` of sample covariance matrices `XXᴴ/n` with aspect ratio `y`. -/
def marchenkoPasturCompanion {A : Type*} [RCLike A] (y : ℝ≥0) (z : A) : A :=
  ((y : ℝ) : A) * resolventTransform (marchenkoPastur y) z - (1 - ((y : ℝ) : A)) * z⁻¹

/-- The defining formula of `marchenkoPasturCompanion`. -/
theorem marchenkoPasturCompanion_def {A : Type*} [RCLike A] (y : ℝ≥0) (z : A) :
    marchenkoPasturCompanion y z =
      ((y : ℝ) : A) * resolventTransform (marchenkoPastur y) z - (1 - ((y : ℝ) : A)) * z⁻¹ :=
  (rfl)

/-- At a real point, the complex companion transform of `MP_y` is the real one. -/
@[simp, norm_cast]
theorem marchenkoPasturCompanion_ofReal (y : ℝ≥0) (x : ℝ) :
    marchenkoPasturCompanion y (x : ℂ) = ((marchenkoPasturCompanion y x : ℝ) : ℂ) := by
  simp [marchenkoPasturCompanion_def]

variable {y : ℝ≥0} {x : ℝ}

/-- A real point above the upper edge of `MP_y` is positive. -/
theorem pos_of_one_add_sqrt_sq_lt (hx : (1 + √(y : ℝ)) ^ 2 < x) : 0 < x :=
  (sq_nonneg _).trans_lt hx

/-- At nonzero complex points off the support of `MP_y`, the companion transform `s` satisfies the
quadratic equation `z * (s * s) + (z + 1 - y) * s + 1 = 0`. -/
theorem marchenkoPasturCompanion_quadratic_eq_zero_of_notMem_image_support {z : ℂ}
    (hz : z ∉ ((↑) : ℝ → ℂ) '' (marchenkoPastur y).support) (hz0 : z ≠ 0) :
    z * (marchenkoPasturCompanion y z * marchenkoPasturCompanion y z) +
      (z + 1 - y) * marchenkoPasturCompanion y z + 1 = 0 := by
  have hzi : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
  have hq := resolventTransform_marchenkoPastur_quadratic_eq_zero hz
  rw [marchenkoPasturCompanion_def]
  set m := resolventTransform (marchenkoPastur y) z
  linear_combination (y : ℂ) * hq +
    (-2 * y * (1 - y) * m + (1 - y) ^ 2 * z⁻¹ - (1 - y)) * hzi

/-- Off the support of `MP_y` and away from `0`, the companion transform `s` satisfies the
quadratic equation `x * (s * s) + (x + 1 - y) * s + 1 = 0`. -/
theorem marchenkoPasturCompanion_quadratic_eq_zero (hx : x ∉ (marchenkoPastur y).support)
    (hx0 : x ≠ 0) :
    x * (marchenkoPasturCompanion y x * marchenkoPasturCompanion y x) +
      (x + 1 - y) * marchenkoPasturCompanion y x + 1 = 0 := by
  have h := marchenkoPasturCompanion_quadratic_eq_zero_of_notMem_image_support (y := y)
    (z := x) (by rwa [Complex.ofReal_injective.mem_set_image]) (Complex.ofReal_ne_zero.2 hx0)
  rw [marchenkoPasturCompanion_ofReal] at h
  exact_mod_cast h

/-- The companion quadratic equation above the upper edge of `MP_y`. -/
theorem marchenkoPasturCompanion_quadratic_eq_zero_of_lt (hx : (1 + √(y : ℝ)) ^ 2 < x) :
    x * (marchenkoPasturCompanion y x * marchenkoPasturCompanion y x) +
      (x + 1 - y) * marchenkoPasturCompanion y x + 1 = 0 :=
  marchenkoPasturCompanion_quadratic_eq_zero (notMem_support_marchenkoPastur_of_lt hx)
    (pos_of_one_add_sqrt_sq_lt hx).ne'

/-- Away from `0`, `2 x s + (x + 1 - y)` for the companion transform `s` of `MP_y` is
`2 y x m + (x + y - 1)` for its real resolvent transform `m`. -/
private lemma two_mul_mul_marchenkoPasturCompanion_add_eq (hx0 : x ≠ 0) :
    2 * x * marchenkoPasturCompanion y x + (x + 1 - y) =
      2 * y * x * resolventTransform (marchenkoPastur y) x + (x + y - 1) := by
  simp only [marchenkoPasturCompanion_def, RCLike.ofReal_real_eq_id, id]
  field_simp
  ring

/-- Above the upper edge of `MP_y`, the companion transform `s` is the root of its quadratic
equation given by `2 x s + (x + 1 - y) = √((x + 1 - y)² - 4 x)`. -/
theorem two_mul_mul_marchenkoPasturCompanion_add_eq_sqrt (hx : (1 + √(y : ℝ)) ^ 2 < x) :
    2 * x * marchenkoPasturCompanion y x + (x + 1 - y) = √((x + 1 - y) ^ 2 - 4 * x) := by
  rw [two_mul_mul_marchenkoPasturCompanion_add_eq (pos_of_one_add_sqrt_sq_lt hx).ne',
    two_mul_mul_resolventTransform_marchenkoPastur_add_eq_sqrt hx]
  congr 1
  ring

/-- Above the upper edge of `MP_y`, the companion transform lies strictly to the right of the
midpoint `-(x + 1 - y) / (2 x)` of the two roots of its quadratic equation. -/
theorem two_mul_mul_marchenkoPasturCompanion_add_pos (hx : (1 + √(y : ℝ)) ^ 2 < x) :
    0 < 2 * x * marchenkoPasturCompanion y x + (x + 1 - y) := by
  rw [two_mul_mul_marchenkoPasturCompanion_add_eq (pos_of_one_add_sqrt_sq_lt hx).ne']
  exact two_mul_mul_resolventTransform_marchenkoPastur_add_pos hx

/-- Above the upper edge of `MP_y`, the companion transform is negative. -/
theorem marchenkoPasturCompanion_neg (hx : (1 + √(y : ℝ)) ^ 2 < x) :
    marchenkoPasturCompanion y x < 0 := by
  have hq := marchenkoPasturCompanion_quadratic_eq_zero_of_lt hx
  have hr0 := Real.sqrt_nonneg (y : ℝ)
  have hr := Real.sq_sqrt y.coe_nonneg
  have hx1 : 0 < x + 1 - y := by nlinarith
  set s := marchenkoPasturCompanion y x
  by_contra! hs
  nlinarith [mul_nonneg (mul_nonneg (pos_of_one_add_sqrt_sq_lt hx).le hs) hs, mul_nonneg hx1.le hs]

/-- Above the upper edge of `MP_y`, the companion transform `s` satisfies `-1 < (1 + √y) s`. -/
theorem neg_one_lt_mul_marchenkoPasturCompanion (hx : (1 + √(y : ℝ)) ^ 2 < x) :
    -1 < (1 + √(y : ℝ)) * marchenkoPasturCompanion y x := by
  have hq := marchenkoPasturCompanion_quadratic_eq_zero_of_lt hx
  have hP := two_mul_mul_marchenkoPasturCompanion_add_pos hx
  have hs := marchenkoPasturCompanion_neg hx
  set s := marchenkoPasturCompanion y x
  -- From the choice of root, `x s² < 1`, and `(1 + √y)² < x`.
  have hxs : x * (s * s) < 1 := by nlinarith
  have h1 : ((1 + √(y : ℝ)) * s) ^ 2 < 1 := by nlinarith [mul_pos_of_neg_of_neg hs hs]
  nlinarith

/-- Above the upper edge of `MP_y`, the companion transform exceeds `-(1 + √y)⁻¹`. -/
theorem neg_inv_one_add_sqrt_lt_marchenkoPasturCompanion (hx : (1 + √(y : ℝ)) ^ 2 < x) :
    -(1 + √(y : ℝ))⁻¹ < marchenkoPasturCompanion y x := by
  rw [show -(1 + √(y : ℝ))⁻¹ = -1 / (1 + √(y : ℝ)) by ring, div_lt_iff₀ (by positivity)]
  linarith [neg_one_lt_mul_marchenkoPasturCompanion hx]

/-- Above the upper edge of `MP_y`, the companion transform `s` inverts the map
`s ↦ -s⁻¹ + y / (1 + s)`. -/
theorem neg_inv_add_div_one_add_marchenkoPasturCompanion (hx : (1 + √(y : ℝ)) ^ 2 < x) :
    -(marchenkoPasturCompanion y x)⁻¹ + y / (1 + marchenkoPasturCompanion y x) = x := by
  have hq := marchenkoPasturCompanion_quadratic_eq_zero_of_lt hx
  have hs := marchenkoPasturCompanion_neg hx
  have hs1 : 0 < 1 + marchenkoPasturCompanion y x := by
    have h := neg_inv_one_add_sqrt_lt_marchenkoPasturCompanion hx
    have : (1 + √(y : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simp)
    linarith
  set s := marchenkoPasturCompanion y x
  have hs0 : s ≠ 0 := hs.ne
  have hs1' : 1 + s ≠ 0 := hs1.ne'
  field_simp
  linear_combination -hq

/-- The map `s ↦ -s⁻¹ + r² / (1 + s)` is monotone on `(-(1 + r)⁻¹, 0)` for `r ≥ 0`. -/
private lemma neg_inv_add_sq_div_one_add_le {r a b : ℝ} (hr : 0 ≤ r) (ha : -1 < (1 + r) * a)
    (hab : a ≤ b) (hb : b < 0) : -a⁻¹ + r ^ 2 / (1 + a) ≤ -b⁻¹ + r ^ 2 / (1 + b) := by
  have ha0 : a < 0 := hab.trans_lt hb
  have ha1 : -(r * a) < 1 + a := by linarith
  have hb1 : -(r * b) < 1 + b := by nlinarith
  have hra : 0 ≤ -(r * a) := by nlinarith
  have hrb : 0 ≤ -(r * b) := by nlinarith
  have hnum : 0 ≤ (1 + a) * (1 + b) - r ^ 2 * a * b := by
    nlinarith [mul_le_mul ha1.le hb1.le hrb (hra.trans ha1.le)]
  have hden : 0 < a * b * (1 + a) * (1 + b) := by
    have := mul_pos_of_neg_of_neg ha0 hb
    have := hra.trans_lt ha1
    have := hrb.trans_lt hb1
    positivity
  have ha0' : a ≠ 0 := ha0.ne
  have hb0 : b ≠ 0 := hb.ne
  have ha1' : 1 + a ≠ 0 := (hra.trans_lt ha1).ne'
  have hb1' : 1 + b ≠ 0 := (hrb.trans_lt hb1).ne'
  rw [← sub_nonneg]
  have key : -b⁻¹ + r ^ 2 / (1 + b) - (-a⁻¹ + r ^ 2 / (1 + a)) =
      (b - a) * ((1 + a) * (1 + b) - r ^ 2 * a * b) / (a * b * (1 + a) * (1 + b)) := by
    field_simp
    ring
  rw [key]
  exact div_nonneg (mul_nonneg (sub_nonneg.2 hab) hnum) hden.le

/-- The companion transform of `MP_y` is strictly increasing above the upper edge. -/
theorem strictMonoOn_marchenkoPasturCompanion :
    StrictMonoOn (marchenkoPasturCompanion y : ℝ → ℝ) (Ioi ((1 + √(y : ℝ)) ^ 2)) := by
  intro x₁ hx₁ x₂ hx₂ h
  by_contra! hle
  have := neg_inv_add_sq_div_one_add_le (Real.sqrt_nonneg _)
    (neg_one_lt_mul_marchenkoPasturCompanion hx₂) hle
    (marchenkoPasturCompanion_neg hx₁)
  rw [Real.sq_sqrt y.coe_nonneg, neg_inv_add_div_one_add_marchenkoPasturCompanion hx₂,
    neg_inv_add_div_one_add_marchenkoPasturCompanion hx₁] at this
  linarith

/-- Off the support of `MP_y` and away from `0`, the companion transform has derivative
`y ∫ (t - z)⁻² dMP_y(t) + (1 - y) z⁻²`. -/
theorem hasDerivAt_marchenkoPasturCompanion {A : Type*} [RCLike A] {z : A}
    (hz : z ∉ algebraMap ℝ A '' (marchenkoPastur y).support) (hz0 : z ≠ 0) :
    HasDerivAt (marchenkoPasturCompanion y)
      (((y : ℝ) : A) * ∫ t, resolvent z t ^ 2 ∂marchenkoPastur y +
        (1 - ((y : ℝ) : A)) * (z ^ 2)⁻¹) z := by
  have h := ((hasDerivAt_resolventTransform z hz).const_mul ((y : ℝ) : A)).sub
    ((hasDerivAt_inv hz0).const_mul (1 - ((y : ℝ) : A)))
  have hf : marchenkoPasturCompanion y = fun w : A ↦
      ((y : ℝ) : A) * resolventTransform (marchenkoPastur y) w - (1 - ((y : ℝ) : A)) * w⁻¹ :=
    funext fun w ↦ marchenkoPasturCompanion_def y w
  rw [hf]
  convert h using 1
  ring

/-- Off the support of `MP_y` and away from `0`, the derivative of the companion transform `s`
satisfies `s' (2 x s + (x + 1 - y)) = -s (1 + s)`, obtained by differentiating the quadratic
equation. -/
theorem deriv_marchenkoPasturCompanion_mul_two_mul_mul_marchenkoPasturCompanion_add
    (hx : x ∉ (marchenkoPastur y).support) (hx0 : x ≠ 0) :
    deriv (marchenkoPasturCompanion y) x *
        (2 * x * marchenkoPasturCompanion y x + (x + 1 - y)) =
      -(marchenkoPasturCompanion y x * (1 + marchenkoPasturCompanion y x)) := by
  obtain ⟨s', hs'⟩ : ∃ s', HasDerivAt (marchenkoPasturCompanion y : ℝ → ℝ) s' x :=
    ⟨_, hasDerivAt_marchenkoPasturCompanion (by simpa using hx) hx0⟩
  rw [hs'.deriv]
  set S : ℝ → ℝ := marchenkoPasturCompanion y
  -- The quadratic expression vanishes near `x`, so its derivative there is `0`.
  have hF : HasDerivAt (fun w : ℝ ↦ w * (S w * S w) + (w + 1 - y) * S w + 1)
      (S x * S x + x * (s' * S x + S x * s') + (S x + (x + 1 - y) * s')) x := by
    convert (((hasDerivAt_id' x).mul (hs'.mul hs')).add
      ((((hasDerivAt_id' x).add_const 1).sub_const (y : ℝ)).mul hs')).add_const 1 using 1
    simp only [Pi.mul_apply]
    ring
  have hF0 : HasDerivAt (fun w : ℝ ↦ w * (S w * S w) + (w + 1 - y) * S w + 1) 0 x := by
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Measure.isClosed_support.isOpen_compl.mem_nhds hx,
      isOpen_ne.mem_nhds hx0] with w hw hw0
    exact marchenkoPasturCompanion_quadratic_eq_zero hw hw0
  linear_combination hF.unique hF0

/-- Above the upper edge of `MP_y`, the companion transform `s` has derivative
`-s (1 + s) / √((x + 1 - y)² - 4 x)`. -/
theorem hasDerivAt_marchenkoPasturCompanion_of_lt (hx : (1 + √(y : ℝ)) ^ 2 < x) :
    HasDerivAt (marchenkoPasturCompanion y : ℝ → ℝ)
      (-(marchenkoPasturCompanion y x * (1 + marchenkoPasturCompanion y x)) /
        √((x + 1 - y) ^ 2 - 4 * x)) x := by
  have hsupp := notMem_support_marchenkoPastur_of_lt hx
  have hx0 := (pos_of_one_add_sqrt_sq_lt hx).ne'
  have hd : DifferentiableAt ℝ (marchenkoPasturCompanion y : ℝ → ℝ) x :=
    (hasDerivAt_marchenkoPasturCompanion (by simpa using hsupp) hx0).differentiableAt
  rw [← deriv_marchenkoPasturCompanion_mul_two_mul_mul_marchenkoPasturCompanion_add hsupp hx0,
    ← two_mul_mul_marchenkoPasturCompanion_add_eq_sqrt hx,
    mul_div_cancel_right₀ _ (two_mul_mul_marchenkoPasturCompanion_add_pos hx).ne']
  exact hd.hasDerivAt

/-- Above the upper edge of `MP_y`, the derivative of the companion transform is continuous. -/
theorem continuousOn_deriv_marchenkoPasturCompanion :
    ContinuousOn (deriv (marchenkoPasturCompanion y : ℝ → ℝ)) (Ioi ((1 + √(y : ℝ)) ^ 2)) := by
  refine ContinuousOn.congr (fun x hx ↦ ContinuousAt.continuousWithinAt ?_)
    fun x hx ↦ (hasDerivAt_marchenkoPasturCompanion_of_lt hx).deriv
  have hs := (hasDerivAt_marchenkoPasturCompanion_of_lt hx).continuousAt
  refine (hs.mul (hs.const_add 1)).neg.div (by fun_prop) ?_
  rw [← two_mul_mul_marchenkoPasturCompanion_add_eq_sqrt hx]
  exact (two_mul_mul_marchenkoPasturCompanion_add_pos hx).ne'

/-- For `y > 0`, the derivative of the companion transform of `MP_y` tends to `+∞` as `x` decreases
to the upper edge `(1 + √y)²`. -/
theorem tendsto_deriv_marchenkoPasturCompanion_nhdsGT (hy : 0 < y) :
    Tendsto (deriv (marchenkoPasturCompanion y : ℝ → ℝ)) (𝓝[>] ((1 + √(y : ℝ)) ^ 2)) atTop := by
  set s : ℝ → ℝ := marchenkoPasturCompanion y
  set e := (1 + √(y : ℝ)) ^ 2 with he_def
  have hr : 0 < √(y : ℝ) := Real.sqrt_pos.2 hy
  -- On `(e, e + 1]`, `-s (1 + s)` is at least a positive constant, while the square root in the
  -- denominator tends to `0` at the edge.
  have hs₁ : s (e + 1) < 0 := marchenkoPasturCompanion_neg (lt_add_one e)
  have hc : 0 < 1 - (1 + √(y : ℝ))⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ (by linarith))
  have hsqrt : Tendsto (fun x : ℝ ↦ √((x + 1 - y) ^ 2 - 4 * x)) (𝓝[>] e) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have he : (e + 1 - y) ^ 2 - 4 * e = 0 := by
        rw [he_def]
        linear_combination (√(y : ℝ) ^ 2 + 4 * √(y : ℝ) + 4 - y) * Real.sq_sqrt y.coe_nonneg
      have h := (show Continuous fun x : ℝ ↦ √((x + 1 - y) ^ 2 - 4 * x) by fun_prop).tendsto e
      rw [he, Real.sqrt_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : e < x)
      rw [mem_Ioi, ← two_mul_mul_marchenkoPasturCompanion_add_eq_sqrt hx]
      exact two_mul_mul_marchenkoPasturCompanion_add_pos hx
  refine tendsto_atTop_mono' _ ?_
    (hsqrt.inv_tendsto_nhdsGT_zero.const_mul_atTop (mul_pos (neg_pos.2 hs₁) hc))
  filter_upwards [Ioc_mem_nhdsGT (lt_add_one e)] with x hx
  rw [(hasDerivAt_marchenkoPasturCompanion_of_lt hx.1).deriv, Pi.inv_apply, div_eq_mul_inv,
    ← neg_mul]
  have hsx : s x ≤ s (e + 1) :=
    strictMonoOn_marchenkoPasturCompanion.monotoneOn hx.1 (lt_add_one e) hx.2
  have hlow : -(1 + √(y : ℝ))⁻¹ < s x := neg_inv_one_add_sqrt_lt_marchenkoPasturCompanion hx.1
  have hsx0 : 0 ≤ -s x := by linarith
  gcongr
  linarith

section UpperHalfPlane

variable {z : ℂ}

/-- In the upper half-plane, the companion transform of `MP_y` has positive imaginary part. -/
theorem im_marchenkoPasturCompanion_pos (hz : 0 < z.im) :
    0 < (marchenkoPasturCompanion y z).im := by
  -- When `y ≥ 1`, the atom `1 - y⁻¹` of `MP_y` at `0` cancels the term `(1 - y) z⁻¹`. What
  -- remains is `y` times the transform of the part of `MP_y` off `0`, plus `-(1 - y)₊ z⁻¹`.
  set μ := marchenkoPastur y
  have hsplit : resolventTransform μ z =
      μ.real {0} * (-z)⁻¹ + resolventTransform (μ.restrict {0}ᶜ) z := by
    rw [resolventTransform_apply, resolventTransform_apply,
      ← integral_add_compl (measurableSet_singleton 0)
        (integrable_resolvent_of_im_ne_zero hz.ne'), integral_singleton,
      Complex.resolvent_real_eq_inv]
    simp [Complex.real_smul]
  set R := resolventTransform (μ.restrict {0}ᶜ) z
  have hzpos : 0 < z.im / Complex.normSq z :=
    div_pos hz (Complex.normSq_pos.2 fun h ↦ by simp [h] at hz)
  have him : (marchenkoPasturCompanion y z).im =
      y * R.im + (y * μ.real {0} + 1 - y) * (z.im / Complex.normSq z) := by
    rw [marchenkoPasturCompanion_def, hsplit]
    simp [Complex.inv_im]
    ring
  rw [him]
  rcases eq_or_lt_of_le y.coe_nonneg with hy | hy
  · rw [← hy]
    simpa using hzpos
  have hc : (y : ℝ) - 1 ≤ y * μ.real {0} := by
    rw [measureReal_def, marchenkoPastur_singleton_zero, ENNReal.toReal_ofReal']
    calc (y : ℝ) - 1 = y * ((y - 1) / y) := by field_simp
      _ ≤ _ := by gcongr; exact le_max_left _ _
  have hR : 0 < R.im := by
    refine im_resolventTransform_pos (fun h ↦ ?_) hz
    rw [Measure.restrict_eq_zero, marchenkoPastur_compl_singleton_zero hy] at h
    exact (ENNReal.ofReal_pos.2 (lt_min one_pos (inv_pos.2 hy))).ne' h
  nlinarith [mul_pos hy hR, mul_nonneg (by linarith : (0 : ℝ) ≤ y * μ.real {0} + 1 - y) hzpos.le]

end UpperHalfPlane

end TauCeti.Probability
