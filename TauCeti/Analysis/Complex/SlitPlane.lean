/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Algebra.Field.LinearFractional
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Basic.Complex.PartialFractions
import TauCeti.LinearAlgebra.Complex.Finrank
import TauCeti.Topology.Algebra.Module.AddSMul

/-!
# Geometry of the complex slit plane

The quotient `z₂ / z₁` of two points of an open half-plane through the origin is never a
nonpositive real, so it lies in `Complex.slitPlane`. The half-plane is encoded by a normal
direction `a`: its members are the `z` with `0 < (conj a * z).re`. Specializations to the
four axis-aligned half-planes cover the common cases. Points within distance `1` of `1` lie in
the right half-plane, so this applies to quotients of nearly equal points; correspondingly, the
closed ball around `1` of radius `r` lies in the slit plane iff `r < 1`. A relative
displacement smaller than the distance to a pole also gives a slit-plane quotient; in particular
`1 + a / z` lies in the slit plane when `‖a‖ < ‖z‖`. So does `b / a` when the triangle inequality
`‖a - b‖ ≤ ‖a‖ + ‖b‖` is strict, the symmetric form of Rouché's hypothesis. A product of two
points in the right half-plane lies in the slit plane as well, also when one of them is a nonzero
point of its boundary, and positive real scaling preserves it. A real line `t ↦ 1 + t c` with
nonreal direction `c` stays in the slit plane. The slit plane is invariant under complex conjugation
and under inversion `z ↦ z⁻¹`.

For a point `z ≠ 1` of the unit circle, `-z` lies in the slit plane, and for a point `z ≠ 1` of
the closed unit disc, `1 - z` has positive real part. When `‖x‖ + ‖y‖ < 1`, the point
`x / (1 - y)` lies in the open unit disc, hence `1 - x / (1 - y)` lies in the slit plane.
The Möbius map `z ↦ z / (z - 1)` preserves the principal cut plane.
The maps `z ↦ −4z/(1 − z)²` on the unit disc and `z ↦ −27z/(4(1 − z)³)` on the disc
`‖z‖ < 1/2` take values in the principal cut plane `{w | 1 - w ∈ slitPlane}`.

Translating a point of the slit plane by a nonnegative real number keeps it in the slit plane,
and translating a point of `slitPlane ∪ {0}` by a positive one lands in the slit plane.
Moving a point of the slit plane vertically away from the real axis also keeps it there. A positive
real number divided by a point of the slit plane lies in the slit plane, so `c + t / w` does too
for `c > 0` and `t ≥ 0`.
The module also records a locally uniform lower bound for the distance from a point of the slit
plane to the closed negative half-axis. This bound locally dominates slit-plane kernels and thus
supports differentiation and holomorphy arguments for parameter-dependent Stieltjes integrals.
For `x` in the slit plane, `‖t + x‖` grows at least linearly in the real number `t ≥ 0`; this
controls integrands of the form `(t + x) ^ s` over `t ∈ (0, ∞)`, such as those of Carlson's
symmetric elliptic integrals.
For `x ∈ slitPlane ∪ {0}`, the quotient `a / (t + x)` is continuous for `t > 0` and the term
`x / (t + x) · t` stays bounded.

These criteria feed logarithm evaluations of index integrals: a curve piece confined to a
half-plane about the winding point has slit-compatible chord ratios, so its index integral
is a principal logarithm. The plane slit along the complement of a convex real set `S` is open
when `S` is, and star-shaped about every point of `S`
(`TauCeti.isOpen_setOf_im_ne_zero_or_re_mem`, `Convex.starConvex_setOf_im_ne_zero_or_re_mem`);
it meets the real axis exactly in `S`. The principal cut plane `{z : ℂ | 1 - z ∈ slitPlane}`
contains the open unit disc and is open, star-convex about every real point `x < 1` (in
particular about `0`), and preconnected, and is preserved under scaling by `[0, 1]`. So, for
every `m`, the pullback `{z : ℂ | 1 - z ^ m ∈ slitPlane}` is open, star-convex about `0`, and
connected for `0 < m`. By the identity theorem, two functions analytic on the principal cut plane
that agree on the open unit disc agree on all of it, and likewise on each such pullback.
Functions on the principal cut plane are studied near the tip `z = 1` of the cut through
`w = 1 - z`, which maps the cut-plane neighbourhood of `1` to the slit-plane neighbourhood of `0`
(`Complex.tendsto_one_sub_nhdsWithin_setOf_one_sub_mem_slitPlane`). The real limit `x → 1⁻` takes
place inside that cut-plane neighbourhood
(`Complex.tendsto_ofReal_nhdsLT_one_nhdsWithin_setOf_one_sub_mem_slitPlane`), so limits along it
specialise to real ones.
The plane `slitPlane ∩ {z | 1 - z ∈ slitPlane}`, cut along both `(-∞, 0]` and `[1, ∞)`, is
star-convex about `1/2`, hence preconnected, and two functions analytic on it that agree on
`ball 0 1 ∩ ball 1 1` agree on all of it.

Clockwise rotation `w ↦ exp (-t I) * w` by a small angle `t > 0` tends to the identity as
`t → 0+` (`Complex.tendsto_exp_neg_mul_I_mul_nhdsGT_zero`), and it moves a point `w > 0` of the
positive real axis into the open lower half-plane (`Complex.eventually_im_exp_neg_mul_I_mul_neg`).
Consequently, every point is eventually rotated into the principal cut plane
(`Complex.eventually_one_sub_exp_neg_mul_I_mul_mem_slitPlane`): a point off the cut `[1, ∞)`
stays there by openness, and a point of the cut leaves the real axis. Functions with a branch cut
along `[1, ∞)` whose values on the cut are their limits from the lower half-plane, such as the
principal polylogarithms, are therefore limits of their values on the cut plane along this
rotation.

The doubly cut plane `ℂ \ ((-∞, -1] ∪ [1, ∞)) = {z | 1 - z ∈ slitPlane ∧ 1 + z ∈ slitPlane}` is
exactly where `1 - z²` lies in the slit plane, so it is open and connected; the Möbius map
`z ↦ (1 + z) / (1 - z)` sends it bijectively onto the slit plane. On the cut plane
`ℂ \ (-∞, 1] = {z | z - 1 ∈ slitPlane}`, which is open and star-convex about `2`, the points `z`,
`z + 1`, `(z + 1) / (z - 1)` and `1 - z⁻²` lie in the slit plane, and so does `z² - 1` in the right
half-plane. For real `c`, `c² - z²` lies in the slit plane unless `z` is real with `|c| ≤ |z|`.
The cut plane `ℂ \ [0, ∞) = {z | -z ∈ slitPlane}` is open and
star-convex about every negative real, hence connected.

## Main declarations

* `Complex.one_sub_two_mul_add_sq_mem_slitPlane`
* `Complex.one_sub_and_add_ofReal_mem_slitPlane_iff`
* `Complex.dense_slitPlane`
* `Complex.ofReal_mul_ofReal_mem_slitPlane`
* `Complex.closedBall_one_subset_slitPlane_iff`
* `Complex.conj_mem_slitPlane`, `Complex.inv_mem_slitPlane_iff`,
  `Complex.mem_slitPlane_iff_add_ofReal_ne_zero`
* `Complex.ofReal_add_mul_I_mem_slitPlane_iff`, `Complex.ofReal_sub_mul_I_mem_slitPlane_iff`,
  `Complex.neg_I_mul_ofReal_add_mul_I_mem_slitPlane_iff`,
  `Complex.neg_I_mul_ofReal_sub_mul_I_mem_slitPlane_iff`: when `t ± ia` and `−i (t ± ia)` lie in
  the slit plane, for real `t`
* `Complex.sq_add_sq_ne_zero_of_mem_slitPlane`: `a² + t² ≠ 0` when some multiples `c (t ± ia)` lie
  in the slit plane
* `Complex.one_sub_mem_slitPlane_of_neg_mem_slitPlane`,
  `Complex.one_sub_inv_mem_slitPlane_of_neg_mem_slitPlane`: for `-z` in the slit plane, so are
  `1 - z` and `1 - z⁻¹`
* `Complex.neg_mem_slitPlane_of_norm_eq_one`, `Complex.re_one_sub_pos`
* `Complex.one_sub_mul_ofReal_mem_slitPlane`, `Complex.one_sub_ofReal_mul_mem_slitPlane`,
  `Complex.one_sub_sub_neg_mul_ofReal_mem_slitPlane`,
  `IsCompact.exists_le_norm_one_sub_ofReal_mul`
* `Complex.one_sub_mem_slitPlane_iff`, `Complex.one_sub_mem_slitPlane_of_norm_lt_one`
* `Complex.one_sub_div_sub_one_mem_slitPlane`
* `Complex.norm_div_one_sub_lt_one`
* `Complex.one_sub_neg_four_mul_div_one_sub_sq_mem_slitPlane`,
  `Complex.one_sub_neg_mul_div_one_sub_mem_slitPlane`,
  `Complex.one_sub_neg_twenty_seven_mul_div_mem_slitPlane`
* `Complex.isOpen_setOf_one_sub_mem_slitPlane`,
  `Complex.isOpen_slitPlane_inter_setOf_one_sub_mem_slitPlane`,
  `Complex.starConvex_setOf_one_sub_mem_slitPlane`,
  `Complex.starConvex_ofReal_setOf_one_sub_mem_slitPlane`,
  `Complex.starConvex_zero_setOf_one_sub_mem_slitPlane`,
  `Complex.isPreconnected_setOf_one_sub_mem_slitPlane`
* `Complex.tendsto_one_sub_nhdsWithin_setOf_one_sub_mem_slitPlane`,
  `Complex.tendsto_ofReal_nhdsLT_one_nhdsWithin_setOf_one_sub_mem_slitPlane`: limits at `1` in the
  cut plane
* `Complex.eqOn_setOf_one_sub_mem_slitPlane_of_eqOn_ball`: the identity theorem on the cut plane
* `Complex.isPreconnected_slitPlane_inter_setOf_one_sub_mem_slitPlane`,
  `Complex.eqOn_slitPlane_inter_setOf_one_sub_mem_slitPlane_of_eqOn_ball_inter_ball`: the plane cut
  along `(-∞, 0]` and `[1, ∞)` and the identity theorem on it
* `Complex.isOpen_setOf_one_sub_pow_mem_slitPlane`,
  `Complex.starConvex_zero_setOf_one_sub_pow_mem_slitPlane`,
  `Complex.isConnected_setOf_one_sub_pow_mem_slitPlane`
* `Complex.eqOn_setOf_one_sub_pow_mem_slitPlane_of_eqOn_ball`: the identity theorem on this
  pullback
* `Complex.ofReal_sq_sub_sq_mem_slitPlane_iff`, `Complex.one_sub_sq_mem_slitPlane_iff`,
  `Complex.one_sub_div_and_one_add_div_mem_slitPlane`,
  `Complex.one_add_div_one_sub_mem_slitPlane_iff`,
  `Complex.bijOn_one_add_div_one_sub`,
  `Complex.isOpen_setOf_one_sub_mem_slitPlane_and_one_add_mem_slitPlane`,
  `Complex.isConnected_setOf_one_sub_mem_slitPlane_and_one_add_mem_slitPlane`
* `Complex.mem_slitPlane_of_sub_one_mem_slitPlane`,
  `Complex.add_one_mem_slitPlane_of_sub_one_mem_slitPlane`,
  `Complex.add_one_div_sub_one_mem_slitPlane`, `Complex.sq_sub_one_mem_slitPlane`,
  `Complex.one_sub_inv_sq_mem_slitPlane_iff`, `Complex.one_sub_inv_sq_mem_slitPlane`
* `Complex.isOpen_setOf_sub_one_mem_slitPlane`,
  `Complex.starConvex_ofReal_setOf_sub_one_mem_slitPlane`,
  `Complex.isConnected_setOf_sub_one_mem_slitPlane`
* `TauCeti.positiveRayCompl`, `TauCeti.mem_positiveRayCompl`: the plane cut along the
  nonnegative real ray and its membership criterion.
* `Complex.isOpen_setOf_neg_mem_slitPlane`,
  `Complex.starConvex_ofReal_setOf_neg_mem_slitPlane`,
  `Complex.isConnected_setOf_neg_mem_slitPlane`
* `TauCeti.isOpen_setOf_im_ne_zero_or_re_mem`, `Convex.starConvex_setOf_im_ne_zero_or_re_mem`,
  `TauCeti.ofReal_mem_setOf_im_ne_zero_or_re_mem_iff`
* `TauCeti.div_sub_mem_slitPlane_of_dist_lt_dist`, `TauCeti.one_add_div_mem_slitPlane`
* `TauCeti.mem_slitPlane_of_norm_one_sub_lt_one_add`,
  `TauCeti.div_mem_slitPlane_of_norm_sub_lt_add`
* `TauCeti.div_mem_slitPlane_of_re_conj_mul_pos`
* `TauCeti.re_pos_of_norm_sub_one_lt_one`, `TauCeti.one_sub_div_re_pos`,
  `TauCeti.norm_sub_ofReal_le_max_of_mem_Icc`,
  `TauCeti.one_sub_inv_mem_slitPlane_iff`, `TauCeti.one_sub_inv_mem_slitPlane`
* `TauCeti.div_mem_slitPlane_of_re_pos`, `…_of_re_neg`, `…_of_im_pos`, `…_of_im_neg`
* `TauCeti.mul_mem_slitPlane_of_re_pos`, `TauCeti.mul_mem_slitPlane_of_re_pos_of_re_nonneg`
* `TauCeti.mul_ofReal_add_mul_I_mem_slitPlane`, `TauCeti.mul_ofReal_sub_mul_I_mem_slitPlane`:
  `c (t ± ia)` for `Re c > 0`, `Re a ≠ 0` and `Re (t ± ia) ≥ 0`
* `TauCeti.ofReal_mul_mem_slitPlane`, `TauCeti.div_ofReal_mem_slitPlane`,
  `TauCeti.ofReal_div_mem_slitPlane`
* `TauCeti.sub_mem_slitPlane_of_im_le_zero`
* `TauCeti.ofReal_add_mem_slitPlane`, `TauCeti.add_ofReal_mem_slitPlane`,
  `TauCeti.forall_natCast_add_mem_slitPlane_iff`,
  `TauCeti.ofReal_add_mem_slitPlane_of_mem_union`, `TauCeti.ofReal_add_ofReal_div_mem_slitPlane`
* `TauCeti.add_ofReal_mul_I_mem_slitPlane`: `z + s I` for `z ∈ slitPlane` and `0 ≤ s Im z`
* `TauCeti.ofReal_mem_slitPlane_union_zero`, `TauCeti.mem_slitPlane_union_zero_iff`
* `TauCeti.mem_slitPlane_of_re_nonneg_of_ne_zero`
* `TauCeti.ne_neg_natCast_of_mem_slitPlane`, `TauCeti.natCast_add_ne_zero_of_mem_slitPlane`
* `TauCeti.exists_pos_forall_mem_ball_mul_one_add_le_norm_add`,
  `TauCeti.exists_pos_forall_mem_mul_one_add_le_norm_add_of_isCompact`
* `TauCeti.exists_pos_mul_one_add_le_norm_ofReal_add`
* `TauCeti.exists_norm_div_ofReal_add_mul_le`, `TauCeti.continuousOn_div_ofReal_add`
* `TauCeti.exists_norm_inv_ofReal_add_le` -- `(t + p)⁻¹ = O((1 + t)⁻¹)` for `p ∈ slitPlane`
-/

public section

open Complex
open scoped NNReal

namespace TauCeti

/-- The plane slit along the complement of a real set `S`, `{z | z.im ≠ 0 ∨ z.re ∈ S}`, is open
when `S` is. -/
theorem isOpen_setOf_im_ne_zero_or_re_mem {S : Set ℝ} (hS : IsOpen S) :
    IsOpen {z : ℂ | z.im ≠ 0 ∨ z.re ∈ S} :=
  (isOpen_ne_fun Complex.continuous_im continuous_const).union
    (hS.preimage Complex.continuous_re)

/-- A real point lies in the plane slit along the complement of a real set `S`,
`{z | z.im ≠ 0 ∨ z.re ∈ S}`, exactly when it lies in `S`. -/
theorem ofReal_mem_setOf_im_ne_zero_or_re_mem_iff {S : Set ℝ} {c : ℝ} :
    (c : ℂ) ∈ {z : ℂ | z.im ≠ 0 ∨ z.re ∈ S} ↔ c ∈ S := by
  simp

/-- The plane slit along the complement of a convex real set `S`, `{z | z.im ≠ 0 ∨ z.re ∈ S}`,
is star-shaped about every point `c` of `S`: a segment from `c` either leaves the real axis or
stays in `S`. -/
theorem _root_.Convex.starConvex_setOf_im_ne_zero_or_re_mem {S : Set ℝ} (hS : Convex ℝ S) {c : ℝ}
    (hc : c ∈ S) : StarConvex ℝ (c : ℂ) {z : ℂ | z.im ≠ 0 ∨ z.re ∈ S} := by
  intro z hz s t hs ht hst
  simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.add_re, Complex.smul_re, Complex.smul_im,
    smul_eq_mul, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at hz ⊢
  rcases ht.eq_or_lt with rfl | ht
  · have hs_one : s = 1 := by linarith
    right
    simpa [hs_one] using hc
  · rcases hz with hz | hz
    · exact Or.inl (mul_ne_zero ht.ne' hz)
    · exact Or.inr (hS hc hz hs ht.le hst)

/-- Differences `z - s` with `z` in the closed lower half-plane lie in the slit plane when `s` lies
strictly above the real axis. -/
theorem sub_mem_slitPlane_of_im_le_zero {s z : ℂ} (him : 0 < s.im) (hz : z.im ≤ 0) :
    z - s ∈ slitPlane :=
  Or.inr (by rw [sub_im]; linarith : (z - s).im < 0).ne

/-- If `‖a‖ < ‖z‖`, then `1 + a / z` lies in the slit plane. -/
theorem one_add_div_mem_slitPlane {a z : ℂ} (h : ‖a‖ < ‖z‖) : 1 + a / z ∈ slitPlane :=
  mem_slitPlane_of_norm_lt_one <| by
    rwa [norm_div, div_lt_one ((norm_nonneg a).trans_lt h)]

/-- If `y` is closer to `x` than `x` is to `w`, then the quotient `(y - w) / (x - w)` lies in the
slit plane. -/
theorem div_sub_mem_slitPlane_of_dist_lt_dist
    {x y w : ℂ} (h : dist y x < dist x w) :
    (y - w) / (x - w) ∈ slitPlane := by
  have hne : x - w ≠ 0 := sub_ne_zero.mpr (dist_pos.mp (dist_nonneg.trans_lt h))
  have hsub : (y - w) / (x - w) = 1 + (y - x) / (x - w) := by field_simp; ring
  rw [hsub]
  exact one_add_div_mem_slitPlane (by simpa only [dist_eq_norm] using h)

/-- If the triangle inequality `‖1 - w‖ ≤ 1 + ‖w‖` is strict at `w`, then `w` lies in the slit
plane. Indeed equality holds exactly on the nonpositive reals, where `‖1 - w‖` and `1 + ‖w‖` are
both `1 - w.re`, and those are exactly the points the slit plane omits. -/
theorem mem_slitPlane_of_norm_one_sub_lt_one_add {w : ℂ} (h : ‖1 - w‖ < 1 + ‖w‖) :
    w ∈ slitPlane := by
  by_contra hw
  rw [mem_slitPlane_iff] at hw
  push Not at hw
  obtain ⟨hre, him⟩ := hw
  have hwe : w = (w.re : ℂ) := by
    apply Complex.ext <;> simp [him]
  rw [hwe] at h
  have h1 : (1 : ℂ) - (w.re : ℂ) = ((1 - w.re : ℝ) : ℂ) := by push_cast; ring
  rw [h1, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - w.re), abs_of_nonpos hre] at h
  linarith

/-- **The symmetric Rouché condition.** If the triangle inequality `‖a - b‖ ≤ ‖a‖ + ‖b‖` is
strict, then `b / a` lies in the slit plane: dividing by `‖a‖ > 0` gives the hypothesis of
`TauCeti.mem_slitPlane_of_norm_one_sub_lt_one_add`. -/
theorem div_mem_slitPlane_of_norm_sub_lt_add {a b : ℂ} (h : ‖a - b‖ < ‖a‖ + ‖b‖) :
    b / a ∈ slitPlane := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp at h
  have hpos : (0 : ℝ) < ‖a‖ := norm_pos_iff.2 ha
  refine mem_slitPlane_of_norm_one_sub_lt_one_add ?_
  have e : (1 : ℂ) - b / a = (a - b) / a := by field_simp
  rw [e, norm_div, norm_div, div_lt_iff₀ hpos]
  have e2 : (1 + ‖b‖ / ‖a‖) * ‖a‖ = ‖a‖ + ‖b‖ := by
    field_simp
  rw [e2]
  exact h

/-- The ratio of two members of an open half-plane through the origin lies in the slit
plane. The half-plane with normal direction `a` is `{z | 0 < (conj a * z).re}`; degenerate
`a` admits no members, so no nonvanishing hypothesis is needed. -/
theorem div_mem_slitPlane_of_re_conj_mul_pos {a z₁ z₂ : ℂ}
    (h₁ : 0 < ((starRingEnd ℂ) a * z₁).re) (h₂ : 0 < ((starRingEnd ℂ) a * z₂).re) :
    z₂ / z₁ ∈ slitPlane := by
  have hz₁ : z₁ ≠ 0 := by rintro rfl; simp at h₁
  by_contra hmem
  rw [mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hmem
  obtain ⟨hre, him⟩ := hmem
  have hkey : (starRingEnd ℂ) a * z₂ = z₂ / z₁ * ((starRingEnd ℂ) a * z₁) := by field_simp
  rw [hkey, mul_re, him, zero_mul, sub_zero] at h₂
  nlinarith

/-- A complex number at distance less than `1` from `1` lies in the open right half-plane. -/
theorem re_pos_of_norm_sub_one_lt_one {q : ℂ} (hq : ‖q - 1‖ < 1) : 0 < q.re := by
  have h := Complex.re_le_norm (1 - q)
  rw [norm_sub_rev, Complex.sub_re, Complex.one_re] at h
  linarith

/-- When `z` is strictly farther from `z₀` than `0` is, `1 - z₀ / z` lies in the open right
half-plane. -/
theorem one_sub_div_re_pos {z z₀ : ℂ} (h : ‖z₀‖ < ‖z - z₀‖) :
    0 < (1 - z₀ / z).re := by
  have hzz₀_pos : 0 < ‖z - z₀‖ := (norm_nonneg z₀).trans_lt h
  have hzz₀ : z - z₀ ≠ 0 := norm_pos_iff.mp hzz₀_pos
  have hz : z ≠ 0 := fun h0 => h.ne (by simp [h0])
  have hinv_re : 0 < ((1 - z₀ / z)⁻¹).re := by
    have hinv : (1 - z₀ / z)⁻¹ = 1 + z₀ / (z - z₀) := by field_simp; ring
    rw [hinv]
    exact re_pos_of_norm_sub_one_lt_one <| by
      rwa [add_sub_cancel_left, norm_div, div_lt_one hzz₀_pos]
  exact Complex.inv_re_pos.mp hinv_re

/-- Two points in the right half-plane have their ratio in the slit plane. -/
theorem div_mem_slitPlane_of_re_pos {z₁ z₂ : ℂ} (h₁ : 0 < z₁.re) (h₂ : 0 < z₂.re) :
    z₂ / z₁ ∈ slitPlane :=
  div_mem_slitPlane_of_re_conj_mul_pos (a := 1) (by simpa) (by simpa)

/-- The product of a point in the open right half-plane and a nonzero point in the closed right
half-plane lies in the slit plane. -/
theorem mul_mem_slitPlane_of_re_pos_of_re_nonneg {z₁ z₂ : ℂ} (h₁ : 0 < z₁.re) (h₂ : 0 ≤ z₂.re)
    (h₀ : z₂ ≠ 0) : z₁ * z₂ ∈ slitPlane := by
  by_contra h
  rw [mem_slitPlane_iff, not_or, not_lt, not_ne_iff, mul_re, mul_im] at h
  have hn : 0 < z₁.re * normSq z₂ := mul_pos h₁ (normSq_pos.2 h₀)
  rw [normSq_apply] at hn
  refine hn.not_ge ?_
  -- `Re z₁ |z₂|² = Re z₂ Re (z₁ z₂) + Im z₂ Im (z₁ z₂)`
  linear_combination mul_nonpos_of_nonneg_of_nonpos h₂ h.1 + z₂.im * h.2

/-- The product of two points in the open right half-plane lies in the slit plane. -/
theorem mul_mem_slitPlane_of_re_pos {z₁ z₂ : ℂ} (h₁ : 0 < z₁.re) (h₂ : 0 < z₂.re) :
    z₁ * z₂ ∈ slitPlane :=
  mul_mem_slitPlane_of_re_pos_of_re_nonneg h₁ h₂.le (ne_zero_of_re_pos h₂)

/-- For `Re c > 0` and `Re a ≠ 0`, the point `c (t + ia)` lies in the slit plane for every real
`t ≥ Im a`. -/
theorem mul_ofReal_add_mul_I_mem_slitPlane {a c : ℂ} (hc : 0 < c.re) (ha : a.re ≠ 0) {t : ℝ}
    (ht : a.im ≤ t) : c * (t + a * I) ∈ slitPlane :=
  mul_mem_slitPlane_of_re_pos_of_re_nonneg hc (by simpa using ht)
    fun h ↦ ha (by simpa using congrArg im h)

/-- For `Re c > 0` and `Re a ≠ 0`, the point `c (t − ia)` lies in the slit plane for every real
`t ≥ −Im a`. -/
theorem mul_ofReal_sub_mul_I_mem_slitPlane {a c : ℂ} (hc : 0 < c.re) (ha : a.re ≠ 0) {t : ℝ}
    (ht : -a.im ≤ t) : c * (t - a * I) ∈ slitPlane := by
  simpa [sub_eq_add_neg] using
    mul_ofReal_add_mul_I_mem_slitPlane (a := -a) hc (by simpa using ha) (by simpa using ht)

open scoped ComplexOrder in
/-- `1 - z⁻¹` lies in the slit plane if and only if `z` does not lie on the real half-open
interval `(0, 1]`. -/
theorem one_sub_inv_mem_slitPlane_iff {z : ℂ} :
    1 - z⁻¹ ∈ slitPlane ↔ z ∉ Complex.ofReal '' Set.Ioc 0 1 := by
  rw [mem_slitPlane_iff_not_le_zero]
  refine not_congr ⟨fun h => ?_, ?_⟩
  · have hre : (1 - z⁻¹).re ≤ 0 := Complex.le_def.mp h |>.1
    have him : (1 - z⁻¹).im = 0 := Complex.le_def.mp h |>.2
    have hzinv_re : 1 ≤ (z⁻¹).re := by simpa using hre
    have hzinv_im : (z⁻¹).im = 0 := by simpa using him
    have hzinv : z⁻¹ = ((z⁻¹).re : ℂ) := Complex.ext rfl hzinv_im
    have hz : z = (((z⁻¹).re⁻¹ : ℝ) : ℂ) := by conv_lhs => rw [← inv_inv z, hzinv, ← ofReal_inv]
    exact ⟨(z⁻¹).re⁻¹, ⟨inv_pos.mpr (by linarith), inv_le_one_of_one_le₀ hzinv_re⟩, hz.symm⟩
  · rintro ⟨t, ht, rfl⟩
    refine Complex.le_def.mpr ⟨?_, ?_⟩
    · simpa using (one_le_inv₀ ht.1).mpr ht.2
    · simp

/-- For `t ∈ [0, 1]`, `‖z₀ - (t : ℂ)‖ ≤ max ‖z₀‖ ‖z₀ - 1‖`. -/
theorem norm_sub_ofReal_le_max_of_mem_Icc (z₀ : ℂ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖z₀ - (t : ℂ)‖ ≤ max ‖z₀‖ ‖z₀ - 1‖ := by
  have hline : z₀ - (t : ℂ) = AffineMap.lineMap z₀ (z₀ - 1) t := by
    simp [AffineMap.lineMap_apply_module]; ring
  exact convexOn_univ_norm.le_max_of_mem_segment trivial trivial
    (hline ▸ lineMap_mem_segment ℝ z₀ (z₀ - 1) ht)

/-- Under the exterior condition `max ‖z₀‖ ‖z₀ - 1‖ < ‖z - z₀‖`, the inverse argument `z⁻¹`
stays off the branch cut `[1, ∞)`, i.e., `1 - z⁻¹ ∈ Complex.slitPlane`. -/
theorem one_sub_inv_mem_slitPlane {z z₀ : ℂ} (h : max ‖z₀‖ ‖z₀ - 1‖ < ‖z - z₀‖) :
    1 - z⁻¹ ∈ slitPlane := by
  refine one_sub_inv_mem_slitPlane_iff.mpr ?_
  rintro ⟨t, ht, rfl⟩
  exact h.not_ge <| by
    rw [norm_sub_rev]
    exact norm_sub_ofReal_le_max_of_mem_Icc z₀ (Set.Ioc_subset_Icc_self ht)

/-- Two points in the left half-plane have their ratio in the slit plane. -/
theorem div_mem_slitPlane_of_re_neg {z₁ z₂ : ℂ} (h₁ : z₁.re < 0) (h₂ : z₂.re < 0) :
    z₂ / z₁ ∈ slitPlane :=
  div_mem_slitPlane_of_re_conj_mul_pos (a := -1)
    (by simpa using neg_pos.mpr h₁) (by simpa using neg_pos.mpr h₂)

/-- Two points in the upper half-plane have their ratio in the slit plane. -/
theorem div_mem_slitPlane_of_im_pos {z₁ z₂ : ℂ} (h₁ : 0 < z₁.im) (h₂ : 0 < z₂.im) :
    z₂ / z₁ ∈ slitPlane :=
  div_mem_slitPlane_of_re_conj_mul_pos (a := Complex.I)
    (by simpa [Complex.mul_re]) (by simpa [Complex.mul_re])

/-- Two points in the lower half-plane have their ratio in the slit plane. -/
theorem div_mem_slitPlane_of_im_neg {z₁ z₂ : ℂ} (h₁ : z₁.im < 0) (h₂ : z₂.im < 0) :
    z₂ / z₁ ∈ slitPlane :=
  div_mem_slitPlane_of_re_conj_mul_pos (a := -Complex.I)
    (by simpa [Complex.mul_re] using neg_pos.mpr h₁)
    (by simpa [Complex.mul_re] using neg_pos.mpr h₂)

/-- Multiplication by a positive real preserves membership in the slit plane. -/
theorem ofReal_mul_mem_slitPlane {c : ℝ} (hc : 0 < c) {z : ℂ}
    (hz : z ∈ slitPlane) : (c : ℂ) * z ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hz ⊢
  rcases hz with h_re | h_im
  · exact Or.inl <| by simpa using mul_pos hc h_re
  · exact Or.inr <| by simpa using mul_ne_zero hc.ne' h_im

/-- If `c` is not real, then `1 + t c` lies in the slit plane for every real `t`. -/
theorem one_add_ofReal_mul_mem_slitPlane {c : ℂ} (hc : c.im ≠ 0) (t : ℝ) :
    1 + t * c ∈ slitPlane := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · exact mem_slitPlane_iff.2 (Or.inr (by simpa [ht] using hc))

/-- Division by a positive real preserves membership in the slit plane. -/
theorem div_ofReal_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) {c : ℝ} (hc : 0 < c) :
    z / (c : ℂ) ∈ slitPlane := by
  rw [div_eq_mul_inv, ← ofReal_inv, mul_comm]
  exact ofReal_mul_mem_slitPlane (inv_pos.mpr hc) hz

/-- Dividing a positive real number by a point of the slit plane lands in the slit plane. -/
theorem ofReal_div_mem_slitPlane {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : w ∈ slitPlane) :
    (t : ℂ) / w ∈ slitPlane := by
  have hn : 0 < normSq w := normSq_pos.mpr (slitPlane_ne_zero hw)
  rw [mem_slitPlane_iff] at hw ⊢
  rw [div_re, div_im]
  simp only [ofReal_re, ofReal_im, zero_mul, zero_div, add_zero, zero_sub, ne_eq, neg_eq_zero]
  refine hw.imp (fun h ↦ by positivity) (fun h ↦ ?_)
  exact div_ne_zero (mul_ne_zero ht.ne' h) hn.ne'

/-- Translating a point of the slit plane by a nonnegative real number keeps it in the slit
plane. -/
theorem ofReal_add_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) {t : ℝ} (ht : 0 ≤ t) :
    (t : ℂ) + z ∈ slitPlane := by
  refine (mem_slitPlane_iff.mp hz).imp (fun h ↦ ?_) (fun h ↦ by simpa using h)
  rw [add_re, ofReal_re]
  positivity

/-- Translating a point of the slit plane on the right by a nonnegative real number keeps it in the
slit plane. -/
theorem add_ofReal_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) {t : ℝ} (ht : 0 ≤ t) :
    z + (t : ℂ) ∈ slitPlane := by
  simpa only [add_comm] using ofReal_add_mem_slitPlane hz ht

/-- Moving a point of the slit plane vertically away from the real axis, by `s * I` with
`0 ≤ s * z.im`, keeps it in the slit plane. For real `z` the shift may go either way. -/
theorem add_ofReal_mul_I_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) {s : ℝ}
    (hs : 0 ≤ s * z.im) : z + (s : ℂ) * I ∈ slitPlane := by
  refine (mem_slitPlane_iff.mp hz).imp (fun h ↦ by simpa using h) fun h h0 ↦ ?_
  have h1 : z.im + s = 0 := by simpa using h0
  rw [eq_neg_of_add_eq_zero_right h1] at hs
  linarith [mul_self_pos.2 h]

/-- Every nonnegative-integer shift `n + z` lies in the slit plane if and only if `z` itself lies
in the slit plane. -/
theorem forall_natCast_add_mem_slitPlane_iff {z : ℂ} :
    (∀ n : ℕ, (n : ℂ) + z ∈ slitPlane) ↔ z ∈ slitPlane :=
  ⟨fun h => by simpa using h 0, fun hz n => by
    simpa only [Complex.ofReal_natCast] using ofReal_add_mem_slitPlane hz (Nat.cast_nonneg n)⟩

/-- Translating a point of `slitPlane ∪ {0}` by a positive real number lands in the slit
plane. -/
theorem ofReal_add_mem_slitPlane_of_mem_union {z : ℂ} (hz : z ∈ slitPlane ∪ {0}) {t : ℝ}
    (ht : 0 < t) : (t : ℂ) + z ∈ slitPlane := by
  rcases hz with hz | rfl
  · exact ofReal_add_mem_slitPlane hz ht.le
  · simpa using ht

/-- For `c > 0` and `t ≥ 0`, `c + t / w` lies in the slit plane whenever `w` does. -/
theorem ofReal_add_ofReal_div_mem_slitPlane {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) {w : ℂ}
    (hw : w ∈ slitPlane) : (c : ℂ) + t / w ∈ slitPlane := by
  refine ofReal_add_mem_slitPlane_of_mem_union ?_ hc
  rcases ht.eq_or_lt with rfl | ht
  · simp
  · exact Or.inl (ofReal_div_mem_slitPlane ht hw)

/-- A nonnegative real number lies in `slitPlane ∪ {0}`. -/
theorem ofReal_mem_slitPlane_union_zero {x : ℝ} (hx : 0 ≤ x) : (x : ℂ) ∈ slitPlane ∪ {0} := by
  rcases hx.eq_or_lt with rfl | h
  · exact Or.inr (by simp)
  · exact Or.inl (ofReal_mem_slitPlane.mpr h)

open scoped ComplexOrder in
/-- A complex number lies in `slitPlane ∪ {0}` iff it does not lie on the open negative real
half-axis: `0 ≤ z.re ∨ z.im ≠ 0`. This is the domain hypothesis of
`Complex.continuousAt_cpow_const_of_re_pos`. -/
theorem mem_slitPlane_union_zero_iff {z : ℂ} :
    z ∈ slitPlane ∪ {0} ↔ 0 ≤ z.re ∨ z.im ≠ 0 := by
  rw [← Complex.not_lt_zero_iff, Set.mem_union, Complex.mem_slitPlane_iff_not_le_zero,
    Set.mem_singleton_iff, lt_iff_le_and_ne]
  tauto

/-- Every nonzero point in the closed right half-plane lies in the slit plane. -/
theorem mem_slitPlane_of_re_nonneg_of_ne_zero {z : ℂ} (hz : 0 ≤ z.re) (hz₀ : z ≠ 0) :
    z ∈ slitPlane :=
  (mem_slitPlane_union_zero_iff.mpr (Or.inl hz)).resolve_right (mt Set.mem_singleton_iff.mp hz₀)

/-- A point of the slit plane is never a nonpositive integer. -/
theorem ne_neg_natCast_of_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) (n : ℕ) :
    z ≠ -(n : ℂ) := by
  refine ne_of_mem_of_not_mem hz ?_
  rw [← ofReal_natCast, neg_ofReal_mem_slitPlane]
  exact (Nat.cast_nonneg n).not_gt

/-- For `c ∈ slitPlane` and `n : ℕ`, `(n : ℂ) + c ≠ 0`. -/
theorem natCast_add_ne_zero_of_mem_slitPlane {c : ℂ} (hc : c ∈ slitPlane) (n : ℕ) :
    (n : ℂ) + c ≠ 0 :=
  slitPlane_ne_zero (forall_natCast_add_mem_slitPlane_iff.mpr hc n)

/-- On a small ball around a point of the slit plane, the distance from `w` to the point `-x`
of the closed negative half-axis is bounded below by a fixed multiple of `1 + x`. -/
theorem exists_pos_forall_mem_ball_mul_one_add_le_norm_add {z : ℂ} (hz : z ∈ slitPlane) :
    ∃ c > 0, ∀ w ∈ Metric.ball z c, ∀ x : ℝ≥0, c * (1 + (x : ℝ)) ≤ ‖w + ((x : ℝ) : ℂ)‖ := by
  -- First a bound at `z` itself, then halve the constant to absorb the displacement `w - z`.
  obtain ⟨c, hc, hzc⟩ : ∃ c > 0, ∀ x : ℝ, 0 ≤ x → c * (1 + x) ≤ ‖z + (x : ℂ)‖ := by
    have hre (x : ℝ) : z.re + x ≤ ‖z + (x : ℂ)‖ := by
      simpa using Complex.re_le_norm (z + (x : ℂ))
    rcases mem_slitPlane_iff.mp hz with hpos | him
    · refine ⟨min z.re 1, lt_min hpos one_pos, fun x hx => (hre x).trans' ?_⟩
      nlinarith [min_le_left z.re 1, min_le_right z.re 1,
        mul_nonneg (sub_nonneg.2 (min_le_right z.re 1)) hx]
    · have _ : 0 < |z.im| := abs_pos.mpr him
      have hu : 0 ≤ |z.re| := abs_nonneg _
      refine ⟨min (|z.im| / (2 * |z.re| + 2)) (1 / 4), lt_min (by positivity) (by norm_num),
        fun x hx => ?_⟩
      rcases le_or_gt x (2 * |z.re| + 1) with hxu | hxu
      · have him_le : |z.im| ≤ ‖z + (x : ℂ)‖ := by
          simpa using Complex.abs_im_le_norm (z + (x : ℂ))
        calc min (|z.im| / (2 * |z.re| + 2)) (1 / 4) * (1 + x)
            ≤ |z.im| / (2 * |z.re| + 2) * (2 * |z.re| + 2) :=
              mul_le_mul (min_le_left _ _) (by linarith) (by linarith) (by positivity)
          _ = |z.im| := div_mul_cancel₀ _ (by positivity)
          _ ≤ ‖z + (x : ℂ)‖ := him_le
      · refine (hre x).trans' ?_
        nlinarith [min_le_right (|z.im| / (2 * |z.re| + 2)) (1 / 4), neg_abs_le z.re,
          lt_min_iff.mp (lt_min (by positivity : (0 : ℝ) < |z.im| / (2 * |z.re| + 2))
            (by norm_num : (0 : ℝ) < 1 / 4))]
  refine ⟨c / 2, half_pos hc, fun w hw x => ?_⟩
  have hwz : ‖z - w‖ < c / 2 := by rwa [← dist_eq_norm, dist_comm]
  have htri : ‖z + ((x : ℝ) : ℂ)‖ ≤ ‖w + ((x : ℝ) : ℂ)‖ + ‖z - w‖ := by
    convert norm_add_le (w + ((x : ℝ) : ℂ)) (z - w) using 2
    ring
  nlinarith [hzc x x.coe_nonneg, x.coe_nonneg]

/-- For `x ∈ slitPlane`, `‖t + x‖` grows at least linearly: `c (1 + t) ≤ ‖t + x‖` for `t ≥ 0`. -/
theorem exists_pos_mul_one_add_le_norm_ofReal_add {x : ℂ} (hx : x ∈ slitPlane) :
    ∃ c, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → c * (1 + t) ≤ ‖(t : ℂ) + x‖ := by
  obtain ⟨c, hc, h⟩ := exists_pos_forall_mem_ball_mul_one_add_le_norm_add hx
  refine ⟨c, hc, fun t ht => ?_⟩
  rw [add_comm (t : ℂ)]
  exact h x (Metric.mem_ball_self hc) ⟨t, ht⟩

/-- On a compact subset of the slit plane, `‖z + t‖` is uniformly bounded below by a positive
multiple of `1 + t` for all `t ≥ 0`. -/
theorem exists_pos_forall_mem_mul_one_add_le_norm_add_of_isCompact {K : Set ℂ}
    (hK : IsCompact K) (hsub : K ⊆ slitPlane) :
    ∃ c > 0, ∀ z ∈ K, ∀ t : ℝ, 0 ≤ t → c * (1 + t) ≤ ‖z + (t : ℂ)‖ := by
  choose r hr_pos hr using fun z : K ↦
    exists_pos_forall_mem_ball_mul_one_add_le_norm_add (hsub z.property)
  have hcov : K ⊆ ⋃ z : K, Metric.ball (z : ℂ) (r z) := fun z hz ↦
    Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hr_pos ⟨z, hz⟩)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun z : K ↦ Metric.ball (z : ℂ) (r z))
    (fun _ ↦ Metric.isOpen_ball) hcov
  rcases s.eq_empty_or_nonempty with rfl | hne
  · refine ⟨1, one_pos, fun z hz ↦ ?_⟩
    exact False.elim (by simpa using hs hz)
  · refine ⟨s.inf' hne r, (Finset.lt_inf'_iff hne).mpr fun z _ ↦ hr_pos z, fun z hz t ht ↦ ?_⟩
    obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.mp (hs hz)
    exact (mul_le_mul_of_nonneg_right (s.inf'_le r hw) (by linarith)).trans (hr w z hzw ⟨t, ht⟩)

/-- For `x ∈ slitPlane ∪ {0}`, the term `x / (t + x) · t` is bounded for `t > 0`. -/
theorem exists_norm_div_ofReal_add_mul_le {x : ℂ} (hx : x ∈ slitPlane ∪ {0}) :
    ∃ C, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ‖x / ((t : ℂ) + x) * t‖ ≤ C := by
  rcases hx with hx | hx
  · obtain ⟨c, hc, h⟩ := exists_pos_mul_one_add_le_norm_ofReal_add hx
    refine ⟨‖x‖ / c, by positivity, fun t ht => ?_⟩
    have hpos : 0 < ‖(t : ℂ) + x‖ := lt_of_lt_of_le (by positivity) (h t ht.le)
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le, div_mul_eq_mul_div,
      div_le_div_iff₀ hpos hc]
    have := h t ht.le
    nlinarith [norm_nonneg x]
  · exact ⟨0, le_rfl, fun t _ => by simp [Set.mem_singleton_iff.mp hx]⟩

/-- For `x ∈ slitPlane ∪ {0}` and any `a : ℂ`, the quotient `a / (t + x)` is continuous in the
real variable `t > 0`. -/
theorem continuousOn_div_ofReal_add {x : ℂ} (hx : x ∈ slitPlane ∪ {0}) (a : ℂ) :
    ContinuousOn (fun t : ℝ => a / ((t : ℂ) + x)) (Set.Ioi 0) := fun _ ht =>
  (continuousAt_const.div (Complex.continuous_ofReal.add continuous_const).continuousAt
    (slitPlane_ne_zero (ofReal_add_mem_slitPlane_of_mem_union hx ht))).continuousWithinAt

/-- For `p ∈ slitPlane`, the reciprocal `(t + p)⁻¹` is `O((1 + t)⁻¹)` uniformly in `t ≥ 0`. -/
theorem exists_norm_inv_ofReal_add_le {p : ℂ} (hp : p ∈ slitPlane) :
    ∃ C, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ‖((t : ℂ) + p)⁻¹‖ ≤ C * (1 + t)⁻¹ := by
  obtain ⟨c, hc, h⟩ := exists_pos_mul_one_add_le_norm_ofReal_add hp
  refine ⟨c⁻¹, inv_pos.mpr hc, fun t ht => ?_⟩
  rw [norm_inv, ← mul_inv]
  exact inv_anti₀ (by positivity) (h t ht)

end TauCeti

namespace Complex

/-- The slit plane is dense in `ℂ`: it contains the points off the real axis. -/
theorem dense_slitPlane : Dense slitPlane :=
  dense_setOf_im_ne_zero.mono fun _ hz ↦ mem_slitPlane_iff.2 (Or.inr hz)

/-- A product `k r` of real numbers lies in the slit plane when it is positive. -/
theorem ofReal_mul_ofReal_mem_slitPlane {k r : ℝ} (hkr : 0 < k * r) :
    (k : ℂ) * r ∈ slitPlane := by
  rw [← ofReal_mul]
  exact ofReal_mem_slitPlane.2 hkr

/-- A point off the slit plane is real. -/
theorem im_eq_zero_of_notMem_slitPlane {z : ℂ} (hz : z ∉ slitPlane) : z.im = 0 :=
  by_contra fun h => hz (mem_slitPlane_iff.mpr (Or.inr h))

/-- Complex conjugation preserves membership in the slit plane. -/
@[simp]
theorem conj_mem_slitPlane {z : ℂ} : (starRingEnd ℂ) z ∈ slitPlane ↔ z ∈ slitPlane := by
  simp [mem_slitPlane_iff]

/-- Inversion `z ↦ z⁻¹` preserves membership in the slit plane. -/
@[simp]
theorem inv_mem_slitPlane_iff {z : ℂ} : z⁻¹ ∈ slitPlane ↔ z ∈ slitPlane := by
  simp only [mem_slitPlane_iff, inv_re, inv_im, neg_div, ne_eq, neg_eq_zero, div_eq_zero_iff,
    normSq_eq_zero]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have hn : 0 < normSq z := normSq_pos.mpr hz
    simp only [hz, or_false, div_pos_iff_of_pos_right hn]

/-- For real `t`, the point `t + ia` lies in the slit plane iff `Im a < t` or `Re a ≠ 0`. -/
theorem ofReal_add_mul_I_mem_slitPlane_iff {a : ℂ} {t : ℝ} :
    t + a * I ∈ slitPlane ↔ a.im < t ∨ a.re ≠ 0 := by
  simp [mem_slitPlane_iff]

/-- For real `t`, the point `t − ia` lies in the slit plane iff `−Im a < t` or `Re a ≠ 0`. -/
theorem ofReal_sub_mul_I_mem_slitPlane_iff {a : ℂ} {t : ℝ} :
    t - a * I ∈ slitPlane ↔ -a.im < t ∨ a.re ≠ 0 := by
  simp [mem_slitPlane_iff, neg_lt_iff_pos_add]

/-- For real `t`, the point `−i (t + ia) = a − it` lies in the slit plane iff `0 < Re a` or
`Im a ≠ t`. -/
theorem neg_I_mul_ofReal_add_mul_I_mem_slitPlane_iff {a : ℂ} {t : ℝ} :
    -I * (t + a * I) ∈ slitPlane ↔ 0 < a.re ∨ a.im ≠ t := by
  simp [mem_slitPlane_iff, add_neg_eq_zero]

/-- For real `t`, the point `−i (t − ia) = −a − it` lies in the slit plane iff `Re a < 0` or
`−Im a ≠ t`. -/
theorem neg_I_mul_ofReal_sub_mul_I_mem_slitPlane_iff {a : ℂ} {t : ℝ} :
    -I * (t - a * I) ∈ slitPlane ↔ a.re < 0 ∨ -a.im ≠ t := by
  simp [mem_slitPlane_iff, add_neg_eq_zero]

/-- `a² + t² = (t + ia)(t − ia)` does not vanish when `c (t + ia)` and `c (t − ia)` lie in the slit
plane. -/
theorem sq_add_sq_ne_zero_of_mem_slitPlane {a c t : ℂ} (h₁ : c * (t + a * I) ∈ slitPlane)
    (h₂ : c * (t - a * I) ∈ slitPlane) : a ^ 2 + t ^ 2 ≠ 0 := by
  rw [sq_add_sq_eq_mul]
  exact mul_ne_zero (right_ne_zero_of_mul (slitPlane_ne_zero h₁))
    (right_ne_zero_of_mul (slitPlane_ne_zero h₂))

/-- `1 - z` lies in the slit plane when `-z` does. -/
theorem one_sub_mem_slitPlane_of_neg_mem_slitPlane {z : ℂ} (hz : -z ∈ slitPlane) :
    1 - z ∈ slitPlane := by
  simpa [neg_add_eq_sub] using TauCeti.add_ofReal_mem_slitPlane hz zero_le_one

/-- `1 - z⁻¹` lies in the slit plane when `-z` does. -/
theorem one_sub_inv_mem_slitPlane_of_neg_mem_slitPlane {z : ℂ} (hz : -z ∈ slitPlane) :
    1 - z⁻¹ ∈ slitPlane := by
  rw [TauCeti.one_sub_inv_mem_slitPlane_iff]
  rintro ⟨t, ht, rfl⟩
  rw [← ofReal_neg, ofReal_mem_slitPlane] at hz
  linarith [ht.1]

/-- If `z - 1` lies in the slit plane, so does `1 - z⁻¹`. -/
theorem one_sub_inv_mem_slitPlane_of_sub_one_mem {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    1 - z⁻¹ ∈ slitPlane := by
  rw [TauCeti.one_sub_inv_mem_slitPlane_iff]
  rintro ⟨x, hx, rfl⟩
  rw [← ofReal_one, ← ofReal_sub, ofReal_mem_slitPlane] at hz
  linarith [hx.2]

/-- A complex number lies in the slit plane if and only if no nonnegative real translate
vanishes. -/
theorem mem_slitPlane_iff_add_ofReal_ne_zero {z : ℂ} :
    z ∈ slitPlane ↔ ∀ t : ℝ, 0 ≤ t → z + (t : ℂ) ≠ 0 := by
  refine ⟨fun hz t ht ↦ slitPlane_ne_zero (TauCeti.add_ofReal_mem_slitPlane hz ht),
    fun h ↦ by_contra fun hz ↦ ?_⟩
  have him : z.im = 0 := im_eq_zero_of_notMem_slitPlane hz
  have hre : z.re ≤ 0 := le_of_not_gt fun hp ↦ hz (mem_slitPlane_iff.mpr (Or.inl hp))
  refine h (-z.re) (neg_nonneg.mpr hre) ?_
  apply Complex.ext <;> simp [him]

open scoped ComplexOrder in
/-- A point `z ≠ 1` of the unit circle has `-z` in the slit plane: `-z` is a nonpositive real
number only if `z` is a nonnegative real number of modulus one, that is, `z = 1`. -/
theorem neg_mem_slitPlane_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) :
    -z ∈ slitPlane := by
  rw [mem_slitPlane_iff_not_le_zero, neg_nonpos]
  intro h
  exact hz1 (by rw [eq_coe_norm_of_nonneg h, hz, ofReal_one])

/-- On the closed unit disc away from `1`, the point `1 - z` has positive real part. -/
theorem re_one_sub_pos {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) : 0 < (1 - z).re := by
  rw [sub_re, one_re, sub_pos]
  refine (re_le_norm z).trans hz |>.lt_of_ne fun h ↦ hz1 ?_
  have hnorm : ‖z‖ = 1 := le_antisymm hz (h ▸ re_le_norm z)
  have him : z.im = 0 := abs_re_eq_norm.1 (by rw [h, hnorm, abs_one])
  exact Complex.ext (by simpa using h) (by simpa using him)

/-- Scaling `z` by a real number in `[0, 1]` preserves slit-plane membership of `1 - z`. -/
theorem one_sub_mul_ofReal_mem_slitPlane {z : ℂ} (hz : 1 - z ∈ slitPlane)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) : 1 - z * t ∈ slitPlane := by
  have h := starConvex_one_slitPlane.add_smul_sub_mem hz ht.1 ht.2
  convert h using 1
  simp only [real_smul]
  ring

/-- Reflecting the Euler segment by `t = 1 - u` preserves its slit-plane condition. -/
theorem one_sub_sub_neg_mul_ofReal_mem_slitPlane {z : ℂ} (hz : 1 - z ∈ slitPlane)
    {u : ℝ} (hu : u ∈ Set.Icc 0 1) : (1 - z) - (-z) * (u : ℂ) ∈ slitPlane := by
  have hreflect : (1 - z) - (-z) * (u : ℂ) = 1 - z * ((1 - u : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hreflect]
  exact one_sub_mul_ofReal_mem_slitPlane hz
    ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩

/-- Left-multiplying `z` by a real number in `[0, 1]` preserves slit-plane membership of `1 - z`. -/
theorem one_sub_ofReal_mul_mem_slitPlane {z : ℂ} (hz : 1 - z ∈ slitPlane)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) : 1 - t * z ∈ slitPlane := by
  rw [mul_comm]
  exact one_sub_mul_ofReal_mem_slitPlane hz ht

/-- `1 - z` lies in the open slit plane `Complex.slitPlane` if and only if `z` is off the closed
ray `[1, ∞)`, i.e. `(z.im ≠ 0 ∨ z.re ≤ 1) ∧ z ≠ 1`. -/
theorem one_sub_mem_slitPlane_iff (z : ℂ) :
    1 - z ∈ slitPlane ↔ (z.im ≠ 0 ∨ z.re ≤ 1) ∧ z ≠ 1 := by
  rw [mem_slitPlane_iff]
  constructor
  · rintro (hre | him)
    · rw [sub_re, one_re, sub_pos] at hre
      exact ⟨Or.inr hre.le, fun h ↦ by simp [h] at hre⟩
    · rw [sub_im, one_im, zero_sub, neg_ne_zero] at him
      exact ⟨Or.inl him, fun h ↦ by simp [h] at him⟩
  · rintro ⟨hz, hz1⟩
    rcases hz with him | hre
    · exact Or.inr (by simpa using him)
    · rcases eq_or_lt_of_le hre with hre1 | hre1
      · exact Or.inr (by simpa [ne_eq, Complex.ext_iff, hre1] using hz1)
      · exact Or.inl (by simp [hre1])

/-- On a compact subset `K` of `{z : ℂ | 1 - z ∈ Complex.slitPlane}`, the factors `1 - t * z`
with `t ∈ [0, 1]` stay uniformly away from zero. -/
theorem _root_.IsCompact.exists_le_norm_one_sub_ofReal_mul {K : Set ℂ} (hK : IsCompact K)
    (hKΩ : K ⊆ {z : ℂ | 1 - z ∈ slitPlane}) :
    ∃ δ > 0, ∀ z ∈ K, ∀ t ∈ Set.Icc (0 : ℝ) 1, δ ≤ ‖1 - (t : ℂ) * z‖ := by
  have hpos : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ K, 0 < ‖1 - (p.1 : ℂ) * p.2‖ := fun p hp =>
    norm_pos_iff.2 (slitPlane_ne_zero (one_sub_ofReal_mul_mem_slitPlane (hKΩ hp.2) hp.1))
  obtain ⟨δ, hδ, h⟩ := (isCompact_Icc.prod hK).exists_forall_le' (by fun_prop) hpos
  exact ⟨δ, hδ, fun z hz t ht => h (t, z) ⟨ht, hz⟩⟩

/-- The principal cut plane `{z : ℂ | 1 - z ∈ slitPlane}` contains the open unit disc. -/
theorem one_sub_mem_slitPlane_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ∈ slitPlane := by
  simpa [sub_eq_add_neg] using mem_slitPlane_of_norm_lt_one (z := -z) (by simpa using hz)

/-- The Möbius map `z ↦ z / (z - 1)` preserves the principal cut plane
`{z : ℂ | 1 - z ∈ slitPlane}`. -/
theorem one_sub_div_sub_one_mem_slitPlane {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    1 - z / (z - 1) ∈ slitPlane := by
  have hinv := inv_mem_slitPlane_iff.mpr hz
  rw [← TauCeti.one_add_div_one_sub (slitPlane_ne_zero hz)] at hinv
  simpa only [← sub_neg_eq_add, ← div_neg, neg_sub] using hinv

/-- If `‖x‖ + ‖y‖ < 1`, then `x / (1 - y)` lies in the open unit disc. -/
theorem norm_div_one_sub_lt_one {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    ‖x / (1 - y)‖ < 1 := by
  have hy : 1 - ‖y‖ ≤ ‖1 - y‖ := by simpa using norm_sub_norm_le (1 : ℂ) y
  rw [norm_div, div_lt_one (by linarith [norm_nonneg x])]
  linarith

/-- For `‖z‖ < 1`, `1 + 4z/(1 − z)² = ((1 + z)/(1 − z))²` lies in the slit plane, since
`(1 + z)/(1 − z)` lies in the right half-plane: the map `z ↦ −4z/(1 − z)²` sends the unit disk into
the cut plane `ℂ \ [1, ∞)`. -/
theorem one_sub_neg_four_mul_div_one_sub_sq_mem_slitPlane {z : ℂ} (hz : ‖z‖ < 1) :
    1 - -4 * z / (1 - z) ^ 2 ∈ slitPlane := by
  have hsz : 1 - z ≠ 0 := slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm_lt_one hz)
  have hu : 0 < ((1 + z) / (1 - z)).re := by
    have h2 : z.re * z.re + z.im * z.im < 1 := by
      rw [← normSq_apply, normSq_eq_norm_sq]
      nlinarith [norm_nonneg z]
    rw [div_re, ← add_div]
    refine div_pos ?_ (normSq_pos.2 hsz)
    simp only [add_re, one_re, sub_re, add_im, one_im, sub_im]
    nlinarith
  have h : 1 - -4 * z / (1 - z) ^ 2 = (1 + z) / (1 - z) * ((1 + z) / (1 - z)) := by
    field_simp
    ring
  rw [h]
  exact TauCeti.mul_mem_slitPlane_of_re_pos hu hu

/-- For `‖ζ − 1‖ ≤ 1` and `‖t‖ < 1`, the point `−ζt/(1 − t)` lies in the cut plane
`ℂ \ [1, ∞)`: the map `t ↦ −ζt/(1 − t)` sends the unit disk into the cut plane. -/
theorem one_sub_neg_mul_div_one_sub_mem_slitPlane {ζ t : ℂ} (hζ : ‖ζ - 1‖ ≤ 1)
    (ht : ‖t‖ < 1) : 1 - -ζ * t / (1 - t) ∈ slitPlane := by
  have h1t : 1 - t ≠ 0 := slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm_lt_one ht)
  have h : 1 - -ζ * t / (1 - t) = (1 + (ζ - 1) * t) / (1 - t) := by
    field_simp
    ring
  rw [h]
  refine TauCeti.div_mem_slitPlane_of_re_pos (TauCeti.re_pos_of_norm_sub_one_lt_one
    (by rwa [sub_sub_cancel_left, norm_neg])) (TauCeti.re_pos_of_norm_sub_one_lt_one ?_)
  rw [add_sub_cancel_left, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg t) hζ).trans_lt ht

/-- For `‖z‖ < 1/2`, `1 + 27z/(4(1 − z)³) = p²(p + 3)/4` with `p = (1 + 2z)/(1 − z)` lies in the
slit plane, since `‖p − 2‖ < 2`: the map `z ↦ −27z/(4(1 − z)³)` sends the disk `‖z‖ < 1/2` into
the cut plane `ℂ \ [1, ∞)`. -/
theorem one_sub_neg_twenty_seven_mul_div_mem_slitPlane {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    1 - -27 * z / (4 * (1 - z) ^ 3) ∈ slitPlane := by
  have hsz : 1 - z ≠ 0 := slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm_lt_one (by linarith))
  set p := (1 + 2 * z) / (1 - z)
  have h : 1 - -27 * z / (4 * (1 - z) ^ 3) = p ^ 2 * (p + 3) / ((4 : ℝ) : ℂ) := by
    simp only [p, ofReal_ofNat]
    field_simp
    ring
  -- `‖p − 2‖ < 2`, since `‖4z − 1‖² − 4‖1 − z‖² = 12‖z‖² − 3 < 0`
  have hp : (p.re - 2) * (p.re - 2) + p.im * p.im < 4 := by
    have hp2 : p - 2 = (4 * z - 1) / (1 - z) := by
      simp only [p]
      field_simp
      ring
    have hz2 : z.re * z.re + z.im * z.im < 1 / 4 := by
      rw [← normSq_apply, normSq_eq_norm_sq]
      nlinarith [norm_nonneg z]
    have hn : normSq (4 * z - 1) < 4 * normSq (1 - z) := by
      simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, one_re, one_im, re_ofNat,
        im_ofNat]
      nlinarith
    have h4 : normSq (p - 2) < 4 := by
      rw [hp2, normSq_div, div_lt_iff₀ (normSq_pos.2 hsz)]
      exact hn
    simpa [normSq_apply] using h4
  have hx : 0 < p.re := by nlinarith [mul_self_nonneg p.im]
  have hre : (p ^ 2 * (p + 3)).re =
      p.re * p.re * p.re + 3 * p.re * p.re - 3 * p.re * p.im * p.im - 3 * p.im * p.im := by
    simp only [pow_two, mul_re, mul_im, add_re, add_im, re_ofNat, im_ofNat]
    ring
  have him : (p ^ 2 * (p + 3)).im = p.im * (3 * p.re * p.re - p.im * p.im + 6 * p.re) := by
    simp only [pow_two, mul_re, mul_im, add_re, add_im, re_ofNat, im_ofNat]
    ring
  rw [h]
  refine TauCeti.div_ofReal_mem_slitPlane ?_ (by norm_num)
  rw [mem_slitPlane_iff, hre, him]
  by_cases hy : p.im = 0
  · left
    rw [hy]
    simp only [mul_zero, sub_zero]
    positivity
  · right
    refine mul_ne_zero hy fun h3 => ?_
    nlinarith

/-- The principal cut plane `{z : ℂ | 1 - z ∈ slitPlane}` is open. -/
theorem isOpen_setOf_one_sub_mem_slitPlane : IsOpen {z : ℂ | 1 - z ∈ slitPlane} :=
  isOpen_slitPlane.preimage (continuous_const.sub continuous_id)

/-- The set where both `z` and `1 - z` lie in the slit plane is open. -/
theorem isOpen_slitPlane_inter_setOf_one_sub_mem_slitPlane :
    IsOpen (slitPlane ∩ {z : ℂ | 1 - z ∈ slitPlane}) :=
  isOpen_slitPlane.inter isOpen_setOf_one_sub_mem_slitPlane

open scoped ComplexOrder in
/-- The principal cut plane `{w : ℂ | 1 - w ∈ slitPlane}` is star-convex about every `z < 1` in
the complex partial order. -/
theorem starConvex_setOf_one_sub_mem_slitPlane {z : ℂ} (hz : z < 1) :
    StarConvex ℝ z {w : ℂ | 1 - w ∈ slitPlane} := by
  have heq : (Set.Ici (1 : ℂ))ᶜ = {w : ℂ | 1 - w ∈ slitPlane} := by
    ext w
    simp [Complex.mem_slitPlane_iff_not_le_zero]
  exact heq ▸ starConvex_compl_Ici hz

/-- The principal cut plane `{w : ℂ | 1 - w ∈ slitPlane}` is star-convex about every real number
`x < 1`. -/
theorem starConvex_ofReal_setOf_one_sub_mem_slitPlane {x : ℝ} (hx : x < 1) :
    StarConvex ℝ (x : ℂ) {w : ℂ | 1 - w ∈ slitPlane} := by
  open scoped ComplexOrder in
  exact starConvex_setOf_one_sub_mem_slitPlane (by exact_mod_cast hx)

/-- The principal cut plane `{w : ℂ | 1 - w ∈ slitPlane}` is star-convex about `0`. -/
theorem starConvex_zero_setOf_one_sub_mem_slitPlane :
    StarConvex ℝ (0 : ℂ) {w : ℂ | 1 - w ∈ slitPlane} := by
  open scoped ComplexOrder in
  exact starConvex_setOf_one_sub_mem_slitPlane one_pos

/-- The principal cut plane `{z : ℂ | 1 - z ∈ slitPlane}` is preconnected. -/
theorem isPreconnected_setOf_one_sub_mem_slitPlane :
    IsPreconnected {z : ℂ | 1 - z ∈ slitPlane} :=
  (starConvex_zero_setOf_one_sub_mem_slitPlane.isPathConnected (by simp)).isConnected.isPreconnected

open Filter Topology in
/-- The map `z ↦ 1 - z` sends the neighbourhood of `1` in the cut plane `1 - z ∈ slitPlane` to the
neighbourhood of `0` in the slit plane. -/
theorem tendsto_one_sub_nhdsWithin_setOf_one_sub_mem_slitPlane :
    Tendsto (fun z : ℂ => 1 - z) (𝓝[{z | 1 - z ∈ slitPlane}] 1) (𝓝[slitPlane] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, self_mem_nhdsWithin⟩
  have h₁ : Tendsto (fun z : ℂ => 1 - z) (𝓝 1) (𝓝 (1 - 1)) := (continuous_sub_left 1).tendsto 1
  rw [sub_self] at h₁
  exact h₁.mono_left nhdsWithin_le_nhds

open Filter Topology in
/-- The real limit `x → 1⁻` takes place in the cut plane `1 - z ∈ slitPlane`. -/
theorem tendsto_ofReal_nhdsLT_one_nhdsWithin_setOf_one_sub_mem_slitPlane :
    Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[<] 1) (𝓝[{z | 1 - z ∈ slitPlane}] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · simpa using (continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rw [← ofReal_one, ← ofReal_sub, ofReal_mem_slitPlane]
    exact sub_pos.mpr (Set.mem_Iio.mp hx)

open Filter Topology in
/-- As `x → 1⁺` along the real axis, `x → 1` in `ℂ` with `x - 1` in the slit plane. -/
theorem tendsto_ofReal_nhdsGT_one_nhdsWithin_setOf_sub_one_mem_slitPlane :
    Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝[{z | z - 1 ∈ slitPlane}] 1) := by
  refine (continuous_ofReal.tendsto' 1 1 ofReal_one).inf (tendsto_principal_principal.2 ?_)
  exact fun x hx => by simpa [← ofReal_one, ← ofReal_sub] using hx

/-- The plane minus `0` and the ray `[1, ∞)`, `{z | z ≠ 0 ∧ 1 - z ∈ slitPlane}`, is
path-connected: removing the point `0` from the open preconnected principal cut plane
`{z | 1 - z ∈ slitPlane}` leaves it preconnected. -/
theorem isPathConnected_setOf_ne_zero_and_one_sub_mem_slitPlane :
    IsPathConnected {z : ℂ | z ≠ 0 ∧ 1 - z ∈ slitPlane} := by
  have heq : {z : ℂ | 1 - z ∈ slitPlane} \ {0} = {z : ℂ | z ≠ 0 ∧ 1 - z ∈ slitPlane} := by
    ext z
    simp [and_comm]
  rw [← heq, ← (isOpen_setOf_one_sub_mem_slitPlane.sdiff
    isClosed_singleton).isConnected_iff_isPathConnected]
  refine ⟨⟨1 / 2, by norm_num [mem_slitPlane_iff], by norm_num⟩, ?_⟩
  exact isPreconnected_setOf_one_sub_mem_slitPlane.sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank
    one_lt_rank_real_complex isOpen_setOf_one_sub_mem_slitPlane
    (isClosed_singleton.preimage continuous_subtypeVal)
    ((Set.subsingleton_singleton.preimage Subtype.val_injective).isDiscrete)

/-- The slit disk `slitPlane ∩ Metric.ball 0 r` is preconnected: it is star-convex about `r / 2`. -/
theorem isPreconnected_slitPlane_inter_ball (r : ℝ) :
    IsPreconnected (slitPlane ∩ Metric.ball (0 : ℂ) r) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [Metric.ball_eq_empty.mpr hr, Set.inter_empty]
    exact isPreconnected_empty
  have hx : ((r / 2 : ℝ) : ℂ) ∈ slitPlane ∩ Metric.ball 0 r :=
    ⟨ofReal_mem_slitPlane.mpr (by positivity), by
      rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (by positivity)]; linarith⟩
  exact (((starConvex_ofReal_slitPlane (by positivity)).inter
    ((convex_ball 0 r).starConvex hx.2)).isPathConnected hx).isConnected.isPreconnected

/-- Identity theorem on the principal cut plane: two functions analytic on
`{w : ℂ | 1 - w ∈ slitPlane}` that agree on the open unit disc agree on the whole cut plane. -/
theorem eqOn_setOf_one_sub_mem_slitPlane_of_eqOn_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f g : ℂ → E}
    (hf : AnalyticOnNhd ℂ f {w | 1 - w ∈ slitPlane})
    (hg : AnalyticOnNhd ℂ g {w | 1 - w ∈ slitPlane})
    (h : Set.EqOn f g (Metric.ball 0 1)) : Set.EqOn f g {w | 1 - w ∈ slitPlane} :=
  hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_setOf_one_sub_mem_slitPlane (by simp)
    (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos)) h)

/-- The plane cut along both `(-∞, 0]` and `[1, ∞)` is star-convex about `1/2`, hence
preconnected. -/
theorem isPreconnected_slitPlane_inter_setOf_one_sub_mem_slitPlane :
    IsPreconnected (slitPlane ∩ {z : ℂ | 1 - z ∈ slitPlane}) :=
  ((starConvex_ofReal_slitPlane one_half_pos).inter
    (starConvex_ofReal_setOf_one_sub_mem_slitPlane one_half_lt_one)).isPathConnected
      ⟨by norm_num [mem_slitPlane_iff], by norm_num [mem_slitPlane_iff]⟩
    |>.isConnected.isPreconnected

open scoped Topology

/-- The argument `(1 - z) / 2` of the hypergeometric function in the Ferrers function of the first
kind and in `P^μ_ν(z)` lies in its cut plane exactly when `1 + z` lies in the slit plane. -/
@[simp] theorem one_sub_one_sub_div_two_mem_slitPlane_iff {z : ℂ} :
    1 - (1 - z) / 2 ∈ slitPlane ↔ 1 + z ∈ slitPlane := by
  rw [show 1 - (1 - z) / 2 = (1 + z) / 2 by ring]
  simp [mem_slitPlane_iff]

open Filter in
/-- The points of the ray `[1, ∞)` are not isolated in it. -/
theorem frequently_one_sub_notMem_slitPlane {z : ℂ} (hz : 1 - z ∉ slitPlane) :
    ∃ᶠ y in 𝓝[≠] z, 1 - y ∉ slitPlane := by
  have hlim : Tendsto (fun t : ℝ ↦ z + t) (𝓝[>] 0) (𝓝[≠] z) := by
    simpa [real_smul] using
      TauCeti.tendsto_add_smul_nhdsGT_nhdsNE (R := ℝ) (c := z) (w := 1) (by simp)
  refine hlim.frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) h
  exact hz (by simpa [← sub_sub] using TauCeti.add_ofReal_mem_slitPlane h ht.le)

/-- Every nonreal point lies in the plane cut along both real rays. -/
theorem mem_slitPlane_and_one_sub_mem_slitPlane_of_im_ne_zero {v : ℂ} (hv : v.im ≠ 0) :
    v ∈ slitPlane ∧ 1 - v ∈ slitPlane := by
  simp [mem_slitPlane_iff, hv]

/-- Membership in the intersection of the unit disks about `0` and `1`. -/
theorem mem_ball_zero_inter_ball_one_iff {z : ℂ} :
    z ∈ Metric.ball 0 1 ∩ Metric.ball 1 1 ↔ ‖z‖ < 1 ∧ ‖1 - z‖ < 1 := by
  rw [Set.mem_inter_iff, mem_ball_zero_iff, Metric.mem_ball', dist_eq_norm]

/-- Near `1`, intersecting the unit disk about `0` with the one about `1` has no effect. -/
theorem nhdsWithin_ball_zero_inter_ball_one :
    𝓝[Metric.ball 0 1 ∩ Metric.ball 1 1] (1 : ℂ) = 𝓝[Metric.ball 0 1] 1 :=
  nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ one_pos))

/-- The two open unit disks about `0` and `1` overlap arbitrarily close to `1`. -/
theorem nhdsWithin_ball_zero_inter_ball_one_neBot :
    (𝓝[Metric.ball 0 1 ∩ Metric.ball 1 1] (1 : ℂ)).NeBot := by
  rw [nhdsWithin_ball_zero_inter_ball_one, ← mem_closure_iff_nhdsWithin_neBot,
    closure_ball _ one_ne_zero]
  simp

/-- Two functions analytic on the plane cut along `(-∞, 0]` and `[1, ∞)` agree there if they
agree on the intersection of the open unit disks centered at `0` and `1`. -/
theorem eqOn_slitPlane_inter_setOf_one_sub_mem_slitPlane_of_eqOn_ball_inter_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E}
    (hf : AnalyticOnNhd ℂ f (slitPlane ∩ {w | 1 - w ∈ slitPlane}))
    (hg : AnalyticOnNhd ℂ g (slitPlane ∩ {w | 1 - w ∈ slitPlane}))
    (h : Set.EqOn f g (Metric.ball 0 1 ∩ Metric.ball 1 1)) :
    Set.EqOn f g (slitPlane ∩ {w | 1 - w ∈ slitPlane}) := by
  have h₀ : (1 / 2 : ℂ) ∈ Metric.ball 0 1 ∩ Metric.ball 1 1 := by norm_num [dist_eq_norm]
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg
    isPreconnected_slitPlane_inter_setOf_one_sub_mem_slitPlane (z₀ := 1 / 2)
    ⟨by norm_num [mem_slitPlane_iff], by norm_num [mem_slitPlane_iff]⟩
    (Filter.eventually_of_mem ((Metric.isOpen_ball.inter Metric.isOpen_ball).mem_nhds h₀) h)

/-- The pullback `{z : ℂ | 1 - z ^ m ∈ slitPlane}` is open for every `m : ℕ`. -/
theorem isOpen_setOf_one_sub_pow_mem_slitPlane (m : ℕ) : IsOpen {z : ℂ | 1 - z ^ m ∈ slitPlane} :=
  isOpen_slitPlane.preimage (continuous_const.sub (continuous_pow m))

/-- The pullback `{z : ℂ | 1 - z ^ m ∈ slitPlane}` is star-convex about `0` for every `m : ℕ`. -/
theorem starConvex_zero_setOf_one_sub_pow_mem_slitPlane (m : ℕ) :
    StarConvex ℝ 0 {z : ℂ | 1 - z ^ m ∈ slitPlane} := by
  rw [starConvex_zero_iff]
  intro z hz a ha₀ ha₁
  rw [Set.mem_ofPred, real_smul, mul_pow, ← ofReal_pow, mul_comm ((a ^ m : ℝ) : ℂ)]
  exact one_sub_mul_ofReal_mem_slitPlane hz ⟨pow_nonneg ha₀ m, pow_le_one₀ ha₀ ha₁⟩

/-- For `0 < m`, the pullback `{z : ℂ | 1 - z ^ m ∈ slitPlane}` is connected. -/
theorem isConnected_setOf_one_sub_pow_mem_slitPlane {m : ℕ} (hm : 0 < m) :
    IsConnected {z : ℂ | 1 - z ^ m ∈ slitPlane} := by
  have h0 : (0 : ℂ) ∈ {z : ℂ | 1 - z ^ m ∈ slitPlane} := by
    simp [zero_pow hm.ne', one_mem_slitPlane]
  exact ((starConvex_zero_setOf_one_sub_pow_mem_slitPlane m).isPathConnected h0).isConnected

/-- **Identity theorem on `{z | 1 - z ^ m ∈ slitPlane}`**: two functions analytic there that agree
on the open unit disk agree there. For `m = 2` the set is the doubly cut plane
`ℂ \ ((-∞, -1] ∪ [1, ∞))`; for `m = 0` it is empty. -/
theorem eqOn_setOf_one_sub_pow_mem_slitPlane_of_eqOn_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {m : ℕ} {f g : ℂ → E}
    (hf : AnalyticOnNhd ℂ f {z | 1 - z ^ m ∈ slitPlane})
    (hg : AnalyticOnNhd ℂ g {z | 1 - z ^ m ∈ slitPlane}) (h : Set.EqOn f g (Metric.ball 0 1)) :
    Set.EqOn f g {z | 1 - z ^ m ∈ slitPlane} := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [zero_notMem_slitPlane]
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hf hg
    (isConnected_setOf_one_sub_pow_mem_slitPlane hm).isPreconnected
    (by simp [zero_pow hm.ne', one_mem_slitPlane])
    (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos)) h)

/-! ### The doubly cut plane `ℂ \ ((-∞, -1] ∪ [1, ∞))` -/

/-- For real `x`, the square `x²` lies in the slit plane if and only if `x ≠ 0`. -/
theorem ofReal_sq_mem_slitPlane_iff {x : ℝ} : (x : ℂ) ^ 2 ∈ slitPlane ↔ x ≠ 0 := by
  rw [← ofReal_pow, ofReal_mem_slitPlane, sq_pos_iff]

/-- For real `c`, the number `c² - z²` lies in the slit plane exactly when `z` is not a real number
with `|c| ≤ |z|`. -/
theorem ofReal_sq_sub_sq_mem_slitPlane_iff {c : ℝ} {z : ℂ} :
    (c : ℂ) ^ 2 - z ^ 2 ∈ slitPlane ↔ z.im ≠ 0 ∨ |z.re| < |c| := by
  have hre : ((c : ℂ) ^ 2 - z ^ 2).re = c ^ 2 - z.re ^ 2 + z.im ^ 2 := by
    simp only [sq, sub_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    ring
  have him : ((c : ℂ) ^ 2 - z ^ 2).im = -(2 * (z.re * z.im)) := by
    simp only [sq, sub_im, mul_im, ofReal_re, ofReal_im]
    ring
  rw [mem_slitPlane_iff, hre, him, ← sq_lt_sq]
  by_cases hy : z.im = 0
  · simp [hy]
  · simp only [hy, ne_eq, not_false_eq_true, true_or, iff_true]
    by_cases hx : z.re = 0
    · left
      rw [hx]
      linarith [sq_nonneg c, sq_pos_of_ne_zero hy]
    · exact .inr (neg_ne_zero.2 (mul_ne_zero two_ne_zero (mul_ne_zero hx hy)))

/-- `1 - z²` lies in the slit plane exactly when `z` lies in the doubly cut plane
`ℂ \ ((-∞, -1] ∪ [1, ∞))`. -/
theorem one_sub_sq_mem_slitPlane_iff {z : ℂ} :
    1 - z ^ 2 ∈ slitPlane ↔ 1 - z ∈ slitPlane ∧ 1 + z ∈ slitPlane := by
  have h := ofReal_sq_sub_sq_mem_slitPlane_iff (c := 1) (z := z)
  rw [ofReal_one, one_pow, abs_one, abs_lt] at h
  rw [h]
  simp only [mem_slitPlane_iff, sub_re, add_re, one_re, sub_im, add_im, one_im, zero_sub, zero_add,
    neg_ne_zero, sub_pos, ← neg_lt_iff_pos_add']
  tauto

open scoped ComplexConjugate in
/-- For real `x` with `x² ≤ 1` and complex `‖t‖ < 1`, the Legendre generating function's
radicand `1 - 2 x t + t²` lies in the slit plane. -/
theorem one_sub_two_mul_add_sq_mem_slitPlane {x : ℝ} (hx : x ^ 2 ≤ 1) {t : ℂ}
    (ht : ‖t‖ < 1) :
    1 - 2 * x * t + t ^ 2 ∈ slitPlane := by
  let w := (x : ℂ) + √(1 - x ^ 2) * I
  have hw : ‖w‖ = 1 := by
    dsimp [w]
    rw [norm_add_mul_I, Real.sq_sqrt (sub_nonneg.mpr hx), add_sub_cancel, Real.sqrt_one]
  have hw' : ‖conj w‖ = 1 := by simpa using hw
  have h := TauCeti.mul_mem_slitPlane_of_re_pos (re_one_sub_conj_mul_pos hw ht)
    (re_one_sub_conj_mul_pos hw' ht)
  have he : (1 - conj w * t) * (1 - w * t) = 1 - 2 * x * t + t ^ 2 := by
    have hsum : w + conj w = 2 * x := by
      rw [add_conj]
      simp [w]
    have hprod : w * conj w = 1 := by
      rw [mul_conj', hw]
      simp
    linear_combination t ^ 2 * hprod - t * hsum
  rw [← he]
  simpa only [starRingEnd_self_apply] using h

/-- The real points of the doubly cut plane form the open interval `(-1, 1)`. -/
theorem one_sub_and_add_ofReal_mem_slitPlane_iff {x : ℝ} :
    1 - (x : ℂ) ∈ slitPlane ∧ 1 + (x : ℂ) ∈ slitPlane ↔ -1 < x ∧ x < 1 := by
  rw [← ofReal_one, ← ofReal_sub, ← ofReal_add, ofReal_mem_slitPlane, ofReal_mem_slitPlane]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

open TauCeti in
/-- If `q²` and `q² - u²` have positive real part, then both `1 - u / q` and `1 + u / q`
lie in the slit plane. -/
theorem one_sub_div_and_one_add_div_mem_slitPlane {u q : ℂ} (hq : 0 < (q ^ 2).re)
    (h : 0 < (q ^ 2 - u ^ 2).re) : 1 - u / q ∈ slitPlane ∧ 1 + u / q ∈ slitPlane := by
  -- The product is a quotient of two numbers with positive real part.
  apply one_sub_sq_mem_slitPlane_iff.1
  rw [div_pow, ← div_self (ne_zero_of_re_pos hq), ← sub_div]
  exact div_mem_slitPlane_of_re_pos hq h

/-- The Möbius map `z ↦ (1 + z) / (1 - z)` takes a value in the slit plane exactly on the doubly
cut plane `ℂ \ ((-∞, -1] ∪ [1, ∞))`. -/
theorem one_add_div_one_sub_mem_slitPlane_iff {z : ℂ} :
    (1 + z) / (1 - z) ∈ slitPlane ↔ 1 - z ∈ slitPlane ∧ 1 + z ∈ slitPlane := by
  rcases eq_or_ne z 1 with rfl | hz
  · simp [zero_notMem_slitPlane]
  have hN : 0 < normSq (1 - z) := normSq_pos.2 (sub_ne_zero.2 hz.symm)
  -- multiplying by `‖1 - z‖²` turns the quotient into `(1 + z) * conj (1 - z)`, whose real part is
  -- `1 - ‖z‖²` and whose imaginary part is `2 * im z`
  have hmul : ((normSq (1 - z) : ℝ) : ℂ) * ((1 + z) / (1 - z)) =
      (1 + z) * (starRingEnd ℂ) (1 - z) := by
    rw [← mul_conj, mul_comm (1 - z)]
    field_simp [sub_ne_zero.2 hz.symm]
  have hiff : (1 + z) / (1 - z) ∈ slitPlane ↔ (1 + z) * (starRingEnd ℂ) (1 - z) ∈ slitPlane := by
    rw [← hmul]
    refine ⟨TauCeti.ofReal_mul_mem_slitPlane hN, fun h => ?_⟩
    simpa [hN.ne'] using TauCeti.ofReal_mul_mem_slitPlane (inv_pos.2 hN) h
  rw [hiff]
  simp only [mem_slitPlane_iff, mul_re, mul_im, add_re, add_im, sub_re, sub_im, one_re, one_im,
    conj_re, conj_im]
  by_cases hy : z.im = 0
  · simp only [hy, mul_zero, sub_zero, ne_eq, neg_zero, not_true_eq_false, or_false, add_zero,
      zero_mul]
    constructor
    · intro h
      constructor <;> nlinarith
    · rintro ⟨h₁, h₂⟩
      nlinarith
  · have hy' : -z.im ≠ 0 := neg_ne_zero.2 hy
    simp only [zero_sub, ne_eq, zero_add, hy, hy', not_false_eq_true, or_true, and_self,
      iff_true]
    right
    intro h
    exact hy (by linarith)

/-- The map `z ↦ (z/(2 − z))²` sends the cut plane `1 − z ∈ slitPlane` into itself. -/
theorem one_sub_div_two_sub_sq_mem_slitPlane {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    1 - (z / (2 - z)) ^ 2 ∈ slitPlane := by
  have h₂ : 2 - z ≠ 0 := by
    have h := TauCeti.natCast_add_ne_zero_of_mem_slitPlane hz 1
    rw [Nat.cast_one, ← add_sub_assoc, one_add_one_eq_two] at h
    exact h
  rw [← neg_sq (z / (2 - z)), one_sub_sq_mem_slitPlane_iff,
    ← one_add_div_one_sub_mem_slitPlane_iff, sub_neg_eq_add,
    show 1 + z / (2 - z) = 2 / (2 - z) by field_simp; ring,
    show (1 + -(z / (2 - z))) / (2 / (2 - z)) = 1 - z by field_simp; ring]
  exact hz

/-- The map `z ↦ 4z(1 − z)` sends the half-plane `Re z < 1/2` into the cut plane, since
`1 − 4z(1 − z) = (1 − 2z)²` with `Re(1 − 2z) > 0`. -/
theorem one_sub_four_mul_mul_one_sub_mem_slitPlane {z : ℂ} (hz : z.re < 1 / 2) :
    1 - 4 * z * (1 - z) ∈ slitPlane := by
  have h : 0 < (1 - 2 * z).re := by
    simp only [sub_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    linarith
  rw [show 1 - 4 * z * (1 - z) = (1 - 2 * z) * (1 - 2 * z) by ring]
  exact TauCeti.mul_mem_slitPlane_of_re_pos h h

/-- The Möbius map `z ↦ (1 + z) / (1 - z)` is a bijection from the doubly cut plane
`ℂ \ ((-∞, -1] ∪ [1, ∞))` onto the slit plane. -/
theorem bijOn_one_add_div_one_sub :
    Set.BijOn (fun z : ℂ => (1 + z) / (1 - z)) {z | 1 - z ∈ slitPlane ∧ 1 + z ∈ slitPlane}
      slitPlane := by
  refine ⟨fun z hz => one_add_div_one_sub_mem_slitPlane_iff.2 hz, fun z₁ hz₁ z₂ hz₂ h => ?_,
    fun w hw => ?_⟩
  · have h₁ := slitPlane_ne_zero hz₁.1
    have h₂ := slitPlane_ne_zero hz₂.1
    rw [div_eq_div_iff h₁ h₂] at h
    linear_combination h / 2
  · have hw₁ : w + 1 ≠ 0 := by
      intro h
      rw [eq_neg_of_add_eq_zero_left h] at hw
      exact (by norm_num [mem_slitPlane_iff] : (-1 : ℂ) ∉ slitPlane) hw
    have hz : (1 + (w - 1) / (w + 1)) / (1 - (w - 1) / (w + 1)) = w := by
      field_simp
      ring
    exact ⟨(w - 1) / (w + 1), one_add_div_one_sub_mem_slitPlane_iff.1 (by rw [hz]; exact hw), hz⟩

/-- The doubly cut plane `ℂ \ ((-∞, -1] ∪ [1, ∞))` is open. -/
theorem isOpen_setOf_one_sub_mem_slitPlane_and_one_add_mem_slitPlane :
    IsOpen {z : ℂ | 1 - z ∈ slitPlane ∧ 1 + z ∈ slitPlane} := by
  simpa only [one_sub_sq_mem_slitPlane_iff] using isOpen_setOf_one_sub_pow_mem_slitPlane 2

/-- The doubly cut plane `ℂ \ ((-∞, -1] ∪ [1, ∞))` is connected. -/
theorem isConnected_setOf_one_sub_mem_slitPlane_and_one_add_mem_slitPlane :
    IsConnected {z : ℂ | 1 - z ∈ slitPlane ∧ 1 + z ∈ slitPlane} := by
  simpa only [one_sub_sq_mem_slitPlane_iff] using
    isConnected_setOf_one_sub_pow_mem_slitPlane two_pos

/-! ### The cut plane `ℂ \ (-∞, 1]` -/

/-- A point of the cut plane `ℂ \ (-∞, 1]` lies in the slit plane. -/
theorem mem_slitPlane_of_sub_one_mem_slitPlane {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    z ∈ slitPlane := by
  simpa using TauCeti.add_ofReal_mem_slitPlane hz zero_le_one

/-- On the cut plane `ℂ \ (-∞, 1]`, `z + 1` lies in the slit plane. -/
theorem add_one_mem_slitPlane_of_sub_one_mem_slitPlane {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    z + 1 ∈ slitPlane := by
  convert TauCeti.add_ofReal_mem_slitPlane hz zero_le_two using 1
  push_cast
  ring

/-- On the cut plane `ℂ \ (-∞, 1]`, `(z + 1) / (z - 1)` lies in the slit plane. -/
theorem add_one_div_sub_one_mem_slitPlane {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    (z + 1) / (z - 1) ∈ slitPlane := by
  rcases lt_trichotomy z.im 0 with h | h | h
  · exact TauCeti.div_mem_slitPlane_of_im_neg (by simpa using h) (by simpa using h)
  · have hre : 1 < z.re := by
      simpa [mem_slitPlane_iff, h] using hz
    have hz' : z = (z.re : ℂ) := ext rfl (by simp [h])
    rw [hz']
    exact_mod_cast ofReal_mem_slitPlane.2 (div_pos (by linarith) (by linarith))
  · exact TauCeti.div_mem_slitPlane_of_im_pos (by simpa using h) (by simpa using h)

/-- On the part of the cut plane `ℂ \ (-∞, 1]` in the right half-plane, `z² - 1` lies in the slit
plane. -/
theorem sq_sub_one_mem_slitPlane {z : ℂ} (hz : z - 1 ∈ slitPlane) (hre : 0 < z.re) :
    z ^ 2 - 1 ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hz ⊢
  simp only [sub_re, one_re, sub_im, one_im, sub_zero, sq, mul_re, mul_im] at hz ⊢
  by_cases hy : z.im = 0
  · left
    simp only [hy, ne_eq, not_true_eq_false, or_false] at hz
    nlinarith
  · right
    intro h
    exact mul_ne_zero hre.ne' hy (by linarith)

/-- `1 - z⁻²` lies in the slit plane unless `z` is a nonzero real number in `[-1, 1]`: `z⁻²` lies in
`[1, ∞)` only for `z ∈ [-1, 1]`. -/
theorem one_sub_inv_sq_mem_slitPlane_iff {z : ℂ} :
    1 - (z ^ 2)⁻¹ ∈ slitPlane ↔ z ∉ ofReal '' (Set.Icc (-1) 1 \ {0}) := by
  rw [TauCeti.one_sub_inv_mem_slitPlane_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨t, ⟨ht₀, ht₁⟩, ht⟩
    have hre : z.re ^ 2 - z.im ^ 2 = t := by
      have := congrArg re ht
      simp only [ofReal_re, sq, mul_re] at this
      nlinarith
    have him : z.re * z.im = 0 := by
      have := congrArg im ht
      simp only [ofReal_im, sq, mul_im] at this
      linarith
    have hy : z.im = 0 := by
      rcases mul_eq_zero.1 him with h | h
      · nlinarith [sq_nonneg z.im]
      · exact h
    have hx : z.re ≠ 0 := by
      rintro h
      rw [h, hy] at hre
      linarith
    refine ⟨z.re, ⟨⟨?_, ?_⟩, hx⟩, ext rfl (by simp [hy])⟩ <;> nlinarith [sq_nonneg (z.re + 1)]
  · rintro ⟨x, ⟨⟨hx₁, hx₂⟩, hx₀⟩, rfl⟩
    have hx₀' : x ≠ 0 := hx₀
    refine ⟨x ^ 2, ⟨by positivity, by nlinarith⟩, by push_cast; ring⟩

/-- On the cut plane `ℂ \ (-∞, 1]`, `1 - z⁻²` lies in the slit plane. -/
theorem one_sub_inv_sq_mem_slitPlane {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    1 - (z ^ 2)⁻¹ ∈ slitPlane := by
  rw [one_sub_inv_sq_mem_slitPlane_iff]
  rintro ⟨x, ⟨⟨-, hx⟩, -⟩, rfl⟩
  rw [← ofReal_one, ← ofReal_sub, ofReal_mem_slitPlane] at hz
  linarith

/-- The cut plane `ℂ \ (-∞, 1]` is open. -/
theorem isOpen_setOf_sub_one_mem_slitPlane : IsOpen {z : ℂ | z - 1 ∈ slitPlane} :=
  isOpen_slitPlane.preimage (continuous_id.sub continuous_const)

/-- The cut plane `ℂ \ (-∞, 1]` is star-convex about every real number `x > 1`. -/
theorem starConvex_ofReal_setOf_sub_one_mem_slitPlane {x : ℝ} (hx : 1 < x) :
    StarConvex ℝ (x : ℂ) {z : ℂ | z - 1 ∈ slitPlane} := by
  have h₁ : StarConvex ℝ ((-1 : ℂ) + x) slitPlane := by
    rw [neg_add_eq_sub, ← ofReal_one, ← ofReal_sub]
    exact starConvex_ofReal_slitPlane (sub_pos.2 hx)
  convert h₁.preimage_add_right using 1
  ext z
  simp [neg_add_eq_sub]

/-- The cut plane `ℂ \ (-∞, 1]` is connected. -/
theorem isConnected_setOf_sub_one_mem_slitPlane : IsConnected {z : ℂ | z - 1 ∈ slitPlane} :=
  ((starConvex_ofReal_setOf_sub_one_mem_slitPlane (x := 2) one_lt_two).isPathConnected
    (by norm_num)).isConnected

/-- The cut plane `ℂ \ [0, ∞) = {z | -z ∈ slitPlane}` is open. -/
theorem isOpen_setOf_neg_mem_slitPlane : IsOpen {z : ℂ | -z ∈ slitPlane} :=
  isOpen_slitPlane.preimage continuous_neg

/-- The cut plane `ℂ \ [0, ∞) = {z | -z ∈ slitPlane}` is star-convex about every real number
`x < 0`. -/
theorem starConvex_ofReal_setOf_neg_mem_slitPlane {x : ℝ} (hx : x < 0) :
    StarConvex ℝ (x : ℂ) {z : ℂ | -z ∈ slitPlane} := by
  have h := (starConvex_ofReal_slitPlane (neg_pos.2 hx)).neg
  rwa [ofReal_neg, neg_neg] at h

/-- The cut plane `ℂ \ [0, ∞) = {z | -z ∈ slitPlane}` is connected. -/
theorem isConnected_setOf_neg_mem_slitPlane : IsConnected {z : ℂ | -z ∈ slitPlane} :=
  ((starConvex_ofReal_setOf_neg_mem_slitPlane (x := -1) neg_one_lt_zero).isPathConnected
    (by simp)).isConnected

/-- A closed ball centered at `1` lies in the slit plane iff its radius is strictly less than
`1`. -/
@[simp]
theorem closedBall_one_subset_slitPlane_iff {r : ℝ} :
    Metric.closedBall (1 : ℂ) r ⊆ slitPlane ↔ r < 1 := by
  refine ⟨fun h => lt_of_not_ge fun hr => zero_notMem_slitPlane (h ?_),
    fun hr => (Metric.closedBall_subset_ball hr).trans ball_one_subset_slitPlane⟩
  simpa [Metric.mem_closedBall] using hr

section Rotation

open Filter Topology

/-- Clockwise rotation `w ↦ exp (-t I) * w` tends to the identity as `t → 0+`. -/
theorem tendsto_exp_neg_mul_I_mul_nhdsGT_zero (w : ℂ) :
    Tendsto (fun t : ℝ ↦ exp (-(t * I)) * w) (𝓝[>] 0) (𝓝 w) := by
  have hcont : Continuous fun t : ℝ ↦ exp (-(t * I)) * w := by fun_prop
  exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hcont.tendsto 0)

/-- Clockwise rotation `w ↦ exp (-t I) * w` by a small angle `t > 0` moves a point `w` of the
open positive real axis into the open lower half-plane. -/
theorem eventually_im_exp_neg_mul_I_mul_neg {w : ℂ} (him : w.im = 0) (hre : 0 < w.re) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (exp (-(t * I)) * w).im < 0 := by
  filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
  have hsin := Real.sin_pos_of_pos_of_le_one ht.1 ht.2
  have h : (exp (-(t * I)) * w).im = -(Real.sin t * w.re) := by
    simp [mul_im, exp_re, exp_im, him]
  rw [h]
  nlinarith

/-- Clockwise rotation `w ↦ exp (-t I) * w` by a small angle `t > 0` eventually moves every point
`w` into the principal cut plane `{z | 1 - z ∈ slitPlane}`. -/
theorem eventually_one_sub_exp_neg_mul_I_mul_mem_slitPlane (w : ℂ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 1 - exp (-(t * I)) * w ∈ slitPlane := by
  by_cases hw : 1 - w ∈ slitPlane
  · exact ((tendsto_exp_neg_mul_I_mul_nhdsGT_zero w).const_sub 1).eventually
      (isOpen_slitPlane.mem_nhds hw)
  have hw' : w.im = 0 ∧ 1 ≤ w.re := by
    simp only [mem_slitPlane_iff, sub_re, one_re, sub_im, one_im, not_or, not_lt, not_not] at hw
    exact ⟨by linarith [hw.2], by linarith [hw.1]⟩
  filter_upwards [eventually_im_exp_neg_mul_I_mul_neg hw'.1 (by linarith [hw'.2])] with t ht
  refine mem_slitPlane_iff.mpr (Or.inr ?_)
  rw [sub_im, one_im, zero_sub, neg_ne_zero]
  exact ht.ne

end Rotation

end Complex

namespace TauCeti

/-- A complex square lies in the slit plane exactly when its base has nonzero real part. -/
@[simp] theorem sq_mem_slitPlane_iff {w : ℂ} : w ^ 2 ∈ slitPlane ↔ w.re ≠ 0 := by
  simpa [mul_pow, I_sq, not_lt_of_ge (abs_nonneg w.im)] using
    Complex.ofReal_sq_sub_sq_mem_slitPlane_iff (c := 0) (z := w * I)

/-- If `Re w ≠ 0` and `c` is a nonzero real, then `w² / c²` lies in the slit plane. -/
theorem sq_div_sq_mem_slitPlane {w : ℂ} {c : ℝ} (hw : w.re ≠ 0) (hc : c ≠ 0) :
    w ^ 2 / (c : ℂ) ^ 2 ∈ slitPlane := by
  rw [← ofReal_pow]
  exact div_ofReal_mem_slitPlane (sq_mem_slitPlane_iff.2 hw) (sq_pos_of_ne_zero hc)

open Complex TopologicalSpace

/-- The complex plane cut along the nonnegative real ray. -/
abbrev positiveRayCompl : Opens ℂ :=
  ⟨{z : ℂ | -z ∈ slitPlane}, isOpen_setOf_neg_mem_slitPlane⟩

/-- The removed ray consists of points with zero imaginary part and nonnegative real part. -/
@[simp↓] theorem mem_positiveRayCompl {z : ℂ} :
    z ∈ positiveRayCompl ↔ z.re < 0 ∨ z.im ≠ 0 := by
  simp [positiveRayCompl, Complex.slitPlane]

end TauCeti

end
