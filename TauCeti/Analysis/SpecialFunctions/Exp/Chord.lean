/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

import TauCeti.Analysis.Convex.SupportingChord
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# The chord of the real exponential

By convexity, the real exponential lies below its chord over an interval.

## Main statements

* `Real.exp_mul_le_add_mul`: for `x ∈ [a, b]` with `a < b`, `exp (t * x)` is at most the value at
  `x` of the chord of `s ↦ exp (t * s)` through the points `a` and `b`.
* `Real.exp_mul_le_one_sub_mul`: on `[0, 1]`, `exp (t x) ≤ 1 − x (1 − exp t)`, the chord through
  `0` and `1`.
* `Real.exp_mul_sub_one_lt_div_mul`: for `b ≠ 0` and `0 < t < s`,
  `exp (b t) − 1 < (t / s) (exp (b s) − 1)`, by strict convexity.
* `Real.mul_le_one_sub_exp_neg_mul`: a bound `ρ x ≤ 1 - exp (-c x)` at `x = a` holds on `[0, a]`.
* `Real.lt_one_sub_exp_neg_mul`: a bound `x ≤ 1 - exp (-c x)` at `x = a` is strict on `(0, a)`.
* `Real.chord_exp_mul_le_one`: for `0 ≤ a * b`, the chord value `(b e^{ta} - a e^{tb}) / (b - a)` is
  at most `1`.
* `Real.expChordIntercept`, `Real.expChordSlope`, `Real.expChordIntercept_def`,
  `Real.expChordSlope_def`, `Real.expChordIntercept_of_lt`, `Real.expChordIntercept_self`,
  `Real.expChordIntercept_of_gt`, `Real.expChordSlope_of_lt`, `Real.expChordSlope_self`,
  `Real.expChordSlope_of_gt`: the intercept and slope of the piecewise affine chord of
  `t ↦ exp (d t)` over `[c₁, c₂]` and their defining and case formulas.
* `Real.abs_expChordSlope_le`: the slope is at most `|d| * exp (max (d c₁) (d c₂))` in absolute
  value.
* `Real.exp_mul_le_add_mul_and_add_mul_le_exp_mul`, `Real.exists_chord_exp_mul`: for all real `c₁`,
  `c₂`, the piecewise affine chord `t ↦ expChordIntercept d c₁ c₂ + expChordSlope d c₁ c₂ * t`
  lies above `t ↦ exp (d t)` on `[c₁, c₂]` and below it outside `(c₁, c₂)`.
* `Real.exists_chord_mul_exp_add_mul_exp`: for `a < b < c` and `c₁ ≤ c₂` a positive combination of
  `exp (a t)` and `exp (c t)` lies below `exp (b t)` on `[c₁, c₂]` and above it outside `(c₁, c₂)`.
* `Real.one_add_mul_exp_mul_le`: for `0 ≤ c`, `θ ∈ [0, 1]` and real `b`,
  `1 + c exp (θ b) ≤ (1 + c) exp (c / (1 + c) * θ * (exp b - 1))`.

`Real.exists_chord_exp_mul` is adapted from the lean-CKSD project
(<https://github.com/bjbraams/lean-CKSD>), file `CKSD/Inference/InvariantTesting.lean`, and
`Real.exists_chord_mul_exp_add_mul_exp` follows `CKSD.exists_mul_exp_add_mul_exp_le_one_iff` in
`CKSD/Inference/IntervalTestConstruction.lean`.
-/

public section

namespace Real

/-- The chord of the exponential lies above it on `[a, b]`. -/
theorem exp_mul_le_add_mul {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) (t : ℝ) :
    exp (t * x) ≤ (b * exp (t * a) - a * exp (t * b)) / (b - a) +
      (exp (t * b) - exp (t * a)) / (b - a) * x := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hconv := convexOn_exp.2 (Set.mem_univ (t * a)) (Set.mem_univ (t * b))
    (div_nonneg (sub_nonneg.2 hx.2) hba.le) (div_nonneg (sub_nonneg.2 hx.1) hba.le)
    (by field_simp; ring)
  simp only [smul_eq_mul] at hconv
  have h1 : (b - x) / (b - a) * (t * a) + (x - a) / (b - a) * (t * b) = t * x := by
    field_simp; ring
  rw [h1] at hconv
  refine hconv.trans_eq ?_
  field_simp; ring

/-- The chord of the exponential over `[0, 1]` lies above it: `exp (t x) ≤ 1 − x (1 − exp t)` for
`x ∈ [0, 1]`. -/
theorem exp_mul_le_one_sub_mul {x : ℝ} (hx : x ∈ Set.Icc 0 1) (t : ℝ) :
    exp (t * x) ≤ 1 - x * (1 - exp t) := by
  have h := exp_mul_le_add_mul zero_lt_one hx t
  norm_num at h
  linarith

/-- Strict convexity of the exponential along a chord from `0`: for `b ≠ 0` and `0 < t < s`,
`exp (b t) − 1 < (t / s) (exp (b s) − 1)`. -/
theorem exp_mul_sub_one_lt_div_mul {b t s : ℝ} (hb : b ≠ 0) (ht : 0 < t) (hts : t < s) :
    exp (b * t) - 1 < t / s * (exp (b * s) - 1) := by
  have hs : 0 < s := ht.trans hts
  have hθ0 : 0 < t / s := div_pos ht hs
  have hθ1 : t / s < 1 := (div_lt_one hs).mpr hts
  have h := strictConvexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (b * s))
    (mul_ne_zero hb hs.ne').symm (by linarith : 0 < 1 - t / s) hθ0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at h
  rw [show t / s * (b * s) = b * t by field_simp] at h
  linarith

/-- By concavity of `x ↦ 1 - exp (-c x)`, which vanishes at `0`, a linear lower bound
`ρ x ≤ 1 - exp (-c x)` at `x = a` holds on `[0, a]`. -/
theorem mul_le_one_sub_exp_neg_mul {ρ a c x : ℝ} (hx0 : 0 ≤ x) (hxa : x ≤ a)
    (h : ρ * a ≤ 1 - exp (-(c * a))) : ρ * x ≤ 1 - exp (-(c * x)) := by
  rcases hx0.eq_or_lt with rfl | hx0
  · simp
  have ha : 0 < a := hx0.trans_le hxa
  have hchord := exp_mul_le_one_sub_mul ⟨by positivity, (div_le_one ha).2 hxa⟩ (-(c * a))
  rw [show -(c * a) * (x / a) = -(c * x) by field_simp] at hchord
  calc ρ * x = x / a * (ρ * a) := by field_simp
    _ ≤ x / a * (1 - exp (-(c * a))) := by gcongr
    _ ≤ 1 - exp (-(c * x)) := by linarith

/-- By strict concavity of `x ↦ 1 - exp (-c x)`, which vanishes at `0`, a bound
`x ≤ 1 - exp (-c x)` at `x = a` is strict on `(0, a)`. In particular it is strict between `0` and a
positive root of `1 - x = exp (-c x)`. -/
theorem lt_one_sub_exp_neg_mul {a c x : ℝ} (hx0 : 0 < x) (hxa : x < a)
    (h : a ≤ 1 - exp (-(c * a))) : x < 1 - exp (-(c * x)) := by
  have ha : 0 < a := hx0.trans hxa
  have hc : -c ≠ 0 := fun hc ↦ by
    rw [← neg_mul, hc, zero_mul, exp_zero] at h
    linarith
  have hlt := exp_mul_sub_one_lt_div_mul hc hx0 hxa
  rw [neg_mul, neg_mul] at hlt
  have hle : x / a * (exp (-(c * a)) - 1) ≤ x / a * -a := by
    gcongr
    linarith
  rw [mul_neg, div_mul_cancel₀ _ ha.ne'] at hle
  linarith

/-- If `a` and `b` do not have strictly opposite signs (`0 ≤ a * b`), the chord value
`(b e^{ta} - a e^{tb}) / (b - a)` is at most `1`. For `0 ≤ a < b` this is convexity of the
exponential: `e^{ta}` lies below the chord of `exp` between `0` and `t b`
(`Real.exp_mul_le_add_mul` on `[0, b]`); `b ≤ 0` reflects to `[-b, -a]` at `-t`, the value is
symmetric in `a` and `b`, and for `a = b` it is `0 / 0 = 0`. -/
theorem chord_exp_mul_le_one {a b : ℝ} (hab : 0 ≤ a * b) (t : ℝ) :
    (b * exp (t * a) - a * exp (t * b)) / (b - a) ≤ 1 := by
  have key : ∀ {a b : ℝ}, 0 ≤ a → a < b → ∀ t : ℝ,
      (b * exp (t * a) - a * exp (t * b)) / (b - a) ≤ 1 := by
    intro a b ha hlt t
    have hb : 0 < b := ha.trans_lt hlt
    have h := exp_mul_le_add_mul hb ⟨ha, hlt.le⟩ t
    rw [div_le_one (sub_pos.2 hlt)]
    simp only [mul_zero, exp_zero, zero_mul, sub_zero, mul_one, div_self hb.ne'] at h
    have hscaled := mul_le_mul_of_nonneg_left h hb.le
    rw [mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ hb.ne', sub_mul, one_mul,
      mul_comm (exp (t * b)) a] at hscaled
    linarith
  wlog hle : a ≤ b generalizing a b
  · have h := this (a := b) (b := a) (by rwa [mul_comm]) (not_le.1 hle).le
    rwa [← neg_div_neg_eq, neg_sub, neg_sub] at h
  rcases hle.eq_or_lt with rfl | hlt
  · simp
  rcases le_or_gt 0 a with ha | ha
  · exact key ha hlt t
  · have hb : b ≤ 0 := by
      by_contra hb
      exact absurd hab (not_le.2 (mul_neg_of_neg_of_pos ha (not_le.1 hb)))
    have h := key (neg_nonneg.2 hb) (neg_lt_neg hlt) (-t)
    rw [neg_mul_neg, neg_mul_neg, neg_sub_neg] at h
    convert h using 2
    ring

/-- The intercept `k₀` of the piecewise affine chord `t ↦ k₀ + k₁ t` of `t ↦ exp (d * t)` over
`[c₁, c₂]`: the secant intercept through `(c₁, exp (d * c₁))` and `(c₂, exp (d * c₂))` for
`c₁ < c₂`, the tangent intercept at `c₁` for `c₁ = c₂`, and `0` for `c₂ < c₁`. -/
noncomputable def expChordIntercept (d c₁ c₂ : ℝ) : ℝ :=
  if c₂ < c₁ then 0 else if c₁ < c₂ then
    (c₂ * exp (d * c₁) - c₁ * exp (d * c₂)) / (c₂ - c₁)
  else exp (d * c₁) - d * exp (d * c₁) * c₁

/-- Defining equation of `Real.expChordIntercept`. -/
theorem expChordIntercept_def (d c₁ c₂ : ℝ) :
    expChordIntercept d c₁ c₂ =
      if c₂ < c₁ then 0 else if c₁ < c₂ then
        (c₂ * exp (d * c₁) - c₁ * exp (d * c₂)) / (c₂ - c₁)
      else exp (d * c₁) - d * exp (d * c₁) * c₁ := (rfl)

/-- The slope `k₁` of the piecewise affine chord `t ↦ k₀ + k₁ t` of `t ↦ exp (d * t)` over
`[c₁, c₂]`: the secant slope through `(c₁, exp (d * c₁))` and `(c₂, exp (d * c₂))` for `c₁ < c₂`,
the tangent slope at `c₁` for `c₁ = c₂`, and `0` for `c₂ < c₁`. -/
noncomputable def expChordSlope (d c₁ c₂ : ℝ) : ℝ :=
  if c₂ < c₁ then 0 else if c₁ < c₂ then
    (exp (d * c₂) - exp (d * c₁)) / (c₂ - c₁)
  else d * exp (d * c₁)

/-- Defining equation of `Real.expChordSlope`. -/
theorem expChordSlope_def (d c₁ c₂ : ℝ) :
    expChordSlope d c₁ c₂ =
      if c₂ < c₁ then 0 else if c₁ < c₂ then
        (exp (d * c₂) - exp (d * c₁)) / (c₂ - c₁)
      else d * exp (d * c₁) := (rfl)

/-- For `c₁ < c₂`, `Real.expChordIntercept d c₁ c₂` is the secant intercept through
`(c₁, exp (d * c₁))` and `(c₂, exp (d * c₂))`. -/
theorem expChordIntercept_of_lt {d c₁ c₂ : ℝ} (h : c₁ < c₂) :
    expChordIntercept d c₁ c₂ = (c₂ * exp (d * c₁) - c₁ * exp (d * c₂)) / (c₂ - c₁) := by
  simp only [expChordIntercept_def, h.not_gt, h, ↓reduceIte]

/-- At a double point `c₁ = c₂`, `Real.expChordIntercept d c c` is the tangent intercept of
`t ↦ exp (d * t)` at `c`. -/
@[simp]
theorem expChordIntercept_self (d c : ℝ) :
    expChordIntercept d c c = exp (d * c) - d * exp (d * c) * c := by
  simp only [expChordIntercept_def, lt_irrefl, ↓reduceIte]

/-- For `c₂ < c₁`, `Real.expChordIntercept d c₁ c₂` is `0`. -/
@[simp]
theorem expChordIntercept_of_gt {d c₁ c₂ : ℝ} (h : c₂ < c₁) :
    expChordIntercept d c₁ c₂ = 0 := by
  simp only [expChordIntercept_def, h, ↓reduceIte]

/-- For `c₁ < c₂`, `Real.expChordSlope d c₁ c₂` is the secant slope through
`(c₁, exp (d * c₁))` and `(c₂, exp (d * c₂))`. -/
theorem expChordSlope_of_lt {d c₁ c₂ : ℝ} (h : c₁ < c₂) :
    expChordSlope d c₁ c₂ = (exp (d * c₂) - exp (d * c₁)) / (c₂ - c₁) := by
  simp only [expChordSlope_def, h.not_gt, h, ↓reduceIte]

/-- At a double point `c₁ = c₂`, `Real.expChordSlope d c c` is the tangent slope of
`t ↦ exp (d * t)` at `c`. -/
@[simp]
theorem expChordSlope_self (d c : ℝ) :
    expChordSlope d c c = d * exp (d * c) := by
  simp only [expChordSlope_def, lt_irrefl, ↓reduceIte]

/-- For `c₂ < c₁`, `Real.expChordSlope d c₁ c₂` is `0`. -/
@[simp]
theorem expChordSlope_of_gt {d c₁ c₂ : ℝ} (h : c₂ < c₁) :
    expChordSlope d c₁ c₂ = 0 := by
  simp only [expChordSlope_def, h, ↓reduceIte]

/-- The slope of the chord of `t ↦ exp (d * t)` over `[c₁, c₂]` is at most
`|d| * exp (max (d * c₁) (d * c₂))` in absolute value. -/
theorem abs_expChordSlope_le (d c₁ c₂ : ℝ) :
    |expChordSlope d c₁ c₂| ≤ |d| * exp (max (d * c₁) (d * c₂)) := by
  rcases lt_trichotomy c₁ c₂ with h | rfl | h
  · have h0 : 0 < c₂ - c₁ := sub_pos.2 h
    rw [expChordSlope_of_lt h, abs_div, abs_of_pos h0, div_le_iff₀ h0]
    refine (abs_exp_sub_exp_le (le_max_right (d * c₁) _) (le_max_left _ (d * c₂))).trans_eq ?_
    rw [← mul_sub, abs_mul, abs_of_pos h0]
    ring
  · simp [abs_mul]
  · rw [expChordSlope_of_gt h, abs_zero]
    positivity

/-- **Explicit chord of an exponential.** For real `d`, `c₁`, `c₂`, the piecewise affine function
`t ↦ expChordIntercept d c₁ c₂ + expChordSlope d c₁ c₂ * t` — the secant through
`(c₁, exp (d * c₁))` and `(c₂, exp (d * c₂))` for `c₁ < c₂`, the tangent line at `c₁` for
`c₁ = c₂`, and `0` for `c₂ < c₁` — lies above `t ↦ exp (d * t)` on `[c₁, c₂]` and below it
outside `(c₁, c₂)`. -/
theorem exp_mul_le_add_mul_and_add_mul_le_exp_mul (d c₁ c₂ t : ℝ) :
    (c₁ ≤ t → t ≤ c₂ → exp (d * t) ≤ expChordIntercept d c₁ c₂ + expChordSlope d c₁ c₂ * t) ∧
      (t ≤ c₁ ∨ c₂ ≤ t →
        expChordIntercept d c₁ c₂ + expChordSlope d c₁ c₂ * t ≤ exp (d * t)) := by
  rcases lt_or_ge c₂ c₁ with hc | hc
  · simp only [expChordIntercept_of_gt hc, expChordSlope_of_gt hc, zero_mul, add_zero]
    exact ⟨fun h₁ h₂ ↦ absurd (h₁.trans h₂) hc.not_ge, fun _ ↦ (exp_pos _).le⟩
  rcases hc.lt_or_eq with hc | rfl
  · simp only [expChordIntercept_of_lt hc, expChordSlope_of_lt hc]
    refine ⟨fun h₁ h₂ ↦ exp_mul_le_add_mul hc ⟨h₁, h₂⟩ d, fun h ↦ ?_⟩
    have hconv : ConvexOn ℝ Set.univ fun s ↦ exp (d * s) :=
      convexOn_exp.comp_linearMap (LinearMap.lsmul ℝ ℝ d)
    have hsec := hconv.add_secant_mul_sub_le (Set.mem_univ c₁) (Set.mem_univ c₂) (Set.mem_univ t)
      hc.ne' (fun ht ↦ (ht.trans hc).le) (fun ht ↦ h.resolve_left ht.not_ge)
    have hne : c₂ - c₁ ≠ 0 := sub_ne_zero.2 hc.ne'
    refine le_trans (le_of_eq ?_) hsec
    field_simp [hne]
    ring
  · simp only [expChordIntercept_self, expChordSlope_self]
    refine ⟨fun h₁ h₂ ↦ ?_, fun _ ↦ ?_⟩
    · obtain rfl := le_antisymm h₂ h₁
      linarith
    · calc exp (d * c₁) - d * exp (d * c₁) * c₁ + d * exp (d * c₁) * t
          = exp (d * c₁) * (d * (t - c₁) + 1) := by ring
        _ ≤ exp (d * c₁) * exp (d * (t - c₁)) := by gcongr; exact add_one_le_exp _
        _ = exp (d * t) := by rw [← exp_add]; ring_nf

/-- **Chord of an exponential.** For real `c₁`, `c₂` there is an affine function `t ↦ k₀ + k₁ t`
lying above `t ↦ exp (d t)` on `[c₁, c₂]` and below it outside `(c₁, c₂)`: the chord through the
two endpoints when `c₁ < c₂`, the tangent line at `c₁` when `c₁ = c₂`, and the zero function when
`c₂ < c₁`. -/
theorem exists_chord_exp_mul (d c₁ c₂ : ℝ) :
    ∃ k₀ k₁ : ℝ, ∀ t, (c₁ ≤ t → t ≤ c₂ → exp (d * t) ≤ k₀ + k₁ * t) ∧
      (t ≤ c₁ ∨ c₂ ≤ t → k₀ + k₁ * t ≤ exp (d * t)) :=
  ⟨_, _, exp_mul_le_add_mul_and_add_mul_le_exp_mul d c₁ c₂⟩

/-- The two-exponential chord for `x < 0 < y` over `[c₁, c₂]` with `c₁ < c₂`: the convex
combination `A exp (x t) + B exp (y t)` through `(c₁, 1)` and `(c₂, 1)`. -/
private lemma exists_chord_mul_exp_add_mul_exp_of_lt {x y : ℝ} (hx : x < 0) (hy : 0 < y)
    {c₁ c₂ : ℝ} (hc : c₁ < c₂) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ t,
      (c₁ ≤ t → t ≤ c₂ → A * exp (x * t) + B * exp (y * t) ≤ 1) ∧
      (t ≤ c₁ ∨ c₂ ≤ t → 1 ≤ A * exp (x * t) + B * exp (y * t)) := by
  -- The two values at `c₁` and `c₂` solve a linear system with positive determinant.
  set p₁ := exp (x * c₁) with hp₁
  set p₂ := exp (x * c₂) with hp₂
  set q₁ := exp (y * c₁) with hq₁
  set q₂ := exp (y * c₂) with hq₂
  have hD : 0 < p₁ * q₂ - q₁ * p₂ := by
    simp only [p₁, p₂, q₁, q₂, ← exp_add]
    exact sub_pos.2 (exp_lt_exp.2 (by nlinarith))
  have hA : 0 < (q₂ - q₁) / (p₁ * q₂ - q₁ * p₂) :=
    div_pos (sub_pos.2 (exp_lt_exp.2 (by nlinarith))) hD
  have hB : 0 < (p₁ - p₂) / (p₁ * q₂ - q₁ * p₂) :=
    div_pos (sub_pos.2 (exp_lt_exp.2 (by nlinarith))) hD
  set G : ℝ → ℝ := fun t ↦ (q₂ - q₁) / (p₁ * q₂ - q₁ * p₂) * exp (x * t) +
    (p₁ - p₂) / (p₁ * q₂ - q₁ * p₂) * exp (y * t)
  have hG : G c₁ = 1 ∧ G c₂ = 1 := by
    constructor <;>
    · simp only [G, ← hp₁, ← hq₁, ← hp₂, ← hq₂]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hD.ne']
      ring
  have hconvx : ConvexOn ℝ Set.univ fun t ↦ exp (x * t) :=
    convexOn_exp.comp_linearMap (LinearMap.lsmul ℝ ℝ x)
  have hconvy : ConvexOn ℝ Set.univ fun t ↦ exp (y * t) :=
    convexOn_exp.comp_linearMap (LinearMap.lsmul ℝ ℝ y)
  have hconv : ConvexOn ℝ Set.univ G := (hconvx.smul hA.le).add (hconvy.smul hB.le)
  have hin (t : ℝ) (h₁ : c₁ ≤ t) (h₂ : t ≤ c₂) : G t ≤ 1 := by
    simpa [hG.1, hG.2] using hconv.le_on_segment (Set.mem_univ c₁) (Set.mem_univ c₂)
      ((segment_eq_Icc hc.le).symm ▸ ⟨h₁, h₂⟩)
  have hout (t : ℝ) (h : t ≤ c₁ ∨ c₂ ≤ t) : 1 ≤ G t := by
    simpa [hG.1, hG.2] using hconv.add_secant_mul_sub_le (Set.mem_univ c₁) (Set.mem_univ c₂)
      (Set.mem_univ t) hc.ne' (fun ht ↦ (ht.trans hc).le) (fun ht ↦ h.resolve_left ht.not_ge)
  exact ⟨_, _, hA, hB, fun t ↦ ⟨hin t, hout t⟩⟩

/-- The two-exponential chord for `x < 0 < y` at a double point `c`: the combination
`A exp (x t) + B exp (y t)` with minimum `1` at `c`. -/
private lemma exists_chord_mul_exp_add_mul_exp_self {x y : ℝ} (hx : x < 0) (hy : 0 < y)
    (c : ℝ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ t,
      (c ≤ t → t ≤ c → A * exp (x * t) + B * exp (y * t) ≤ 1) ∧
      (t ≤ c ∨ c ≤ t → 1 ≤ A * exp (x * t) + B * exp (y * t)) := by
  refine ⟨y * exp (-(x * c)) / (y - x), -x * exp (-(y * c)) / (y - x),
    div_pos (mul_pos hy (exp_pos _)) (by linarith),
    div_pos (mul_pos (neg_pos.2 hx) (exp_pos _)) (by linarith), fun t ↦ ?_⟩
  have hsplit : y * exp (-(x * c)) / (y - x) * exp (x * t) +
      -x * exp (-(y * c)) / (y - x) * exp (y * t) =
      (y * exp (x * (t - c)) - x * exp (y * (t - c))) / (y - x) := by
    have e₁ : exp (x * (t - c)) = exp (-(x * c)) * exp (x * t) := by
      rw [← exp_add]; ring_nf
    have e₂ : exp (y * (t - c)) = exp (-(y * c)) * exp (y * t) := by
      rw [← exp_add]; ring_nf
    rw [e₁, e₂]
    ring
  rw [hsplit, div_le_one (by linarith), le_div_iff₀ (by linarith)]
  refine ⟨fun h₁ h₂ ↦ ?_, fun _ ↦ ?_⟩
  · obtain rfl := le_antisymm h₂ h₁
    simp
  · nlinarith [add_one_le_exp (x * (t - c)), add_one_le_exp (y * (t - c))]

/-- **Chord of a positive combination of two exponentials.** For exponents `a < b < c` and
`c₁ ≤ c₂` there are `A, B > 0` such that `A exp (a t) + B exp (c t)` lies below `exp (b t)` on
`[c₁, c₂]` and above it outside `(c₁, c₂)`. -/
theorem exists_chord_mul_exp_add_mul_exp {a b c : ℝ} (hab : a < b) (hbc : b < c) {c₁ c₂ : ℝ}
    (hc : c₁ ≤ c₂) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ t,
      (c₁ ≤ t → t ≤ c₂ → A * exp (a * t) + B * exp (c * t) ≤ exp (b * t)) ∧
      (t ≤ c₁ ∨ c₂ ≤ t → exp (b * t) ≤ A * exp (a * t) + B * exp (c * t)) := by
  obtain ⟨A, B, hA, hB, h⟩ : ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ t,
      (c₁ ≤ t → t ≤ c₂ → A * exp ((a - b) * t) + B * exp ((c - b) * t) ≤ 1) ∧
      (t ≤ c₁ ∨ c₂ ≤ t → 1 ≤ A * exp ((a - b) * t) + B * exp ((c - b) * t)) := by
    -- Divided by `exp (b t)`, the convex function `A exp ((a - b) t) + B exp ((c - b) t)` takes
    -- the value `1` at both endpoints when `c₁ < c₂`, and has its minimum `1` at `c₁` when
    -- `c₁ = c₂`.
    rcases hc.lt_or_eq with hc | rfl
    · exact exists_chord_mul_exp_add_mul_exp_of_lt (sub_neg.2 hab) (sub_pos.2 hbc) hc
    · exact exists_chord_mul_exp_add_mul_exp_self (sub_neg.2 hab) (sub_pos.2 hbc) c₁
  refine ⟨A, B, hA, hB, fun t ↦ ?_⟩
  -- Multiply the normalized statement by `exp (b t)`.
  have hsc : A * exp (a * t) + B * exp (c * t) =
      (A * exp ((a - b) * t) + B * exp ((c - b) * t)) * exp (b * t) := by
    simp only [add_mul, mul_assoc, ← exp_add]
    ring_nf
  rw [hsc]
  exact ⟨fun h₁ h₂ ↦ mul_le_of_le_one_left (exp_pos _).le ((h t).1 h₁ h₂),
    fun h' ↦ le_mul_of_one_le_left (exp_pos _).le ((h t).2 h')⟩

end Real

namespace Real

/-- For `0 ≤ c`, `θ ∈ [0, 1]` and real `b`,
`1 + c exp (θ b) ≤ (1 + c) exp (c / (1 + c) * θ * (exp b - 1))`:
an exponential bound for one Euler factor in Rankin's trick. -/
theorem one_add_mul_exp_mul_le {c θ : ℝ} (hc : 0 ≤ c) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (b : ℝ) :
    1 + c * exp (θ * b) ≤ (1 + c) * exp (c / (1 + c) * θ * (exp b - 1)) := by
  -- Convexity of `exp` gives `hconv`; together with `1 + x ≤ exp x` it yields the bound.
  have hconv : exp (θ * b) ≤ 1 - θ + θ * exp b := by
    have h := exp_mul_le_one_sub_mul ⟨hθ0, hθ1⟩ b
    rw [mul_comm] at h
    linarith
  have hc1 : 0 < 1 + c := by linarith
  have hu : 0 ≤ c / (1 + c) := div_nonneg hc hc1.le
  have hcc : (1 + c) * (c / (1 + c)) = c := by field_simp
  have hid : 1 + c * exp (θ * b) = (1 + c) * (c / (1 + c) * (exp (θ * b) - 1) + 1) := by
    rw [mul_add, ← mul_assoc, hcc]
    ring
  rw [hid]
  refine mul_le_mul_of_nonneg_left ?_ hc1.le
  calc c / (1 + c) * (exp (θ * b) - 1) + 1 ≤ exp (c / (1 + c) * (exp (θ * b) - 1)) :=
        add_one_le_exp _
    _ ≤ exp (c / (1 + c) * θ * (exp b - 1)) := by
        rw [exp_le_exp, mul_assoc (c / (1 + c))]
        exact mul_le_mul_of_nonneg_left (by linarith) hu

end Real
