/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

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
* `Real.chord_le_one_of_pos`: for `0 < a < b`, the chord value `(b e^{ta} - a e^{tb}) / (b - a)` is
  at most `1`.
* `Real.exists_chord_exp_mul`: for all real `c₁`, `c₂` there is an affine function above
  `t ↦ exp (d t)` on `[c₁, c₂]` and below it outside `(c₁, c₂)`.

`Real.exists_chord_exp_mul` is adapted from the lean-CKSD project
(<https://github.com/bjbraams/lean-CKSD>), file `CKSD/Inference/InvariantTesting.lean`.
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


/-- For `0 < a < b` the chord value `(b e^{ta} - a e^{tb}) / (b - a)` is at most `1`, by convexity
of the exponential: `e^{ta}` lies below the chord of `exp` between `0` and `t b`
(`Real.exp_mul_le_add_mul` on `[0, b]`). -/
theorem chord_le_one_of_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) (t : ℝ) :
    (b * exp (t * a) - a * exp (t * b)) / (b - a) ≤ 1 := by
  have hb : 0 < b := ha.trans hab
  have h := exp_mul_le_add_mul hb ⟨ha.le, hab.le⟩ t
  rw [div_le_one (sub_pos.2 hab)]
  simp only [mul_zero, exp_zero, zero_mul, sub_zero, mul_one, div_self hb.ne'] at h
  have hcancel : (exp (t * b) - 1) / b * a * b = (exp (t * b) - 1) * a := by
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left h hb.le]

/-- **Chord of an exponential.** For real `c₁`, `c₂` there is an affine function `t ↦ k₀ + k₁ t`
lying above `t ↦ exp (d t)` on `[c₁, c₂]` and below it outside `(c₁, c₂)`: the chord through the
two endpoints when `c₁ < c₂`, the tangent line at `c₁` when `c₁ = c₂`, and the zero function when
`c₂ < c₁`. -/
theorem exists_chord_exp_mul (d c₁ c₂ : ℝ) :
    ∃ k₀ k₁ : ℝ, ∀ t, (c₁ ≤ t → t ≤ c₂ → exp (d * t) ≤ k₀ + k₁ * t) ∧
      (t ≤ c₁ ∨ c₂ ≤ t → k₀ + k₁ * t ≤ exp (d * t)) := by
  rcases lt_or_ge c₂ c₁ with hc | hc
  · exact ⟨0, 0, fun t ↦ ⟨fun h₁ h₂ ↦ absurd (h₁.trans h₂) hc.not_ge, fun _ ↦ by
      simpa using (exp_pos _).le⟩⟩
  rcases hc.lt_or_eq with hc | rfl
  · set G : ℝ → ℝ := fun t ↦ exp (d * t)
    have hconv : ConvexOn ℝ Set.univ G := convexOn_exp.comp_linearMap (LinearMap.lsmul ℝ ℝ d)
    -- The three-point form of convexity, with non-strict inequalities.
    have h3 {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) (hxz : x < z) :
        (z - x) * G y ≤ (z - y) * G x + (y - x) * G z := by
      rcases hxy.lt_or_eq with hxy | rfl
      · rcases hyz.lt_or_eq with hyz | rfl
        · exact hconv.secant_mono_aux1 (Set.mem_univ x) (Set.mem_univ z) hxy hyz
        · nlinarith
      · nlinarith
    have hpos : 0 < c₂ - c₁ := by linarith
    -- On `[c₁, c₂]` this is the chord inequality `exp_mul_le_add_mul`.
    refine ⟨(c₂ * G c₁ - c₁ * G c₂) / (c₂ - c₁), (G c₂ - G c₁) / (c₂ - c₁),
      fun t ↦ ⟨fun h₁ h₂ ↦ exp_mul_le_add_mul hc ⟨h₁, h₂⟩ d, fun h ↦ ?_⟩⟩
    have key : ((c₂ * G c₁ - c₁ * G c₂) / (c₂ - c₁) + (G c₂ - G c₁) / (c₂ - c₁) * t) *
        (c₂ - c₁) = (c₂ - t) * G c₁ + (t - c₁) * G c₂ := by
      field_simp
      ring
    rw [← mul_le_mul_iff_of_pos_right hpos, key]
    rcases h with h | h
    · nlinarith [h3 h hc.le (h.trans_lt hc)]
    · nlinarith [h3 hc.le h (hc.trans_le h)]
  · refine ⟨exp (d * c₁) - d * exp (d * c₁) * c₁, d * exp (d * c₁), fun t ↦ ⟨fun h₁ h₂ ↦ ?_, ?_⟩⟩
    · obtain rfl := le_antisymm h₂ h₁
      linarith
    · intro _
      calc exp (d * c₁) - d * exp (d * c₁) * c₁ + d * exp (d * c₁) * t
          = exp (d * c₁) * (d * (t - c₁) + 1) := by ring
        _ ≤ exp (d * c₁) * exp (d * (t - c₁)) := by gcongr; exact add_one_le_exp _
        _ = exp (d * t) := by rw [← exp_add]; ring_nf

end Real
