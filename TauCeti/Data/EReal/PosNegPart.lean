/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.EReal.Operations

/-!
# Positive and negative parts of extended reals, with values in `ℝ≥0∞`

The positive and negative parts of `x : EReal`, seen as elements of `ℝ≥0∞`, are `x.toENNReal` and
`(-x).toENNReal`. This file relates them to the differences `u - v` with `u v : ℝ≥0∞`, computed in
`EReal`: every extended real is such a difference, of its two parts, and the parts of an arbitrary
difference `u - v` satisfy the identity `(u - v)⁺ + v = (u - v)⁻ + u` and the bounds `(u - v)⁺ ≤ u`
and `(u - v)⁻ ≤ v`, all of which also hold for `u = v = ∞`, where `u - v = ⊥`.

## Main statements

* `EReal.coe_toENNReal_sub_coe_toENNReal_neg`: an extended real is the difference of its parts;
* `EReal.toENNReal_coe_sub_coe_add`: `(u - v)⁺ + v = (u - v)⁻ + u`;
* `EReal.toENNReal_neg_le_toENNReal_neg_add_add`: `x⁻ ≤ (x + y)⁻ + y⁺`;
* `EReal.toENNReal_neg_add_le`: `(x + y)⁻ ≤ x⁻ + y⁻`;
* `EReal.coe_ennreal_sub_eq_coe_ennreal_sub_of_add_eq_add`: an equation `a + d = c + b` in `ℝ≥0∞`
  gives `a - c = b - d` in `EReal`, if `a` and `b`, or `c` and `d`, are finite.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2025 Gaëtan Serré:
file `Statlib/ForMathlib/EReal.lean` by Gaëtan Serré, declarations
`coe_toENNReal_sub_coe_toENNReal_neg`, `toENNReal_neg_le_toENNReal_neg_add_add_toENNReal`,
`neg_coe_ennreal_sub`, `toENNReal_coe_ennreal_sub_le`, `toENNReal_neg_coe_ennreal_sub_le`,
`toENNReal_coe_ennreal_sub_add`, `coe_ennreal_sub_eq_of_add_eq`, `coe_ennreal_sub_eq_of_add_eq'`;
that file is adapted from testing-lower-bounds
(https://github.com/RemyDegenne/testing-lower-bounds).
-/

public section

open scoped ENNReal

namespace EReal

/-- An extended real is the difference of its positive and negative parts, seen as elements of
`ℝ≥0∞`. -/
@[simp]
theorem coe_toENNReal_sub_coe_toENNReal_neg (x : EReal) :
    (x.toENNReal : EReal) - (-x).toENNReal = x := by
  rcases le_total x 0 with h | h <;> simp [h]

/-- The negative parts satisfy `x⁻ ≤ (x + y)⁻ + y⁺`: adding `y` lowers the negative part of `x` by
at most the positive part of `y`. -/
theorem toENNReal_neg_le_toENNReal_neg_add_add (x y : EReal) :
    (-x).toENNReal ≤ (-(x + y)).toENNReal + y.toENNReal := by
  induction y with
  | bot | top => simp
  | coe b =>
    calc (-x).toENNReal = (-(x + b) + b).toENNReal := by
          rw [EReal.neg_add (.inr (coe_ne_top b)) (.inr (coe_ne_bot b)), EReal.sub_add_cancel]
      _ ≤ (-(x + b)).toENNReal + (b : EReal).toENNReal := toENNReal_add_le

/-- The negative part of a sum is at most the sum of the negative parts. This is
`EReal.toENNReal_add_le` for `-x` and `-y`, but it also holds when `x + y` is of the form `⊤ + ⊥`,
where `-(x + y) ≠ -x + -y`. -/
theorem toENNReal_neg_add_le (x y : EReal) :
    (-(x + y)).toENNReal ≤ (-x).toENNReal + (-y).toENNReal := by
  by_cases h₁ : x = ⊥ ∧ y = ⊤
  · simp [h₁]
  by_cases h₂ : x = ⊤ ∧ y = ⊥
  · simp [h₂]
  rw [EReal.neg_add (not_and_or.1 h₁) (not_and_or.1 h₂), sub_eq_add_neg]
  exact toENNReal_add_le

/-- The positive part of `-u` vanishes, for `u : ℝ≥0∞`. The high priority makes `simp` use this
lemma before `EReal.toENNReal_of_ne_top`, which would give `ENNReal.ofReal (-u.toReal)`. -/
@[simp high]
theorem toENNReal_neg_coe_ennreal (u : ℝ≥0∞) : (-(u : EReal)).toENNReal = 0 :=
  toENNReal_of_nonpos (EReal.neg_le_zero.2 (coe_ennreal_nonneg u))

/-- Negating a difference of two elements of `ℝ≥0∞` exchanges them, unless both are `∞`. -/
theorem neg_coe_ennreal_sub_coe_ennreal {u v : ℝ≥0∞} (h : u ≠ ∞ ∨ v ≠ ∞) :
    -((u : EReal) - v) = v - u := by
  rw [EReal.neg_sub (.inl (by simp)) (by simpa using h), add_comm, ← sub_eq_add_neg]

/-- The positive part of `u - v` is at most `u`, for `u v : ℝ≥0∞`. -/
theorem toENNReal_coe_sub_coe_le (u v : ℝ≥0∞) : ((u : EReal) - v).toENNReal ≤ u := by
  simp [toENNReal_sub (coe_ennreal_nonneg _)]

/-- The negative part of `u - v` is at most `v`, for `u v : ℝ≥0∞`. -/
theorem toENNReal_neg_coe_sub_coe_le (u v : ℝ≥0∞) : (-((u : EReal) - v)).toENNReal ≤ v := by
  rcases eq_or_ne v ∞ with rfl | hv
  · exact le_top
  · rw [neg_coe_ennreal_sub_coe_ennreal (.inr hv)]
    exact toENNReal_coe_sub_coe_le v u

/-- For `u v : ℝ≥0∞`, the positive and negative parts of `u - v` satisfy
`(u - v)⁺ + v = (u - v)⁻ + u`. -/
theorem toENNReal_coe_sub_coe_add (u v : ℝ≥0∞) :
    ((u : EReal) - v).toENNReal + v = (-((u : EReal) - v)).toENNReal + u := by
  by_cases h : u = ∞ ∧ v = ∞
  · obtain ⟨rfl, rfl⟩ := h
    simp
  rw [neg_coe_ennreal_sub_coe_ennreal (not_and_or.1 h), toENNReal_sub (coe_ennreal_nonneg _),
    toENNReal_sub (coe_ennreal_nonneg _)]
  simp [tsub_add_eq_max, max_comm]

/-- An equation `a + d = c + b` in `ℝ≥0∞` can be rearranged to `a - c = b - d` in `EReal`, provided
that `a` and `b` are finite, or that `c` and `d` are. -/
theorem coe_ennreal_sub_eq_coe_ennreal_sub_of_add_eq_add {a b c d : ℝ≥0∞} (h : a + d = c + b)
    (hfin : (a ≠ ∞ ∧ b ≠ ∞) ∨ (c ≠ ∞ ∧ d ≠ ∞)) : (a : EReal) - c = b - d := by
  -- It suffices to treat finite `c` and `d`: negating the equation exchanges the two cases.
  suffices H : ∀ {a b c d : ℝ≥0∞}, a + d = c + b → c ≠ ∞ → d ≠ ∞ → (a : EReal) - c = b - d by
    rcases hfin with ⟨ha, hb⟩ | ⟨hc, hd⟩
    · rw [← neg_coe_ennreal_sub_coe_ennreal (.inr ha), ← neg_coe_ennreal_sub_coe_ennreal (.inr hb),
        H h.symm ha hb]
    · exact H h hc hd
  intro a b c d h hc hd
  lift c to NNReal using hc
  lift d to NNReal using hd
  induction a with
  | top =>
    obtain rfl : b = ∞ := by simpa [eq_comm] using h
    simp
  | coe a =>
    lift b to NNReal using fun hb ↦ by simp [hb] at h
    have h' : (a : ℝ) + d = c + b := by exact_mod_cast h
    simp only [coe_nnreal_eq_coe_real, ← coe_sub]
    exact_mod_cast (by linarith : (a : ℝ) - c = b - d)

end EReal
