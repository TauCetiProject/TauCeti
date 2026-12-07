/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Positive combinations of two exponentials

For exponents `β₁ < 0 < β₂` and real endpoints `c₁`, `c₂`, there are `A, B > 0` such that
`g t = A e^{β₁ t} + B e^{β₂ t}` has sublevel set `[c₁, c₂]` and strict sublevel set `(c₁, c₂)`.
These functions are the likelihood-ratio thresholds of two-sided tests in one-parameter
exponential families.

## Main results

* `Real.strictConvexOn_mul_exp_add_mul_exp`: for `A > 0`, `B ≥ 0` and `β₁ ≠ 0`, the function
  `A e^{β₁ t} + B e^{β₂ t}` is strictly convex.
* `Real.exists_mul_exp_add_mul_exp_le_one_iff`: for `β₁ < 0 < β₂` and real `c₁`, `c₂`
  there are `A, B > 0` with `A e^{β₁ t} + B e^{β₂ t} ≤ 1 ↔ t ∈ [c₁, c₂]` and the strict
  inequality equivalent to `t ∈ (c₁, c₂)`.

The construction is adapted from B. Braams, `lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>),
file `CKSD/Inference/IntervalTestConstruction.lean` (`exists_mul_exp_add_mul_exp_le_one_iff`).

## References

* M. J. Schervish, *Theory of Statistics*, Springer, 1995, Lemma 4.81, p. 248.
-/

public section

open Set

namespace Real

/-- A positive exponential with nonzero exponent makes the sum strictly convex. -/
theorem strictConvexOn_mul_exp_add_mul_exp {A B β₁ : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hβ₁ : β₁ ≠ 0) (β₂ : ℝ) :
    StrictConvexOn ℝ univ fun t ↦ A * exp (β₁ * t) + B * exp (β₂ * t) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hne : β₁ * x ≠ β₁ * y := fun he ↦ hxy (mul_left_cancel₀ hβ₁ he)
  have h₁ := strictConvexOn_exp.2 (mem_univ (β₁ * x)) (mem_univ (β₁ * y)) hne ha hb hab
  have h₂ := convexOn_exp.2 (mem_univ (β₂ * x)) (mem_univ (β₂ * y)) ha.le hb.le hab
  simp only [smul_eq_mul] at *
  have he (β : ℝ) : β * (a * x + b * y) = a * (β * x) + b * (β * y) := by ring
  rw [he β₁, he β₂]
  nlinarith [mul_lt_mul_of_pos_left h₁ hA, mul_le_mul_of_nonneg_left h₂ hB]

/-- Solve the two endpoint equations by the positive determinant of their exponential matrix. -/
private theorem exists_pos_mul_exp_add_mul_exp_eq_one {β₁ β₂ c₁ c₂ : ℝ}
    (hβ₁ : β₁ < 0) (hβ₂ : 0 < β₂) (hlt : c₁ < c₂) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      A * exp (β₁ * c₁) + B * exp (β₂ * c₁) = 1 ∧
      A * exp (β₁ * c₂) + B * exp (β₂ * c₂) = 1 := by
  set D := exp (β₁ * c₁) * exp (β₂ * c₂) - exp (β₂ * c₁) * exp (β₁ * c₂)
  have hD : 0 < D := by
    simp only [D, ← exp_add, sub_pos, exp_lt_exp]
    nlinarith
  set A := (exp (β₂ * c₂) - exp (β₂ * c₁)) / D
  set B := (exp (β₁ * c₁) - exp (β₁ * c₂)) / D
  have hA : 0 < A := div_pos (sub_pos.2 (exp_lt_exp.2 (by nlinarith))) hD
  have hB : 0 < B := div_pos (sub_pos.2 (exp_lt_exp.2 (by nlinarith))) hD
  have hg₁ : A * exp (β₁ * c₁) + B * exp (β₂ * c₁) = 1 := by
    simp only [A, B]; field_simp; simp only [D]; ring_nf
  have hg₂ : A * exp (β₁ * c₂) + B * exp (β₂ * c₂) = 1 := by
    simp only [A, B]; field_simp; simp only [D]; ring_nf
  exact ⟨A, B, hA, hB, hg₁, hg₂⟩

/-- Strict convexity turns the two interpolated endpoint values into exact sublevel sets. -/
private theorem exists_mul_exp_add_mul_exp_le_one_iff_of_lt {β₁ β₂ c₁ c₂ : ℝ}
    (hβ₁ : β₁ < 0) (hβ₂ : 0 < β₂) (hlt : c₁ < c₂) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ t,
      (A * exp (β₁ * t) + B * exp (β₂ * t) ≤ 1 ↔ t ∈ Icc c₁ c₂) ∧
      (A * exp (β₁ * t) + B * exp (β₂ * t) < 1 ↔ t ∈ Ioo c₁ c₂) := by
  obtain ⟨A, B, hA, hB, hg₁, hg₂⟩ := exists_pos_mul_exp_add_mul_exp_eq_one hβ₁ hβ₂ hlt
  have hconv := strictConvexOn_mul_exp_add_mul_exp hA hB.le hβ₁.ne β₂
  have hinside {t : ℝ} (ht : t ∈ Ioo c₁ c₂) :
      A * exp (β₁ * t) + B * exp (β₂ * t) < 1 := by
    simpa only [hg₁, hg₂, max_self] using
      hconv.lt_on_openSegment (mem_univ c₁) (mem_univ c₂) hlt.ne
        (by rwa [openSegment_eq_Ioo hlt])
  have houtside {t : ℝ} (ht : t ∉ Icc c₁ c₂) :
      1 < A * exp (β₁ * t) + B * exp (β₂ * t) := by
    simp only [mem_Icc, not_and_or, not_le] at ht
    rcases ht with ht | ht
    · have h := hconv.lt_on_openSegment (mem_univ t) (mem_univ c₂)
        (ht.trans hlt).ne (by rw [openSegment_eq_Ioo (ht.trans hlt)]; exact ⟨ht, hlt⟩)
      rw [hg₁, hg₂] at h
      exact (lt_max_iff.mp h).resolve_right (lt_irrefl _)
    · have h := hconv.lt_on_openSegment (mem_univ c₁) (mem_univ t)
        (hlt.trans ht).ne (by rw [openSegment_eq_Ioo (hlt.trans ht)]; exact ⟨hlt, ht⟩)
      rw [hg₁, hg₂] at h
      exact (lt_max_iff.mp h).resolve_left (lt_irrefl _)
  refine ⟨A, B, hA, hB, fun t ↦ ⟨⟨fun h ↦ by_contra fun ht ↦ (houtside ht).not_ge h,
    fun ht ↦ ?_⟩, ⟨fun h ↦ ?_, hinside⟩⟩⟩
  · simpa only [hg₁, hg₂, max_self] using hconv.convexOn.le_on_segment
      (mem_univ c₁) (mem_univ c₂) (by rwa [segment_eq_Icc hlt.le])
  · by_contra ht
    simp only [mem_Ioo, not_and_or, not_lt] at ht
    rcases ht with ht | ht
    · rcases ht.lt_or_eq with ht | rfl
      · exact (houtside (fun h ↦ ht.not_ge h.1)).not_gt h
      · exact hg₁.not_lt h
    · rcases ht.lt_or_eq with ht | rfl
      · exact (houtside (fun h ↦ ht.not_ge h.2)).not_gt h
      · exact hg₂.not_lt h

/-- The Jensen weights make the coincident endpoint the unique minimum, of value one. -/
private theorem exists_mul_exp_add_mul_exp_le_one_iff_self {β₁ β₂ : ℝ}
    (hβ₁ : β₁ < 0) (hβ₂ : 0 < β₂) (c₁ : ℝ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ t,
      (A * exp (β₁ * t) + B * exp (β₂ * t) ≤ 1 ↔ t ∈ Icc c₁ c₁) ∧
      (A * exp (β₁ * t) + B * exp (β₂ * t) < 1 ↔ t ∈ Ioo c₁ c₁) := by
  -- Jensen weights have zero weighted exponent, so the coincident endpoint is the minimum.
  have hd : 0 < β₂ - β₁ := by linarith
  set p := β₂ / (β₂ - β₁)
  set q := -β₁ / (β₂ - β₁)
  have hp : 0 < p := div_pos hβ₂ hd
  have hq : 0 < q := div_pos (by linarith) hd
  have hpq : p + q = 1 := by simp only [p, q]; field_simp; ring
  have hpq0 : p * β₁ + q * β₂ = 0 := by simp only [p, q]; field_simp; ring
  have hval : p * exp (-(β₁ * c₁)) * exp (β₁ * c₁) +
      q * exp (-(β₂ * c₁)) * exp (β₂ * c₁) = 1 := by
    rw [mul_assoc, mul_assoc, ← exp_add, ← exp_add]
    simpa using hpq
  have hstrict {t : ℝ} (ht : t ≠ c₁) : 1 <
      p * exp (-(β₁ * c₁)) * exp (β₁ * t) +
        q * exp (-(β₂ * c₁)) * exp (β₂ * t) := by
    have hne : β₁ * (t - c₁) ≠ β₂ * (t - c₁) := by
      intro he
      have : β₁ = β₂ := mul_right_cancel₀ (sub_ne_zero.mpr ht) he
      linarith
    have h := strictConvexOn_exp.2 (mem_univ (β₁ * (t - c₁)))
      (mem_univ (β₂ * (t - c₁))) hne hp hq hpq
    simp only [smul_eq_mul] at h
    have h0 : p * (β₁ * (t - c₁)) + q * (β₂ * (t - c₁)) = 0 := by
      linear_combination (t - c₁) * hpq0
    rw [h0, exp_zero] at h
    have he (β : ℝ) : -(β * c₁) + β * t = β * (t - c₁) := by ring
    simpa only [mul_assoc, ← exp_add, he] using h
  refine ⟨p * exp (-(β₁ * c₁)), q * exp (-(β₂ * c₁)),
    mul_pos hp (exp_pos _), mul_pos hq (exp_pos _), fun t ↦ ?_⟩
  by_cases ht : t = c₁
  · subst t
    simp [hval]
  · have h := hstrict ht
    simp [not_le_of_gt h, not_lt_of_ge (le_of_lt h), ht]

/-- **Two-sided exponential thresholds.** For `β₁ < 0 < β₂` and any endpoints, positive
coefficients give sublevel set `[c₁, c₂]` and strict sublevel set `(c₁, c₂)`. -/
theorem exists_mul_exp_add_mul_exp_le_one_iff {β₁ β₂ : ℝ} (hβ₁ : β₁ < 0) (hβ₂ : 0 < β₂)
    (c₁ c₂ : ℝ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ t,
      (A * exp (β₁ * t) + B * exp (β₂ * t) ≤ 1 ↔ t ∈ Icc c₁ c₂) ∧
      (A * exp (β₁ * t) + B * exp (β₂ * t) < 1 ↔ t ∈ Ioo c₁ c₂) := by
  rcases lt_trichotomy c₁ c₂ with hlt | heq | hgt
  · exact exists_mul_exp_add_mul_exp_le_one_iff_of_lt hβ₁ hβ₂ hlt
  · subst heq
    exact exists_mul_exp_add_mul_exp_le_one_iff_self hβ₁ hβ₂ c₁
  · -- The interval is empty; one exponential is at least one, and the other is positive.
    refine ⟨1, 1, one_pos, one_pos, fun t ↦ ?_⟩
    have h : 1 < exp (β₁ * t) + exp (β₂ * t) := by
      rcases le_total t 0 with ht | ht
      · nlinarith [one_le_exp (by nlinarith : 0 ≤ β₁ * t), exp_pos (β₂ * t)]
      · nlinarith [one_le_exp (by nlinarith : 0 ≤ β₂ * t), exp_pos (β₁ * t)]
    simp only [one_mul, Icc_eq_empty_of_lt hgt, Ioo_eq_empty_of_le hgt.le,
      mem_empty_iff_false, iff_false]
    exact ⟨not_le_of_gt h, not_lt_of_ge (le_of_lt h)⟩

end Real
