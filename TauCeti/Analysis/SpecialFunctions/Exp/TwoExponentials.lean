/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Positive combinations of two exponentials

For exponents `β₁ < 0 < β₂` the function `g t = A e^{β₁ t} + B e^{β₂ t}` with `A, B > 0` is
strictly convex and tends to `+∞` in both directions, so its sublevel set `{g ≤ 1}` is a closed
interval. Conversely every closed interval `[c₁, c₂]` arises this way: for `c₁ < c₂` the constants
solve `g c₁ = g c₂ = 1`, and for `c₁ = c₂` they make `g` tangent to `1` at `c₁`. These functions are
the likelihood-ratio thresholds of two-sided tests in one-parameter exponential families.

## Main results

* `Real.exists_mul_exp_add_mul_exp_le_one_of_mem_Icc`: for `β₁ < 0 < β₂` and real `c₁`, `c₂`
  there are `A, B > 0` with `A e^{β₁ t} + B e^{β₂ t} ≤ 1` on `[c₁, c₂]` and `≥ 1` off
  `(c₁, c₂)`.

The construction is adapted from B. Braams, `lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>),
file `CKSD/Inference/IntervalTestConstruction.lean` (`exists_mul_exp_add_mul_exp_le_one_iff`).

## References

* M. J. Schervish, *Theory of Statistics*, Springer, 1995, Lemma 4.81, p. 248.
-/

public section

open Set

namespace Real

/-- Convexity of `t ↦ A e^{β₁ t} + B e^{β₂ t}` for `A, B ≥ 0`, in two-point form. -/
private theorem mul_exp_add_mul_exp_convex {A B β₁ β₂ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (x y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    A * exp (β₁ * (a * x + b * y)) + B * exp (β₂ * (a * x + b * y)) ≤
      a * (A * exp (β₁ * x) + B * exp (β₂ * x)) + b * (A * exp (β₁ * y) + B * exp (β₂ * y)) := by
  have key (β : ℝ) : exp (β * (a * x + b * y)) ≤ a * exp (β * x) + b * exp (β * y) := by
    have := convexOn_exp.2 (mem_univ (β * x)) (mem_univ (β * y)) ha hb hab
    simp only [smul_eq_mul] at this
    calc exp (β * (a * x + b * y)) = exp (a * (β * x) + b * (β * y)) := by ring_nf
      _ ≤ _ := this
  nlinarith [mul_le_mul_of_nonneg_left (key β₁) hA, mul_le_mul_of_nonneg_left (key β₂) hB]

/-- A convex function equal to `1` at `c₁ < c₂` is at most `1` on `[c₁, c₂]` and at least `1`
off `(c₁, c₂)`. -/
private theorem sublevel_of_convex_of_eq_one {g : ℝ → ℝ}
    (hconv : ∀ x y a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → g (a * x + b * y) ≤ a * g x + b * g y)
    {c₁ c₂ : ℝ} (hlt : c₁ < c₂) (hg₁ : g c₁ = 1) (hg₂ : g c₂ = 1) (t : ℝ) :
    (t ∈ Icc c₁ c₂ → g t ≤ 1) ∧ (t ∉ Ioo c₁ c₂ → 1 ≤ g t) := by
  have hd : 0 < c₂ - c₁ := sub_pos.2 hlt
  refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
  · have h := hconv c₁ c₂ ((c₂ - t) / (c₂ - c₁)) ((t - c₁) / (c₂ - c₁))
      (div_nonneg (by linarith [ht.2]) hd.le) (div_nonneg (by linarith [ht.1]) hd.le)
      (by field_simp; ring)
    have ht' : (c₂ - t) / (c₂ - c₁) * c₁ + (t - c₁) / (c₂ - c₁) * c₂ = t := by
      field_simp; ring
    rw [ht', hg₁, hg₂] at h
    calc g t ≤ _ := h
      _ = 1 := by field_simp; ring
  · simp only [mem_Ioo, not_and_or, not_lt] at ht
    rcases ht with ht | ht
    · rcases ht.lt_or_eq with ht | rfl
      · have hd' : 0 < c₂ - t := by linarith
        have h := hconv t c₂ ((c₂ - c₁) / (c₂ - t)) ((c₁ - t) / (c₂ - t))
          (div_nonneg hd.le hd'.le) (div_nonneg (by linarith) hd'.le) (by field_simp; ring)
        have ht' : (c₂ - c₁) / (c₂ - t) * t + (c₁ - t) / (c₂ - t) * c₂ = c₁ := by
          field_simp; ring
        rw [ht', hg₁, hg₂] at h
        have ha : 0 < (c₂ - c₁) / (c₂ - t) := div_pos hd hd'
        have hsum : (c₂ - c₁) / (c₂ - t) + (c₁ - t) / (c₂ - t) = 1 := by field_simp; ring
        nlinarith
      · exact hg₁.ge
    · rcases ht.lt_or_eq with ht | rfl
      · have hd' : 0 < t - c₁ := by linarith
        have h := hconv c₁ t ((t - c₂) / (t - c₁)) ((c₂ - c₁) / (t - c₁))
          (div_nonneg (by linarith) hd'.le) (div_nonneg hd.le hd'.le) (by field_simp; ring)
        have ht' : (t - c₂) / (t - c₁) * c₁ + (c₂ - c₁) / (t - c₁) * t = c₂ := by
          field_simp; ring
        rw [ht', hg₁, hg₂] at h
        have hb : 0 < (c₂ - c₁) / (t - c₁) := div_pos hd hd'
        have hsum : (t - c₂) / (t - c₁) + (c₂ - c₁) / (t - c₁) = 1 := by field_simp; ring
        nlinarith
      · exact hg₂.ge

/-- **Two-sided exponential thresholds.** For exponents `β₁ < 0 < β₂` and real `c₁`, `c₂` there
are `A, B > 0` such that `g t = A e^{β₁ t} + B e^{β₂ t}` satisfies `g ≤ 1` on `[c₁, c₂]` and
`g ≥ 1` off `(c₁, c₂)`. For `c₁ < c₂` the constants solve `g c₁ = g c₂ = 1`; for `c₁ = c₂` they
make `g` tangent to `1` at `c₁`; for `c₂ < c₁` the interval is empty and `A = B = 1`. -/
theorem exists_mul_exp_add_mul_exp_le_one_of_mem_Icc {β₁ β₂ : ℝ} (hβ₁ : β₁ < 0) (hβ₂ : 0 < β₂)
    (c₁ c₂ : ℝ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ t,
      (t ∈ Icc c₁ c₂ → A * exp (β₁ * t) + B * exp (β₂ * t) ≤ 1) ∧
      (t ∉ Ioo c₁ c₂ → 1 ≤ A * exp (β₁ * t) + B * exp (β₂ * t)) := by
  rcases lt_trichotomy c₁ c₂ with hlt | heq | hgt
  · set D := exp (β₁ * c₁) * exp (β₂ * c₂) - exp (β₂ * c₁) * exp (β₁ * c₂)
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
    refine ⟨A, B, hA, hB, sublevel_of_convex_of_eq_one
      (fun x y a b ↦ mul_exp_add_mul_exp_convex hA.le hB.le x y a b) hlt hg₁ hg₂⟩
  · subst heq
    have hd : 0 < β₂ - β₁ := by linarith
    set p := β₂ / (β₂ - β₁)
    set q := -β₁ / (β₂ - β₁)
    have hp : 0 < p := div_pos hβ₂ hd
    have hq : 0 < q := div_pos (by linarith) hd
    have hpq : p + q = 1 := by simp only [p, q]; field_simp; ring
    have hpq0 : p * β₁ + q * β₂ = 0 := by simp only [p, q]; field_simp; ring
    refine ⟨p * exp (-(β₁ * c₁)), q * exp (-(β₂ * c₁)), by positivity, by positivity,
      fun t ↦ ⟨fun ht ↦ ?_, fun _ ↦ ?_⟩⟩
    · obtain rfl : t = c₁ := le_antisymm ht.2 ht.1
      rw [mul_assoc, mul_assoc, ← exp_add, ← exp_add]
      simp [hpq]
    · have := convexOn_exp.2 (mem_univ (β₁ * (t - c₁))) (mem_univ (β₂ * (t - c₁))) hp.le hq.le
        hpq
      simp only [smul_eq_mul] at this
      have h0 : p * (β₁ * (t - c₁)) + q * (β₂ * (t - c₁)) = 0 := by
        linear_combination (t - c₁) * hpq0
      rw [h0, exp_zero] at this
      calc (1 : ℝ) ≤ _ := this
        _ = _ := by
          rw [mul_assoc, mul_assoc, ← exp_add, ← exp_add]
          ring_nf
  · -- The interval is empty: `e^{β₁ t} ≥ 1` for `t ≤ 0` and `e^{β₂ t} ≥ 1` for `t ≥ 0`.
    refine ⟨1, 1, one_pos, one_pos, fun t ↦ ⟨fun ht ↦ absurd (ht.1.trans ht.2) hgt.not_ge,
      fun _ ↦ ?_⟩⟩
    rcases le_total t 0 with ht | ht
    · nlinarith [one_le_exp (by nlinarith : 0 ≤ β₁ * t), exp_pos (β₂ * t)]
    · nlinarith [one_le_exp (by nlinarith : 0 ≤ β₂ * t), exp_pos (β₁ * t)]

end Real
