/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Set.Countable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Level sets of first-order trigonometric polynomials

A real combination `a cos x + b sin x` is a single shifted cosine: with `z = a + b i`,

`a cos x + b sin x = ‖z‖ cos (x - arg z)`

(`Real.mul_cos_add_mul_sin_eq_norm_mul_cos_sub_arg`), the harmonic addition formula. Each level
set of `cos` is a union of two cosets of `2πℤ`, so it is countable (`Real.countable_setOf_cos_eq`),
hence a Lebesgue null set (`Real.volume_setOf_cos_eq`; almost everywhere, `Real.ae_cos_ne`),
and each level set of `a cos x + b sin x` is countable unless `a = b = 0`
(`Real.countable_setOf_mul_cos_add_mul_sin_eq`). In particular `sin x ≠ c` for almost every `x`
(`Real.ae_sin_ne`). Likewise each level set of `cot` (including its poles at `c = 0` under
totalized division) is countable (`Real.countable_setOf_cot_eq`), so `cot x ≠ c` almost
everywhere (`Real.ae_cot_ne`) and `cot (a * x) ≠ c` almost everywhere for `a ≠ 0`
(`Real.ae_cot_mul_ne`). Since an interval of positive length is uncountable, the complement of
such a level set, or of a countable union of them, is dense.

This is the form in which a one-parameter family of `2 × 2` matrices such as `θ ↦ R(θ) A`, with
`R(θ)` a rotation, has trace avoiding a prescribed countable set of values for all but countably
many parameters.

Unless `a = b = 0`, the function `a cos x + b sin x` has exactly two zeros in `[0, 2π)`
(`Real.encard_setOf_mul_cos_add_mul_sin_eq_zero`).
-/

public section

open Complex Set

namespace Real

/-- **Harmonic addition.** A real combination of `cos x` and `sin x` is a shifted multiple of
`cos`: `a cos x + b sin x = ‖a + b i‖ cos (x - arg (a + b i))`. -/
theorem mul_cos_add_mul_sin_eq_norm_mul_cos_sub_arg (a b x : ℝ) :
    a * cos x + b * sin x = ‖(a + b * I : ℂ)‖ * cos (x - arg (a + b * I)) := by
  have hcos := norm_mul_cos_arg (a + b * I : ℂ)
  have hsin := norm_mul_sin_arg (a + b * I : ℂ)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add] at hcos hsin
  rw [cos_sub]
  linear_combination (-cos x) * hcos - sin x * hsin

/-- **The level sets of `cos` are countable**: `cos x = c` only on the two cosets
`±arccos c + 2πℤ`, and nowhere if `|c| > 1`. -/
theorem countable_setOf_cos_eq (c : ℝ) : {x : ℝ | cos x = c}.Countable := by
  refine ((countable_range fun k : ℤ ↦ 2 * k * π + arccos c).union
    (countable_range fun k : ℤ ↦ 2 * k * π - arccos c)).mono ?_
  intro x (hx : cos x = c)
  have hc : cos (arccos c) = cos x := by
    rw [cos_arccos (hx ▸ neg_one_le_cos x) (hx ▸ cos_le_one x), hx]
  obtain ⟨k, hk | hk⟩ := cos_eq_cos_iff.1 hc
  · exact .inl ⟨k, hk.symm⟩
  · exact .inr ⟨k, hk.symm⟩

/-- **The level sets of `cos` are null sets**, being countable. -/
theorem volume_setOf_cos_eq (c : ℝ) : MeasureTheory.volume {x : ℝ | cos x = c} = 0 :=
  (countable_setOf_cos_eq c).measure_zero _

/-- Almost every `x` has `cos x ≠ c`, since the level set `{x | cos x = c}` is null. -/
theorem ae_cos_ne (c : ℝ) : ∀ᵐ x : ℝ, cos x ≠ c := by
  simpa only [MeasureTheory.ae_iff, ne_eq, not_not] using volume_setOf_cos_eq c

/-- **The level sets of `a cos x + b sin x` are countable** unless `a = b = 0`. -/
theorem countable_setOf_mul_cos_add_mul_sin_eq {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (c : ℝ) :
    {x : ℝ | a * cos x + b * sin x = c}.Countable := by
  set z : ℂ := a + b * I
  have hz : ‖z‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    intro h
    have hre := congrArg re h
    have him := congrArg im h
    simp [z] at hre him
    tauto
  -- On the level set, `cos (x - arg z) = c / ‖z‖`, and `x ↦ x - arg z` is injective.
  refine ((countable_setOf_cos_eq (c / ‖z‖)).preimage (sub_left_injective (b := arg z))).mono ?_
  intro x (hx : a * cos x + b * sin x = c)
  rw [mul_cos_add_mul_sin_eq_norm_mul_cos_sub_arg] at hx
  simp only [mem_preimage, mem_ofPred_eq]
  rw [eq_div_iff hz, ← hx, mul_comm]

/-- Almost every `x` has `sin x ≠ c`, since the level set `{x | sin x = c}` is countable. -/
theorem ae_sin_ne (c : ℝ) : ∀ᵐ x : ℝ, sin x ≠ c := by
  simpa using (countable_setOf_mul_cos_add_mul_sin_eq (a := 0) (.inr one_ne_zero) c).ae_notMem
    MeasureTheory.volume

/-- **The level sets of `Real.cot` are countable** (including its poles at `c = 0` under
totalized division). -/
theorem countable_setOf_cot_eq (c : ℝ) : {x : ℝ | cot x = c}.Countable := by
  have hsin : {x : ℝ | sin x = 0}.Countable := by
    simpa using countable_setOf_mul_cos_add_mul_sin_eq (a := 0) (.inr one_ne_zero) 0
  refine ((countable_setOf_mul_cos_add_mul_sin_eq (a := 1) (b := -c)
    (.inl one_ne_zero) 0).union hsin).mono fun x hx ↦ ?_
  by_cases hs : sin x = 0
  · exact .inr hs
  · left
    have hx' : cos x = c * sin x := by
      rwa [mem_ofPred_eq, cot_eq_cos_div_sin, div_eq_iff hs] at hx
    change 1 * cos x + (-c) * sin x = 0
    linarith

/-- Almost every `x : ℝ` satisfies `cot x ≠ c`, since the level set `{x | cot x = c}` is
countable. -/
theorem ae_cot_ne (c : ℝ) : ∀ᵐ x : ℝ, cot x ≠ c :=
  (countable_setOf_cot_eq c).ae_notMem MeasureTheory.volume

/-- For `a ≠ 0`, almost every `x : ℝ` satisfies `cot (a * x) ≠ c`. -/
theorem ae_cot_mul_ne {a : ℝ} (ha : a ≠ 0) (c : ℝ) : ∀ᵐ x : ℝ, cot (a * x) ≠ c :=
  ((countable_setOf_cot_eq c).preimage (mul_right_injective₀ ha)).ae_notMem MeasureTheory.volume

/-- The function `a cos t + b sin t` vanishes at some point of `[0, π)`. -/
theorem exists_mem_Ico_mul_cos_add_mul_sin_eq_zero (a b : ℝ) :
    ∃ t ∈ Ico 0 π, a * cos t + b * sin t = 0 := by
  obtain rfl | ha := eq_or_ne a 0
  · exact ⟨0, ⟨le_rfl, pi_pos⟩, by simp⟩
  have hf : ContinuousOn (fun t ↦ a * cos t + b * sin t) (uIcc 0 π) := by fun_prop
  obtain ⟨t, ht, h0⟩ := intermediate_value_uIcc hf (show (0 : ℝ) ∈ _ by
    simp [mem_uIcc, le_total])
  rw [uIcc_of_le pi_pos.le] at ht
  refine ⟨t, ⟨ht.1, ht.2.lt_of_ne ?_⟩, h0⟩
  rintro rfl
  simp [ha] at h0

/-- If `a` and `b` are not both zero, then `a cos t + b sin t` has exactly two zeros in `[0, 2π)`.
-/
theorem encard_setOf_mul_cos_add_mul_sin_eq_zero {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    {t ∈ Ico 0 (2 * π) | a * cos t + b * sin t = 0}.encard = 2 := by
  obtain ⟨s, ⟨hs0, hsπ⟩, hs⟩ := exists_mem_Ico_mul_cos_add_mul_sin_eq_zero a b
  have hset : {t ∈ Ico 0 (2 * π) | a * cos t + b * sin t = 0} = {s, s + π} := by
    ext t
    simp only [mem_ofPred_eq, mem_Ico, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨ht0, ht⟩, h⟩
      -- Two zeros differ by a zero of the sine, because `(a, b) ≠ 0`.
      have hsin : sin (t - s) = 0 := by
        rw [sin_sub]
        rcases hab with ha | hb
        · exact mul_left_cancel₀ ha (by linear_combination sin t * hs - sin s * h)
        · exact mul_left_cancel₀ hb (by linear_combination cos s * h - cos t * hs)
      obtain hts | hts := lt_or_ge (t - s) π
      · left
        linarith [(sin_eq_zero_iff_of_lt_of_lt (by linarith) hts).1 hsin]
      · right
        have hsin' : sin (t - s - π) = 0 := by rw [sin_sub_pi, hsin, neg_zero]
        linarith [(sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 hsin']
    · rintro (rfl | rfl)
      · exact ⟨⟨hs0, by linarith⟩, hs⟩
      · refine ⟨⟨by positivity, by linarith⟩, ?_⟩
        rw [cos_add_pi, sin_add_pi]
        linear_combination -hs
  rw [hset, encard_pair (by simp [pi_ne_zero])]

end Real
