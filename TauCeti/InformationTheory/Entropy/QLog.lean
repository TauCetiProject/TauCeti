/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.MeasurableLogarithm
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The real `q`-logarithm and its functional equation

For a real parameter `q`, the **`q`-logarithm** (Tsallis logarithm) on `(0, ∞)` is defined by
`qLog q x = log x` when `q = 1` and `qLog q x = (x ^ (1 - q) - 1) / (1 - q)` when `q ≠ 1`.

The product law for `qLog` gives the converse in `qLog_functional_equation_iff`.
For the forward direction, a solution with `f 1 ≠ 0` is constant. When `f 1 = 0`,
`TauCeti.exists_eq_mul_log_or_rpow_of_map_mul_Ioi` already gives the logarithmic
and power alternatives. Rescaling the latter gives a multiple of `qLog (1 - r)`
for a nonzero exponent `r`.

The real function here is unrelated to `TauCeti.qLog`, which is minus the complex
variable times the logarithmic derivative of the multiplicative theta function.

## Main definitions

* `TauCeti.Entropy.qLog`: the real `q`-logarithm `ln_q(x)`.

## Main results

* `TauCeti.Entropy.qLog_mul`: `qLog q (x * y) = qLog q x + x ^ (1 - q) * qLog q y` for `x, y > 0`.
* `TauCeti.Entropy.qLog_div`: `qLog q (x / y) = y ^ (q - 1) * (qLog q x - qLog q y)` for `x, y > 0`.
* `TauCeti.Entropy.continuousOn_qLog`: continuity on `(0, ∞)`.
* `TauCeti.Entropy.qLog_functional_equation_iff`: characterization of measurable solutions of
  `f (x * y) = f x + g x * f y` on `(0, ∞)`.

## References

* T. Leinster, *Entropy and Diversity: The Axiomatic Approach*, Cambridge University Press, 2021,
  Section 1.3, equations (1.18)–(1.20) and Theorem 1.3.2.
-/

public section

open Set

namespace TauCeti.Entropy

/-! ### Definition and algebraic identities -/

/-- The **real `q`-logarithm** (Tsallis logarithm): `Real.log x` at `q = 1`, and
`(x ^ (1 - q) - 1) / (1 - q)` for `q ≠ 1`. -/
noncomputable def qLog (q x : ℝ) : ℝ :=
  if q = 1 then Real.log x else (x ^ (1 - q) - 1) / (1 - q)

/-- Unfolding lemma for `qLog`. -/
theorem qLog_def (q x : ℝ) :
    qLog q x = if q = 1 then Real.log x else (x ^ (1 - q) - 1) / (1 - q) := by
  rfl

/-- At `q = 1`, the `q`-logarithm is the natural logarithm. -/
@[simp]
theorem qLog_one_left (x : ℝ) : qLog 1 x = Real.log x := by
  simp [qLog_def]

/-- For `q ≠ 1`, `qLog q x = (x ^ (1 - q) - 1) / (1 - q)`. -/
theorem qLog_of_ne_one {q : ℝ} (hq : q ≠ 1) (x : ℝ) :
    qLog q x = (x ^ (1 - q) - 1) / (1 - q) := by
  simp [qLog_def, hq]

/-- For every `q`, `qLog q 1 = 0`. -/
@[simp]
theorem qLog_one_right (q : ℝ) : qLog q 1 = 0 := by
  by_cases hq : q = 1
  · simp [hq]
  · simp [qLog_of_ne_one hq]

/-- At `q = 0`, `qLog 0 x = x - 1`. -/
@[simp]
theorem qLog_zero_left (x : ℝ) : qLog 0 x = x - 1 := by
  rw [qLog_of_ne_one zero_ne_one]
  simp

/-- At `q = 2`, `qLog 2 x = 1 - x⁻¹` for all `x : ℝ`. -/
@[simp]
theorem qLog_two_left (x : ℝ) : qLog 2 x = 1 - x⁻¹ := by
  rw [qLog_of_ne_one (by norm_num)]
  have h1 : (1 - 2 : ℝ) = -1 := by norm_num
  rw [h1, Real.rpow_neg_one]
  ring

/-- **Product formula for the `q`-logarithm**: for all `q : ℝ` and `x, y > 0`,
`qLog q (x * y) = qLog q x + x ^ (1 - q) * qLog q y`. -/
theorem qLog_mul (q : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    qLog q (x * y) = qLog q x + x ^ (1 - q) * qLog q y := by
  by_cases hq : q = 1
  · subst hq
    simp [Real.log_mul hx.ne' hy.ne']
  · have hne : (1 - q : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
    rw [qLog_of_ne_one hq, qLog_of_ne_one hq, qLog_of_ne_one hq,
      Real.mul_rpow hx.le hy.le]
    field_simp [hne]
    ring

/-- **Quotient formula for the `q`-logarithm**: for `x, y > 0`,
`qLog q (x / y) = y ^ (q - 1) * (qLog q x - qLog q y)`. -/
theorem qLog_div (q : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    qLog q (x / y) = y ^ (q - 1) * (qLog q x - qLog q y) := by
  have h := qLog_mul q hy (div_pos hx hy)
  rw [mul_div_cancel₀ x hy.ne'] at h
  rw [h, add_sub_cancel_left, ← mul_assoc, ← Real.rpow_add hy,
    sub_add_sub_cancel, sub_self, Real.rpow_zero, one_mul]

/-- **Inverse formula for the `q`-logarithm**: for `x > 0`,
`qLog q x⁻¹ = -(x ^ (q - 1) * qLog q x)`. -/
theorem qLog_inv (q : ℝ) {x : ℝ} (hx : 0 < x) :
    qLog q x⁻¹ = -(x ^ (q - 1) * qLog q x) := by
  simpa using qLog_div q one_pos hx

/-- The `q`-logarithm is continuous on the positive half-line. -/
theorem continuousOn_qLog (q : ℝ) : ContinuousOn (qLog q) (Ioi 0) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  rcases eq_or_ne q 1 with rfl | hq
  · have he : qLog 1 = Real.log := funext qLog_one_left
    rw [he]
    exact Real.continuousAt_log (ne_of_gt hx)
  · have he : qLog q = fun z ↦ (z ^ (1 - q) - 1) / (1 - q) := funext (qLog_of_ne_one hq)
    rw [he]
    exact ((continuousAt_id.rpow_const (Or.inl (ne_of_gt hx))).sub_const _).div_const _

/-- For every `q : ℝ`, `qLog q` is strictly increasing on `(0, ∞)`. -/
theorem qLog_strictMonoOn (q : ℝ) : StrictMonoOn (qLog q) (Ioi 0) := by
  intro x hx y _ hxy
  rcases lt_trichotomy q 1 with hlt | rfl | hgt
  · have hpos : 0 < 1 - q := sub_pos.mpr hlt
    rw [qLog_of_ne_one hlt.ne, qLog_of_ne_one hlt.ne]
    exact div_lt_div_of_pos_right
      (sub_lt_sub_right (Real.rpow_lt_rpow hx.le hxy hpos) 1) hpos
  · simpa only [qLog_one_left] using Real.log_lt_log hx hxy
  · have hneg : 1 - q < 0 := sub_neg.mpr hgt
    rw [qLog_of_ne_one hgt.ne', qLog_of_ne_one hgt.ne', div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_neg_right
      (sub_lt_sub_right (Real.rpow_lt_rpow_of_neg hx hxy hneg) 1) (inv_lt_zero.mpr hneg)

/-- For `x > 0`, `qLog q x = 0` if and only if `x = 1`. -/
theorem qLog_eq_zero_iff (q : ℝ) {x : ℝ} (hx : 0 < x) : qLog q x = 0 ↔ x = 1 := by
  refine ⟨fun h ↦ (qLog_strictMonoOn q).injOn hx one_pos (h.trans (qLog_one_right q).symm), ?_⟩
  rintro rfl
  exact qLog_one_right q

/-! ### The functional equation -/

/-- **Characterization of the `q`-logarithm functional equation.** Let `f : ℝ → ℝ` be measurable on
`(0, ∞)`. There exists `g : ℝ → ℝ` such that `f (x * y) = f x + g x * f y` for all `x, y > 0` if
and only if on `(0, ∞)` either `f = c * qLog q` for some real `c, q`, or `f` is constant. -/
theorem qLog_functional_equation_iff {f : ℝ → ℝ}
    (hf : Measurable ((Ioi (0 : ℝ)).domRestrict f)) :
    (∃ g : ℝ → ℝ, ∀ x > 0, ∀ y > 0, f (x * y) = f x + g x * f y) ↔
      (∃ c q : ℝ, ∀ x > 0, f x = c * qLog q x) ∨ ∃ a : ℝ, ∀ x > 0, f x = a := by
  constructor
  · rintro ⟨g, hg⟩
    rcases eq_or_ne (f 1) 0 with hf1 | hf1
    · have he : ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ), f (x * y) = g x * f y + f x :=
        fun x hx y hy ↦ (hg x hx y hy).trans (add_comm _ _)
      rcases exists_eq_mul_log_or_rpow_of_map_mul_Ioi hf hf1 he with ⟨a, ha⟩ | ⟨r, a, ha⟩
      · exact .inl ⟨a, 1, fun x hx ↦ by simpa only [qLog_one_left] using ha x hx⟩
      rcases eq_or_ne r 0 with rfl | hr
      · exact .inr ⟨0, fun x hx ↦ by simp [ha x hx]⟩
      refine .inl ⟨a * r, 1 - r, fun x hx ↦ ?_⟩
      rw [ha x hx, qLog_of_ne_one (mt sub_eq_self.mp hr), sub_sub_cancel,
        mul_assoc, mul_div_cancel₀ _ hr]
    · have hg1 : g 1 = 0 := by
        have h := hg 1 one_pos 1 one_pos
        rw [one_mul] at h
        exact (mul_eq_zero.mp (left_eq_add.mp h)).resolve_right hf1
      exact .inr ⟨f 1, fun x hx ↦ by simpa [hg1] using hg 1 one_pos x hx⟩
  · rintro (⟨c, q, hcq⟩ | ⟨a, ha⟩)
    · refine ⟨fun x ↦ x ^ (1 - q), fun x hx y hy ↦ ?_⟩
      rw [hcq (x * y) (mul_pos hx hy), hcq x hx, hcq y hy, qLog_mul q hx hy]
      ring
    · exact ⟨fun _ ↦ 0, fun x hx y hy ↦ by simp [ha (x * y) (mul_pos hx hy), ha x hx]⟩

end TauCeti.Entropy
