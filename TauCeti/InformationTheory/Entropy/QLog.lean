/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# The real `q`-logarithm and its functional equation

For a real parameter `q`, the **`q`-logarithm** (Tsallis logarithm) on `(0, ∞)` is defined by
`qLog q x = log x` when `q = 1` and `qLog q x = (x ^ (1 - q) - 1) / (1 - q)` when `q ≠ 1`.

This file establishes the algebraic identities of `qLog` and solves the associated measurable
functional equations on `(0, ∞)`:

* **Algebraic identities** (`qLog_one_right`, `qLog_mul`, `qLog_inv`, `qLog_div`,
  `qLog_strictMonoOn`): for `x, y > 0`, `qLog q (x * y) = qLog q x + x ^ (1 - q) * qLog q y` and
  `qLog q (x / y) = y ^ (q - 1) * (qLog q x - qLog q y)`.
* **Logarithmic and power equations on `(0, ∞)`** (`exists_eq_mul_log_of_map_mul_Ioi`,
  `exists_eq_rpow_of_map_mul_Ioi`): measurable homomorphisms `(0, ∞) → ℝ` (additive) and
  `(0, ∞) → (0, ∞)` (multiplicative) are precisely `c * log x` and `x ^ t`.
* **The `q`-logarithm functional equation** (`qLog_functional_equation_iff`): a measurable function
  `f : ℝ → ℝ` on `(0, ∞)` admits a function `g` with `f (x * y) = f x + g x * f y` for all
  `x, y > 0` if and only if on `(0, ∞)` either `f = c * qLog q` for some real `c, q`, or `f` is
  constant.

The definition lives in the `TauCeti.Entropy` namespace to avoid colliding with the complex
multiplicative-theta function `TauCeti.qLog`.

## Main definitions

* `TauCeti.Entropy.qLog`: the real `q`-logarithm `ln_q(x)`.

## Main results

* `TauCeti.Entropy.qLog_mul`: `qLog q (x * y) = qLog q x + x ^ (1 - q) * qLog q y` for `x, y > 0`.
* `TauCeti.Entropy.qLog_div`: `qLog q (x / y) = y ^ (q - 1) * (qLog q x - qLog q y)` for `x, y > 0`.
* `TauCeti.Entropy.exists_eq_mul_log_of_map_mul_Ioi`: measurable additive maps on `(0, ∞)` are
  multiples of `Real.log`.
* `TauCeti.Entropy.exists_eq_rpow_of_map_mul_Ioi`: positive measurable multiplicative maps on
  `(0, ∞)` are real powers `x ↦ x ^ t`.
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
theorem qLog_zero_left (x : ℝ) : qLog 0 x = x - 1 := by
  rw [qLog_of_ne_one zero_ne_one]
  simp

/-- At `q = 2`, `qLog 2 x = 1 - x⁻¹` for all `x : ℝ`. -/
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

/-- **Inverse formula for the `q`-logarithm**: for `x > 0`,
`qLog q x⁻¹ = -(x ^ (q - 1) * qLog q x)`. -/
theorem qLog_inv (q : ℝ) {x : ℝ} (hx : 0 < x) :
    qLog q x⁻¹ = -(x ^ (q - 1) * qLog q x) := by
  have h := qLog_mul q hx (inv_pos.mpr hx)
  rw [mul_inv_cancel₀ hx.ne', qLog_one_right] at h
  have hmul : x ^ (q - 1) * (x ^ (1 - q) * qLog q x⁻¹) = qLog q x⁻¹ := by
    rw [← mul_assoc, ← Real.rpow_add hx]
    have h0 : q - 1 + (1 - q) = 0 := by ring
    rw [h0, Real.rpow_zero, one_mul]
  have h0 : x ^ (q - 1) * (qLog q x + x ^ (1 - q) * qLog q x⁻¹) = 0 := by
    rw [← h, mul_zero]
  rw [mul_add, hmul] at h0
  linarith

/-- **Quotient formula for the `q`-logarithm**: for `x, y > 0`,
`qLog q (x / y) = y ^ (q - 1) * (qLog q x - qLog q y)`. -/
theorem qLog_div (q : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    qLog q (x / y) = y ^ (q - 1) * (qLog q x - qLog q y) := by
  have h := qLog_mul q hy (div_pos hx hy)
  rw [mul_div_cancel₀ x hy.ne'] at h
  have hmul : y ^ (q - 1) * (y ^ (1 - q) * qLog q (x / y)) = qLog q (x / y) := by
    rw [← mul_assoc, ← Real.rpow_add hy]
    have h0 : q - 1 + (1 - q) = 0 := by ring
    rw [h0, Real.rpow_zero, one_mul]
  calc qLog q (x / y)
      = y ^ (q - 1) * (y ^ (1 - q) * qLog q (x / y)) := hmul.symm
    _ = y ^ (q - 1) * (qLog q x - qLog q y) := by congr 1; linarith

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

/-! ### Measurable functional equations on `(0, ∞)` -/

/-- A measurable function `f : ℝ → ℝ` on `(0, ∞)` satisfying `f (x * y) = f x + f y` for all
`x, y > 0` is a constant multiple of `Real.log` on `(0, ∞)`. -/
theorem exists_eq_mul_log_of_map_mul_Ioi {f : ℝ → ℝ}
    (hf : Measurable ((Ioi (0 : ℝ)).domRestrict f))
    (hmul : ∀ x > 0, ∀ y > 0, f (x * y) = f x + f y) :
    ∃ c : ℝ, ∀ x > 0, f x = c * Real.log x := by
  let G : ℝ →+ ℝ := AddMonoidHom.mk' (fun u ↦ f (Real.exp u)) fun u v ↦ by
    rw [Real.exp_add]
    exact hmul _ (Real.exp_pos u) _ (Real.exp_pos v)
  have hm : Measurable fun u : ℝ ↦ (⟨Real.exp u, Real.exp_pos u⟩ : Ioi (0 : ℝ)) :=
    Real.measurable_exp.subtype_mk
  have hGm : Measurable G := hf.comp hm
  have hcont : Continuous G := MeasureTheory.Measure.AddMonoidHom.continuous_of_measurable G hGm
  refine ⟨G 1, fun x hx ↦ ?_⟩
  have hsmul := map_real_smul G hcont (Real.log x) 1
  rw [smul_eq_mul, mul_one, smul_eq_mul, mul_comm] at hsmul
  have hGx : G (Real.log x) = f x := by simp [G, Real.exp_log hx]
  rw [← hGx, hsmul]

/-- A strictly positive measurable function `g : ℝ → ℝ` on `(0, ∞)` satisfying
`g (x * y) = g x * g y` for all `x, y > 0` is a real power `x ↦ x ^ t` on `(0, ∞)`. -/
theorem exists_eq_rpow_of_map_mul_Ioi {g : ℝ → ℝ}
    (hg : Measurable ((Ioi (0 : ℝ)).domRestrict g))
    (hpos : ∀ x > 0, 0 < g x)
    (hmul : ∀ x > 0, ∀ y > 0, g (x * y) = g x * g y) :
    ∃ t : ℝ, ∀ x > 0, g x = x ^ t := by
  have hlogm : Measurable ((Ioi (0 : ℝ)).domRestrict (fun x ↦ Real.log (g x))) :=
    Real.measurable_log.comp hg
  have hlogadd : ∀ x > 0, ∀ y > 0, Real.log (g (x * y)) = Real.log (g x) + Real.log (g y) := by
    intro x hx y hy
    rw [hmul x hx y hy, Real.log_mul (hpos x hx).ne' (hpos y hy).ne']
  obtain ⟨t, ht⟩ := exists_eq_mul_log_of_map_mul_Ioi hlogm hlogadd
  refine ⟨t, fun x hx ↦ ?_⟩
  rw [← Real.exp_log (hpos x hx), ht x hx, mul_comm, Real.rpow_def_of_pos hx]

/-- Helper for the multiplicative case of the `q`-logarithm functional equation: when `g = 1 - a f`
with `a ≠ 0` is multiplicative and measurable on `(0, ∞)`, `f` is either constant or `c * qLog q`.
-/
private theorem qLog_eq_of_mul_scale {f g : ℝ → ℝ} {a : ℝ} (ha : a ≠ 0)
    (hg : Measurable ((Ioi (0 : ℝ)).domRestrict g))
    (hga : ∀ x > 0, g x = 1 - a * f x)
    (hgmul : ∀ x > 0, ∀ y > 0, g (x * y) = g x * g y) :
    (∃ c q : ℝ, ∀ x > 0, f x = c * qLog q x) ∨ ∃ b : ℝ, ∀ x > 0, f x = b := by
  by_cases hzero : ∃ x₀ > 0, g x₀ = 0
  · obtain ⟨x₀, hx₀, hgx₀⟩ := hzero
    refine Or.inr ⟨a⁻¹, fun x hx ↦ ?_⟩
    have hgx : g x = 0 := by
      have h := hgmul x₀ hx₀ (x / x₀) (div_pos hx hx₀)
      rw [mul_div_cancel₀ x hx₀.ne', hgx₀, zero_mul] at h
      exact h
    have h1 := hga x hx
    rw [hgx] at h1
    field_simp [ha]
    linarith
  · push Not at hzero
    have hpos : ∀ x > 0, 0 < g x := fun x hx ↦ by
      have hsq : g x = g (Real.sqrt x) * g (Real.sqrt x) := by
        rw [← hgmul (Real.sqrt x) (Real.sqrt_pos.mpr hx) (Real.sqrt x) (Real.sqrt_pos.mpr hx),
          Real.mul_self_sqrt hx.le]
      exact lt_of_le_of_ne (hsq ▸ mul_self_nonneg _) (hzero x hx).symm
    obtain ⟨t, ht⟩ := exists_eq_rpow_of_map_mul_Ioi hg hpos hgmul
    by_cases ht0 : t = 0
    · refine Or.inr ⟨0, fun x hx ↦ ?_⟩
      have h1 := hga x hx
      rw [ht x hx, ht0, Real.rpow_zero] at h1
      have : a * f x = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left ha
    · refine Or.inl ⟨-(t / a), 1 - t, fun x hx ↦ ?_⟩
      have hq : 1 - t ≠ 1 := by intro h; exact ht0 (by linarith)
      rw [qLog_of_ne_one hq]
      have h1 : 1 - (1 - t) = t := by ring
      rw [h1]
      have h2 := hga x hx
      rw [ht x hx] at h2
      field_simp [ha, ht0]
      linarith

/-- **Characterization of the `q`-logarithm functional equation.** Let `f : ℝ → ℝ` be measurable on
`(0, ∞)`. There exists `g : ℝ → ℝ` such that `f (x * y) = f x + g x * f y` for all `x, y > 0` if
and only if on `(0, ∞)` either `f = c * qLog q` for some real `c, q`, or `f` is constant. -/
theorem qLog_functional_equation_iff {f : ℝ → ℝ}
    (hf : Measurable ((Ioi (0 : ℝ)).domRestrict f)) :
    (∃ g : ℝ → ℝ, ∀ x > 0, ∀ y > 0, f (x * y) = f x + g x * f y) ↔
      (∃ c q : ℝ, ∀ x > 0, f x = c * qLog q x) ∨ ∃ a : ℝ, ∀ x > 0, f x = a := by
  constructor
  · rintro ⟨g, hg⟩
    by_cases hf0 : ∀ x > 0, f x = 0
    · exact Or.inr ⟨0, hf0⟩
    · push Not at hf0
      obtain ⟨y₀, hy₀, hfy₀⟩ := hf0
      set a : ℝ := (1 - g y₀) / f y₀
      have hga : ∀ x > 0, g x = 1 - a * f x := fun x hx ↦ by
        have hsym : f x + g x * f y₀ = f y₀ + g y₀ * f x := by
          rw [← hg x hx y₀ hy₀, mul_comm x y₀, hg y₀ hy₀ x hx]
        dsimp only [a]
        field_simp [hfy₀]
        linarith
      by_cases ha : a = 0
      · have hadd : ∀ x > 0, ∀ y > 0, f (x * y) = f x + f y := fun x hx y hy ↦ by
          have hgx : g x = 1 := by rw [hga x hx, ha, zero_mul, sub_zero]
          simpa [hgx] using hg x hx y hy
        obtain ⟨c, hc⟩ := exists_eq_mul_log_of_map_mul_Ioi hf hadd
        exact Or.inl ⟨c, 1, fun x hx ↦ by simpa [qLog_one_left] using hc x hx⟩
      · have hgm : Measurable ((Ioi (0 : ℝ)).domRestrict g) := by
          have heq : (Ioi (0 : ℝ)).domRestrict g =
              fun x : Ioi (0 : ℝ) ↦ 1 - a * ((Ioi (0 : ℝ)).domRestrict f x) := by
            funext x
            exact hga x.val x.property
          rw [heq]
          exact measurable_const.sub (measurable_const.mul hf)
        have hgmul : ∀ x > 0, ∀ y > 0, g (x * y) = g x * g y := fun x hx y hy ↦ by
          rw [hga (x * y) (mul_pos hx hy), hg x hx y hy]
          have hgx := hga x hx
          have hgy := hga y hy
          calc 1 - a * (f x + g x * f y)
              = (1 - a * f x) - g x * (a * f y) := by ring
            _ = g x - g x * (1 - g y) := by rw [← hgx]; congr 2; linarith
            _ = g x * g y := by ring
        exact qLog_eq_of_mul_scale ha hgm hga hgmul
  · rintro (⟨c, q, hcq⟩ | ⟨a, ha⟩)
    · refine ⟨fun x ↦ x ^ (1 - q), fun x hx y hy ↦ ?_⟩
      rw [hcq (x * y) (mul_pos hx hy), hcq x hx, hcq y hy, qLog_mul q hx hy]
      ring
    · exact ⟨fun _ ↦ 0, fun x hx y hy ↦ by simp [ha (x * y) (mul_pos hx hy), ha x hx]⟩

end TauCeti.Entropy
