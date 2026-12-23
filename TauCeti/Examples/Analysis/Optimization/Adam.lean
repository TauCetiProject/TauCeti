/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.Adam
import Mathlib.Algebra.Ring.GeomSum

/-!
# Examples of Adam and RMSProp

On constant gradients `g t = c` the bias-corrected moments of Adam are exactly `c` and `c ^ 2`,
so Adam moves by `α * c / (|c| + ε)` at every round. At `t = 1` the constant `C` of the step
bound of Adam is `1`. When `ε = 0`, the step bound of RMSProp is attained in the first step, in
every coordinate in which the first queried gradient is nonzero.

Without momentum, `β₁ = 0`, the first moment at round `t ≥ 1` is the latest gradient `g t`, the
ratio `r = β₁ ^ 2 / β₂` is `0`, and the constant of the step bound of Adam is
`√((1 - β₂ ^ t) / (1 - β₂))`. The step bound then reads `|g t i| ≤ √(v t i / (1 - β₂))`. This also
follows directly from `(1 - β₂) * g t i ^ 2 ≤ v t i`, for every `0 ≤ β₂ < 1`, and it is an equality
at `t = 1`.
-/

open TauCeti Finset

namespace TauCeti.Examples

/-- On constant gradients, the bias-corrected first moment of Adam is the gradient itself,
whenever the bias correction `1 - β₁ ^ t` is invertible. -/
public theorem inv_one_sub_pow_smul_adamFirstMoment_const {M : Type*} [AddCommMonoid M]
    [Module ℝ M] {β₁ : ℝ} (c : M) {t : ℕ} (h : 1 - β₁ ^ t ≠ 0) :
    (1 - β₁ ^ t)⁻¹ • adamFirstMoment β₁ (fun _ ↦ c) t = c := by
  rw [adamFirstMoment_eq_sum, ← sum_smul, ← mul_sum, mul_neg_geom_sum, inv_smul_smul₀ h]

/-- Adam with a constant gradient oracle moves by `α * c / (|c| + ε)` at every round. -/
example {ι : Type*} {α β₁ β₂ ε : ℝ} (h₁₀ : 0 ≤ β₁) (h₁₁ : β₁ < 1) (h₂₀ : 0 ≤ β₂) (h₂₁ : β₂ < 1)
    (c x₀ : ι → ℝ) (t : ℕ) (i : ι) :
    (adam α β₁ β₂ ε (fun _ _ ↦ c) x₀ t).point i = x₀ i - t * (α * c i / (|c i| + ε)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hg : adamGradient α β₁ β₂ ε (fun _ _ ↦ c) x₀ = fun _ ↦ c :=
      funext fun _ ↦ adamGradient_apply _
    have hm := congrFun (inv_one_sub_pow_smul_adamFirstMoment_const c
      (sub_pos.2 (pow_lt_one₀ h₁₀ h₁₁ t.succ_ne_zero)).ne') i
    have hv := congrFun (inv_one_sub_pow_smul_adamFirstMoment_const (fun j ↦ c j ^ 2)
      (sub_pos.2 (pow_lt_one₀ h₂₀ h₂₁ t.succ_ne_zero)).ne') i
    rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul] at hm hv
    rw [adam_point_succ, hg, Pi.sub_apply, ih, adamUpdate_apply, adamSecondMoment_def, hm, hv,
      Real.sqrt_sq_eq_abs]
    push_cast
    ring

/-- At `t = 1` the constant of the step bound of Adam is `1`. -/
example {β₁ β₂ : ℝ} (hβ₂ : β₂ < 1) (hβ : β₁ ^ 2 < β₂) :
    (1 - β₁) / (1 - β₁ ^ 1) * √((1 - β₂ ^ 1) / (1 - β₂)) *
      √((1 - (β₁ ^ 2 / β₂) ^ 1) / (1 - β₁ ^ 2 / β₂)) = 1 := by
  have hβ₂0 : 0 < β₂ := (sq_nonneg β₁).trans_lt hβ
  have h1 : 1 - β₁ ≠ 0 := by
    have := (sq_lt_one_iff_abs_lt_one β₁).1 (hβ.trans hβ₂)
    exact (sub_pos.2 ((le_abs_self _).trans_lt this)).ne'
  have h2 : 1 - β₂ ≠ 0 := (sub_pos.2 hβ₂).ne'
  have h3 : 1 - β₁ ^ 2 / β₂ ≠ 0 := (sub_pos.2 ((div_lt_one hβ₂0).2 hβ)).ne'
  simp [h1, h2, h3]

/-- The step bound of RMSProp is attained in coordinate `i` of its first step when `ε = 0` and
the `i`-th coordinate of the first queried gradient is nonzero. -/
example {ι : Type*} {α β₂ : ℝ} (h₁ : β₂ < 1) (G : ℕ → (ι → ℝ) → ι → ℝ) (x₀ : ι → ℝ) (i : ι)
    (hg : G 1 x₀ i ≠ 0) :
    |(rmsProp α β₂ 0 G x₀ 1).point i - x₀ i| = |α| / √(1 - β₂) := by
  rw [rmsProp_point_succ, rmsProp_zero, adamSecondMoment_succ, adamSecondMoment_zero,
    rmsPropGradient_succ, rmsProp_zero]
  have hpos : 0 < 1 - β₂ := sub_pos.2 h₁
  simp only [Pi.zero_apply, mul_zero, zero_add, add_zero, sub_sub_cancel_left, abs_neg]
  rw [Real.sqrt_mul hpos.le, Real.sqrt_sq_eq_abs, abs_div, abs_mul, abs_mul,
    abs_of_pos (Real.sqrt_pos.2 hpos), abs_abs]
  field_simp

/-! ### Adam without momentum -/

/-- Without momentum the first moment at round `t + 1` is the latest gradient. -/
example {M : Type*} [AddCommMonoid M] [Module ℝ M] (g : ℕ → M) (t : ℕ) :
    adamFirstMoment 0 g (t + 1) = g (t + 1) := by
  simp

/-- Without momentum, and at every round `t ≥ 1`, the constant of the step bound of Adam is
`√((1 - β₂ ^ t) / (1 - β₂))`. -/
example {β₂ : ℝ} {t : ℕ} (ht : t ≠ 0) :
    (1 - 0) / (1 - 0 ^ t) * √((1 - β₂ ^ t) / (1 - β₂)) *
      √((1 - (0 ^ 2 / β₂) ^ t) / (1 - 0 ^ 2 / β₂)) = √((1 - β₂ ^ t) / (1 - β₂)) := by
  simp [zero_pow ht]

/-- Without momentum, the step bound of Adam at round `t + 1` reads
`|g (t + 1) i| ≤ √(v (t + 1) i / (1 - β₂))`. -/
example {ι : Type*} {β₂ : ℝ} (h₀ : 0 < β₂) (h₁ : β₂ < 1) (g : ℕ → ι → ℝ) (t : ℕ) (i : ι) :
    |g (t + 1) i| ≤ √(adamSecondMoment β₂ g (t + 1) i / (1 - β₂)) := by
  have hpos : 0 < 1 - β₂ ^ (t + 1) := sub_pos.2 (pow_lt_one₀ h₀.le h₁ t.succ_ne_zero)
  calc |g (t + 1) i| = |adamFirstMoment 0 g (t + 1) i / (1 - 0 ^ (t + 1))| := by simp
    _ ≤ _ := adam_step_le h₁ (by simpa using h₀) g (t + 1) i
    _ = √(adamSecondMoment β₂ g (t + 1) i / (1 - β₂)) := by
      simp only [ne_eq, Nat.add_one_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
        div_one, Real.sqrt_one, one_mul, mul_one]
      rw [← Real.sqrt_mul (div_pos hpos (sub_pos.2 h₁)).le]
      congr 1
      field_simp

/-- Without momentum, the step bound of Adam follows from `(1 - β₂) * g t i ^ 2 ≤ v t i`, for
every `0 ≤ β₂ < 1`. -/
example {ι : Type*} {β₂ : ℝ} (h₀ : 0 ≤ β₂) (h₁ : β₂ < 1) (g : ℕ → ι → ℝ) (t : ℕ) (i : ι) :
    |g (t + 1) i| ≤ √(adamSecondMoment β₂ g (t + 1) i / (1 - β₂)) := by
  refine Real.abs_le_sqrt ?_
  rw [le_div_iff₀ (sub_pos.2 h₁), mul_comm]
  exact one_sub_mul_sq_le_adamSecondMoment_succ h₀ h₁.le g t i

/-- Without momentum, the step bound of Adam is an equality at the first round. -/
example {ι : Type*} {β₂ : ℝ} (h₁ : β₂ < 1) (g : ℕ → ι → ℝ) (i : ι) :
    |g 1 i| = √(adamSecondMoment β₂ g 1 i / (1 - β₂)) := by
  rw [adamSecondMoment_succ, adamSecondMoment_zero, Pi.zero_apply, mul_zero, zero_add,
    mul_div_cancel_left₀ _ (sub_pos.2 h₁).ne', Real.sqrt_sq_eq_abs]

end TauCeti.Examples
