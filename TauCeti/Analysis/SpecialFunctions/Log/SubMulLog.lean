/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The function `x ↦ x - ρ log x`

For `ρ ≥ 0` the function `x ↦ x - ρ log x` is convex on `(0, ∞)`, with derivative `1 - ρ / x`;
for `ρ > 0` it has its minimum at `x = ρ`. It is the building block of the first integrals of
the SIR epidemic model and of the Lotka–Volterra equations. This file proves its tangent line
inequality from `Real.log_le_sub_one_of_pos`, that it is strictly decreasing on `(0, ρ]` and
strictly increasing on `[ρ, ∞)`, and that for `ρ > 0` its sublevel sets in `(0, ∞)` are compact,
since it tends to `∞` both at `0` and at `∞`.

## Main results

* `Real.sub_mul_one_sub_div_le_sub_mul_log_sub_sub_mul_log`: the tangent line inequality at `a`.
* `Real.sub_mul_one_sub_div_lt_sub_mul_log_sub_sub_mul_log`: its strict form for `b ≠ a`, `ρ > 0`.
* `Real.strictAntiOn_sub_mul_log`: `x ↦ x - ρ log x` is strictly decreasing on `(0, ρ]`.
* `Real.strictMonoOn_sub_mul_log`: for `ρ ≥ 0`, `x ↦ x - ρ log x` is strictly increasing on
  `[ρ, ∞)`.
* `Real.sub_mul_log_le_sub_mul_log`: for `ρ ≥ 0`, the value of `x ↦ x - ρ log x` at `ρ` is a lower
  bound for it on `(0, ∞)`, and its minimum there when `ρ > 0`.
* `Real.sub_mul_log_lt_sub_mul_log`: that lower bound is strict away from `ρ`.
* `Real.isCompact_setOf_sub_mul_log_le`: for `ρ > 0`, the sublevel sets of `x ↦ x - ρ log x` in
  `(0, ∞)` are compact.
* `Real.mul_log_add_le_mul_log_add_mul_div`, `Real.mul_log_add_lt_mul_log_add_mul_div`: for
  `n, s > 0`, the function `σ ↦ n log σ + n s / σ` on `(0, ∞)` has its unique minimum `n log s + n`
  at `σ = s` (the variance profile of a Gaussian likelihood).
-/

public section

open Set

namespace Real

/-- The tangent line inequality for the convex function `x ↦ x - ρ log x` at `a`. -/
theorem sub_mul_one_sub_div_le_sub_mul_log_sub_sub_mul_log {ρ a b : ℝ} (hρ : 0 ≤ ρ) (ha : 0 < a)
    (hb : 0 < b) : (b - a) * (1 - ρ / a) ≤ (b - ρ * log b) - (a - ρ * log a) := by
  have hlog := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div hb.ne' ha.ne'] at hlog
  have key : ρ * (log b - log a) ≤ ρ * (b / a - 1) := mul_le_mul_of_nonneg_left hlog hρ
  have hexp : (b - a) * (1 - ρ / a) = b - a - ρ * (b / a - 1) := by
    field_simp
  rw [hexp]
  linarith

/-- The strict tangent line inequality for `x ↦ x - ρ log x` at `a`, for `ρ > 0` and `b ≠ a`. -/
theorem sub_mul_one_sub_div_lt_sub_mul_log_sub_sub_mul_log {ρ a b : ℝ} (hρ : 0 < ρ) (ha : 0 < a)
    (hb : 0 < b) (hab : b ≠ a) : (b - a) * (1 - ρ / a) < (b - ρ * log b) - (a - ρ * log a) := by
  have hlog := log_lt_sub_one_of_pos (div_pos hb ha) (mt (div_eq_one_iff_eq ha.ne').1 hab)
  rw [log_div hb.ne' ha.ne'] at hlog
  have key : ρ * (log b - log a) < ρ * (b / a - 1) := mul_lt_mul_of_pos_left hlog hρ
  have hexp : (b - a) * (1 - ρ / a) = b - a - ρ * (b / a - 1) := by
    field_simp
  rw [hexp]
  linarith

/-- The function `x ↦ x - ρ log x` is strictly decreasing on `(0, ρ]`. -/
theorem strictAntiOn_sub_mul_log (ρ : ℝ) : StrictAntiOn (fun x ↦ x - ρ * log x) (Ioc 0 ρ) := by
  intro x hx y hy hxy
  -- The tangent line at `y` puts the value at `x < y ≤ ρ` strictly above the value at `y`.
  have hnonpos : 1 - ρ / y ≤ 0 := by
    rw [sub_nonpos, one_le_div hy.1]
    exact hy.2
  linarith [sub_mul_one_sub_div_lt_sub_mul_log_sub_sub_mul_log (hy.1.trans_le hy.2) hy.1 hx.1
    hxy.ne, mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hxy.le) hnonpos]

/-- For `ρ ≥ 0`, the function `x ↦ x - ρ log x` is strictly increasing on `[ρ, ∞)`. -/
theorem strictMonoOn_sub_mul_log {ρ : ℝ} (hρ : 0 ≤ ρ) :
    StrictMonoOn (fun x ↦ x - ρ * log x) (Ici ρ) := by
  rcases hρ.eq_or_lt with rfl | hρ
  · intro x _ y _ hxy
    simpa using hxy
  intro x hx y _ hxy
  -- The tangent line at `ρ ≤ x < y` puts the value at `y` strictly above the value at `x`.
  have hx₀ : 0 < x := hρ.trans_le hx
  have hnonneg : 0 ≤ 1 - ρ / x := by
    rw [sub_nonneg, div_le_one hx₀]
    exact hx
  linarith [sub_mul_one_sub_div_lt_sub_mul_log_sub_sub_mul_log hρ hx₀ (hx₀.trans hxy) hxy.ne',
    mul_nonneg (sub_nonneg.2 hxy.le) hnonneg]

/-- For `ρ ≥ 0`, the value of `x ↦ x - ρ log x` at `ρ` is a lower bound for it on `(0, ∞)`, and
its minimum there when `ρ > 0`. (For `ρ = 0` the left side is `0` via `Real.log 0 = 0`, and this
bound is not attained on `(0, ∞)`.) -/
theorem sub_mul_log_le_sub_mul_log {ρ x : ℝ} (hρ : 0 ≤ ρ) (hx : 0 < x) :
    ρ - ρ * log ρ ≤ x - ρ * log x := by
  rcases hρ.eq_or_lt with rfl | hρ
  · simpa using hx.le
  have h := sub_mul_one_sub_div_le_sub_mul_log_sub_sub_mul_log hρ.le hρ hx
  rw [div_self hρ.ne', sub_self, mul_zero] at h
  linarith

/-- For `ρ ≥ 0`, the function `x ↦ x - ρ log x` is strictly larger at every point of `(0, ∞)`
other than `ρ` than its value at `ρ`. -/
theorem sub_mul_log_lt_sub_mul_log {ρ x : ℝ} (hρ : 0 ≤ ρ) (hx : 0 < x) (hne : x ≠ ρ) :
    ρ - ρ * log ρ < x - ρ * log x := by
  rcases hρ.eq_or_lt with rfl | hρ
  · simpa using hx
  have h := sub_mul_one_sub_div_lt_sub_mul_log_sub_sub_mul_log hρ hρ hx hne
  rw [div_self hρ.ne', sub_self, mul_zero] at h
  linarith

/-- For `ρ > 0`, every sublevel set of `x ↦ x - ρ log x` in `(0, ∞)` is compact: it lies in the
interval `[exp (-A / ρ), 2 A - (2 ρ - 2 ρ log (2 ρ))]`. -/
theorem isCompact_setOf_sub_mul_log_le {ρ : ℝ} (hρ : 0 < ρ) (A : ℝ) :
    IsCompact {x : ℝ | 0 < x ∧ x - ρ * log x ≤ A} := by
  set I := Icc (exp (-A / ρ)) (2 * A - (2 * ρ - 2 * ρ * log (2 * ρ)))
  have hset : {x : ℝ | 0 < x ∧ x - ρ * log x ≤ A} = I ∩ (fun x ↦ x - ρ * log x) ⁻¹' Iic A := by
    ext x
    refine ⟨fun ⟨hx, h⟩ ↦ ⟨⟨?_, ?_⟩, h⟩, fun ⟨hI, h⟩ ↦ ⟨(exp_pos _).trans_le hI.1, h⟩⟩
    · -- Since `x > 0`, `-ρ log x ≤ A`.
      rw [← exp_log hx, exp_le_exp, div_le_iff₀ hρ]
      linarith
    · -- `x - ρ log x = x / 2 + (x - 2 ρ log x) / 2`, and the second term is at least its minimum.
      linarith [sub_mul_log_le_sub_mul_log (by positivity : 0 ≤ 2 * ρ) hx]
  have hcont : ContinuousOn (fun x ↦ x - ρ * log x) I :=
    continuousOn_id.sub (continuousOn_const.mul
      (continuousOn_log.mono fun x hx ↦ ((exp_pos _).trans_le hx.1).ne'))
  rw [hset]
  exact isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left

/-- For `n ≥ 0`, `s > 0` and `σ > 0`, `n log s + n ≤ n log σ + n s / σ`: the function
`σ ↦ n log σ + n s / σ` is minimal at `σ = s`. -/
theorem mul_log_add_le_mul_log_add_mul_div {n s σ : ℝ} (hn : 0 ≤ n) (hs : 0 < s) (hσ : 0 < σ) :
    n * log s + n ≤ n * log σ + n * s / σ := by
  rcases hn.eq_or_lt with rfl | hn
  · simp
  have h := sub_mul_log_le_sub_mul_log hn.le (by positivity : 0 < n * s / σ)
  rw [log_div (by positivity) hσ.ne', log_mul hn.ne' hs.ne'] at h
  linarith

/-- For `n > 0`, `s > 0`, `σ > 0` and `σ ≠ s`, `n log s + n < n log σ + n s / σ`: the minimum of
`σ ↦ n log σ + n s / σ` at `σ = s` is strict. -/
theorem mul_log_add_lt_mul_log_add_mul_div {n s σ : ℝ} (hn : 0 < n) (hs : 0 < s) (hσ : 0 < σ)
    (hσs : σ ≠ s) : n * log s + n < n * log σ + n * s / σ := by
  have hne : n * s / σ ≠ n := fun h ↦ hσs <| by
    rw [div_eq_iff hσ.ne'] at h
    exact (mul_left_cancel₀ hn.ne' h).symm
  -- The strict tangent line inequality for `x ↦ x - n log x` at `x = n`, taken at `n s / σ`.
  have h := sub_mul_one_sub_div_lt_sub_mul_log_sub_sub_mul_log hn hn
    (by positivity : 0 < n * s / σ) hne
  rw [div_self hn.ne', sub_self, mul_zero, log_div (by positivity) hσ.ne',
    log_mul hn.ne' hs.ne'] at h
  linarith

end Real
