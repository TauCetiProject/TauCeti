/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Learning.SupportVectorMachine.SoftMargin
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Examples: the soft-margin objective on a two-point sample

The sample in `ℝ` with the point `1` labelled `1` and the point `-1` labelled `-1`. Its
soft-margin objective `TauCeti.softObjective ![1, -1] ![1, -1] λ (w, b)` is
`λ w² + (max(0, 1 - w - b) + max(0, 1 - w + b)) / 2`, and its minimizers can be computed by hand.
These examples show which hypotheses of the soft-margin theorem `TauCeti.softObjective_minimizers`
are needed and which of its conclusions cannot be strengthened.

* The objective is at least `λ w² + 1 - w`, with equality exactly when `|b| ≤ 1 - w`: both hinge
  values are then the linear functions `1 - w ∓ b`.
* The offset of a minimizer need not be unique. For `λ = 1` the least value is `3 / 4`, and the
  minimizers are exactly the pairs `(1 / 2, b)` with `|b| ≤ 1 / 2`; they share the weight `1 / 2`,
  as `TauCeti.fst_eq_of_isMinOn_softObjective` says they must. At `(1 / 2, 0)` the optimal slacks
  of the slack-variable form are `(1 / 2, 1 / 2)`, the hinge values.
* The hypothesis `0 < λ` cannot be dropped. For `λ = 0` the minimizers are the pairs `(w, b)` with
  `1 + |b| ≤ w`, of value `0`, so they do not share their weight. For `λ = -1` the value at
  `(w, 0)` is `-w²` once `1 ≤ w`, so the objective tends to `-∞` along these pairs and has no
  minimizer.

## References

* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*, Cambridge University Press (2014), (15.4)–(15.5) and Claim 15.5, p. 207.
* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd ed., MIT
  Press (2018), (5.24), p. 88, and the uniqueness remark on p. 90.
-/

public section

open Filter Set

namespace TauCeti.Examples.SoftMargin

/-! ### The objective in closed form -/

/-- On the sample `1` labelled `1` and `-1` labelled `-1`, the soft-margin objective of `(w, b)` is
`λ w² + (max(0, 1 - w - b) + max(0, 1 - w + b)) / 2`. -/
theorem softObjective_eq (lam w b : ℝ) :
    softObjective ![(1 : ℝ), -1] ![1, -1] lam (w, b) =
      lam * w ^ 2 + (max 0 (1 - w - b) + max 0 (1 - w + b)) / 2 := by
  have h₁ : 1 - 1 * (w * 1 + b) = 1 - w - b := by ring
  have h₂ : 1 - -1 * (w * -1 + b) = 1 - w + b := by ring
  simp only [softObjective_def, Fin.sum_univ_two, Fintype.card_fin, Real.inner_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, h₁, h₂]
  ring

/-- The soft-margin objective of `(w, b)` is at least `λ w² + 1 - w`: each hinge value is at least
its linear part. -/
theorem mul_sq_add_one_sub_le_softObjective (lam w b : ℝ) :
    lam * w ^ 2 + 1 - w ≤ softObjective ![(1 : ℝ), -1] ![1, -1] lam (w, b) := by
  rw [softObjective_eq]
  linarith [le_max_right 0 (1 - w - b), le_max_right 0 (1 - w + b)]

/-- The soft-margin objective of `(w, b)` equals `λ w² + 1 - w` exactly when `|b| ≤ 1 - w`, that
is, when both hinge values equal their linear parts `1 - w ∓ b`. -/
theorem softObjective_eq_iff_abs_le (lam w b : ℝ) :
    softObjective ![(1 : ℝ), -1] ![1, -1] lam (w, b) = lam * w ^ 2 + 1 - w ↔ |b| ≤ 1 - w := by
  have h₁ := le_max_right 0 (1 - w - b)
  have h₂ := le_max_right 0 (1 - w + b)
  rw [softObjective_eq, abs_le]
  constructor
  · intro h
    have e₁ : max 0 (1 - w - b) = 1 - w - b := by linarith
    have e₂ : max 0 (1 - w + b) = 1 - w + b := by linarith
    rw [max_eq_right_iff] at e₁ e₂
    constructor <;> linarith
  · rintro ⟨hb₁, hb₂⟩
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    ring

/-! ### The offset of a minimizer is not unique -/

/-- For `λ = 1`, the soft-margin objective of `(1 / 2, b)` is `3 / 4` when `|b| ≤ 1 / 2`. -/
theorem softObjective_one_one_half {b : ℝ} (hb : |b| ≤ 1 / 2) :
    softObjective ![(1 : ℝ), -1] ![1, -1] 1 (1 / 2, b) = 3 / 4 := by
  rw [(softObjective_eq_iff_abs_le 1 (1 / 2) b).2 (by linarith)]
  norm_num

/-- For `λ = 1`, the soft-margin objective is at least `3 / 4 + (w - 1 / 2)²`. -/
theorem three_fourths_add_sq_le_softObjective_one (p : ℝ × ℝ) :
    3 / 4 + (p.1 - 1 / 2) ^ 2 ≤ softObjective ![(1 : ℝ), -1] ![1, -1] 1 p := by
  have := mul_sq_add_one_sub_le_softObjective 1 p.1 p.2
  nlinarith

/-- For `λ = 1`, the least value of the soft-margin objective is `3 / 4`. -/
theorem isLeast_softObjective_one :
    IsLeast (range (softObjective ![(1 : ℝ), -1] ![1, -1] 1)) (3 / 4) :=
  ⟨⟨(1 / 2, 0), softObjective_one_one_half (by norm_num)⟩, by
    rintro _ ⟨p, rfl⟩
    linarith [three_fourths_add_sq_le_softObjective_one p, sq_nonneg (p.1 - 1 / 2)]⟩

/-- For `λ = 1`, the minimizers of the soft-margin objective are exactly the pairs `(1 / 2, b)`
with `|b| ≤ 1 / 2`: the weight of a minimizer is unique, and its offset is not. -/
theorem isMinOn_softObjective_one_iff {p : ℝ × ℝ} :
    IsMinOn (softObjective ![(1 : ℝ), -1] ![1, -1] 1) univ p ↔ p.1 = 1 / 2 ∧ |p.2| ≤ 1 / 2 := by
  obtain ⟨w, b⟩ := p
  constructor
  · intro h
    have hle : softObjective ![(1 : ℝ), -1] ![1, -1] 1 (w, b) ≤ 3 / 4 :=
      (h (mem_univ ((1 : ℝ) / 2, (0 : ℝ)))).trans_eq (softObjective_one_one_half (by norm_num))
    have hlow := three_fourths_add_sq_le_softObjective_one (w, b)
    have hw : w = 1 / 2 := by nlinarith [sq_nonneg (w - 1 / 2)]
    subst hw
    refine ⟨rfl, ?_⟩
    have heq := (softObjective_eq_iff_abs_le 1 (1 / 2) b).1 <| le_antisymm
      (by linarith [show (1 : ℝ) * (1 / 2) ^ 2 + 1 - 1 / 2 = 3 / 4 by norm_num])
      (mul_sq_add_one_sub_le_softObjective 1 (1 / 2) b)
    linarith
  · rintro ⟨rfl, hb⟩
    refine isMinOn_iff.2 fun q _ ↦ ?_
    rw [softObjective_one_one_half hb]
    exact isLeast_softObjective_one.2 ⟨q, rfl⟩

/-- For `λ = 1`, the soft-margin objective has two minimizers with different offsets,
`(1 / 2, 1 / 2)` and `(1 / 2, -1 / 2)`. -/
theorem exists_isMinOn_softObjective_one_snd_ne :
    ∃ p q : ℝ × ℝ, IsMinOn (softObjective ![(1 : ℝ), -1] ![1, -1] 1) univ p ∧
      IsMinOn (softObjective ![(1 : ℝ), -1] ![1, -1] 1) univ q ∧ p.2 ≠ q.2 :=
  ⟨(1 / 2, 1 / 2), (1 / 2, -1 / 2), isMinOn_softObjective_one_iff.2 (by norm_num),
    isMinOn_softObjective_one_iff.2 (by norm_num), by norm_num⟩

/-- For `λ = 1`, a pair `((1 / 2, 0), ξ)` is feasible and minimizes the slack-variable form exactly
when the slacks are the hinge values `ξ = (1 / 2, 1 / 2)`. -/
theorem isMinOn_slackObjective_one_iff {ξ : Fin 2 → ℝ} :
    (((1 / 2 : ℝ), (0 : ℝ)), ξ) ∈ slackFeasible ![(1 : ℝ), -1] ![1, -1] ∧
        IsMinOn (slackObjective 1) (slackFeasible ![(1 : ℝ), -1] ![1, -1])
          (((1 / 2 : ℝ), (0 : ℝ)), ξ) ↔
      ξ = ![1 / 2, 1 / 2] := by
  have hmin : IsMinOn (softObjective ![(1 : ℝ), -1] ![1, -1] 1) univ ((1 / 2 : ℝ), (0 : ℝ)) :=
    isMinOn_softObjective_one_iff.2 (by norm_num)
  constructor
  · rintro ⟨hq, h⟩
    have hξ := ((isMinOn_slackObjective_iff 1 hq).1 h).2
    have h₀ := hξ 0
    have h₁ := hξ 1
    norm_num [Real.inner_apply] at h₀ h₁
    ext i
    fin_cases i <;> simp [h₀, h₁]
  · rintro rfl
    have hq : (((1 / 2 : ℝ), (0 : ℝ)), ![(1 / 2 : ℝ), 1 / 2]) ∈
        slackFeasible ![(1 : ℝ), -1] ![1, -1] := by
      refine mem_slackFeasible.2 fun i ↦ ?_
      fin_cases i <;> norm_num [Real.inner_apply]
    refine ⟨hq, (isMinOn_slackObjective_iff 1 hq).2 ⟨hmin, fun i ↦ ?_⟩⟩
    fin_cases i <;> norm_num [Real.inner_apply]

/-! ### The regularization parameter must be positive -/

/-- For `λ = 0`, the soft-margin objective of `(w, b)` vanishes exactly when `1 + |b| ≤ w`, that
is, when both hinge values are `0`. -/
theorem softObjective_zero_eq_zero_iff (w b : ℝ) :
    softObjective ![(1 : ℝ), -1] ![1, -1] 0 (w, b) = 0 ↔ 1 + |b| ≤ w := by
  have h₁ := le_max_left 0 (1 - w - b)
  have h₂ := le_max_left 0 (1 - w + b)
  have hb : 1 + |b| ≤ w ↔ -(w - 1) ≤ b ∧ b ≤ w - 1 := by
    rw [← abs_le]
    constructor <;> intro <;> linarith
  rw [softObjective_eq, zero_mul, zero_add, div_eq_zero_iff, add_eq_zero_iff_of_nonneg_left h₁ h₂,
    max_eq_left_iff, max_eq_left_iff, hb]
  constructor
  · rintro (⟨hb₁, hb₂⟩ | h)
    · constructor <;> linarith
    · norm_num at h
  · rintro ⟨hb₁, hb₂⟩
    left
    constructor <;> linarith

/-- For `λ = 0`, the minimizers of the soft-margin objective are exactly the pairs `(w, b)` with
`1 + |b| ≤ w`, the pairs with both hinge values `0`. -/
theorem isMinOn_softObjective_zero_iff {p : ℝ × ℝ} :
    IsMinOn (softObjective ![(1 : ℝ), -1] ![1, -1] 0) univ p ↔ 1 + |p.2| ≤ p.1 := by
  obtain ⟨w, b⟩ := p
  have h₀ : softObjective ![(1 : ℝ), -1] ![1, -1] 0 (1, 0) = 0 :=
    (softObjective_zero_eq_zero_iff 1 0).2 (by norm_num)
  rw [← softObjective_zero_eq_zero_iff]
  constructor
  · intro h
    exact le_antisymm ((h (mem_univ (1, 0))).trans_eq h₀)
      (softObjective_nonneg _ _ le_rfl _)
  · intro h
    refine isMinOn_iff.2 fun q _ ↦ ?_
    rw [h]
    exact softObjective_nonneg _ _ le_rfl _

/-- For `λ = 0`, the soft-margin objective has two minimizers with different weights, `(1, 0)` and
`(2, 0)`: without `0 < λ` the weight of a minimizer is not unique. -/
theorem exists_isMinOn_softObjective_zero_fst_ne :
    ∃ p q : ℝ × ℝ, IsMinOn (softObjective ![(1 : ℝ), -1] ![1, -1] 0) univ p ∧
      IsMinOn (softObjective ![(1 : ℝ), -1] ![1, -1] 0) univ q ∧ p.1 ≠ q.1 :=
  ⟨(1, 0), (2, 0), isMinOn_softObjective_zero_iff.2 (by norm_num),
    isMinOn_softObjective_zero_iff.2 (by norm_num), by norm_num⟩

/-- For `λ = -1` and `1 ≤ w`, the soft-margin objective of `(w, 0)` is `-w²`. -/
theorem softObjective_neg_one_of_one_le {w : ℝ} (hw : 1 ≤ w) :
    softObjective ![(1 : ℝ), -1] ![1, -1] (-1) (w, 0) = -w ^ 2 := by
  rw [softObjective_eq, max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

/-- For `λ = -1`, the soft-margin objective tends to `-∞` along the pairs `(w, 0)`, `w → ∞`. -/
theorem tendsto_softObjective_neg_one :
    Tendsto (fun w : ℝ ↦ softObjective ![(1 : ℝ), -1] ![1, -1] (-1) (w, 0)) atTop atBot := by
  refine (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with w hw
  rw [softObjective_neg_one_of_one_le hw, Function.comp_apply]

/-- For `λ = -1`, the soft-margin objective has no minimizer. -/
theorem not_isMinOn_softObjective_neg_one (p : ℝ × ℝ) :
    ¬ IsMinOn (softObjective ![(1 : ℝ), -1] ![1, -1] (-1)) univ p := by
  intro h
  obtain ⟨w, hw⟩ := (tendsto_softObjective_neg_one.eventually
    (eventually_lt_atBot (softObjective ![(1 : ℝ), -1] ![1, -1] (-1) p))).exists
  exact (h (mem_univ (w, 0))).not_gt hw

end TauCeti.Examples.SoftMargin
