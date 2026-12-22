/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum

/-!
# Adam and RMSProp: moments, update maps and step bounds

Adam keeps exponential moving averages of the gradients `g t`, `t ≥ 1`, and of their
coordinatewise squares. With decay rates `β₁` and `β₂`, its first moment is `m 0 = 0`,
`m (t + 1) = β₁ • m t + (1 - β₁) • g (t + 1)`, and for gradients with coordinates,
`g : ℕ → ι → ℝ`, its second moment is `v 0 = 0`,
`v (t + 1) i = β₂ * v t i + (1 - β₂) * g (t + 1) i ^ 2`. The bias-corrected moments are
`m t / (1 - β₁ ^ t)` and `v t / (1 - β₂ ^ t)`. Gradients in `EuclideanSpace ℝ ι` are covered by
their coordinate functions `fun t ↦ ⇑(g t)`.

The methods themselves query a gradient oracle `G`, the gradient at round `t` at the point `x`
being `G t x`, and run on points `x : ι → ℝ`. Adam keeps the state `(x, m, v)`: at round `t` it
queries `g = G t x`, updates both moments, and moves to `x - α * m̂ / (√v̂ + ε)` coordinatewise,
where `m̂` and `v̂` are the bias-corrected moments. RMSProp keeps `(x, v)` and moves to
`x - α * g / (√v + ε)`, without first moment or bias correction. The step bound applies to the
gradients each method actually queries, so every coordinate of every step of Adam is at most
`α * C` in absolute value, and every coordinate of every step of RMSProp at most
`α / √(1 - β₂)`.

## Main definitions

* `TauCeti.adamFirstMoment β₁ g`: the first moment of Adam, in any real vector space.
* `TauCeti.adamSecondMoment β₂ g`: the second moment of Adam, the first moment of the
  coordinatewise squares `fun t i ↦ g t i ^ 2` of the gradients.
* `TauCeti.adamUpdate α β₁ β₂ ε t m v`: the update `α * m̂ / (√v̂ + ε)` of Adam at round `t`.
* `TauCeti.adam α β₁ β₂ ε G x₀`: the states `TauCeti.AdamState` of Adam started at `x₀`, and
  `TauCeti.adamGradient`, the gradients it queries.
* `TauCeti.rmsProp α β₂ ε G x₀`: the states `TauCeti.RMSPropState` of RMSProp started at `x₀`,
  and `TauCeti.rmsPropGradient`, the gradients it queries.

## Main results

* `TauCeti.adamFirstMoment_eq_sum`: `m t = ∑_{j < t} ((1 - β₁) * β₁ ^ j) • g (t - j)`, and
  `TauCeti.adamSecondMoment_eq_sum`, its analogue for `v`.
* `TauCeti.inv_one_sub_pow_smul_adamFirstMoment_mem_convexHull`: for `0 ≤ β₁` with `β₁ ≠ 1`
  and `t ≠ 0`, the bias-corrected first moment lies in the convex hull of `g 1, …, g t`;
  `TauCeti.inv_one_sub_pow_smul_adamSecondMoment_mem_convexHull`: the bias-corrected second
  moment lies in the convex hull of the coordinatewise squares of `g 1, …, g t`.
* `TauCeti.adam_step_le`: the step bound of Adam. If `β₁ ^ 2 < β₂ < 1` and `r = β₁ ^ 2 / β₂`, then
  `|m t i / (1 - β₁ ^ t)|` is at most `C * √(v t i / (1 - β₂ ^ t))` with
  `C = (1 - β₁) / (1 - β₁ ^ t) * √((1 - β₂ ^ t) / (1 - β₂)) * √((1 - r ^ t) / (1 - r))`. Hence
  the `i`-th coordinate `α * m̂ t i / (√(v̂ t i) + ε)` of Adam's update, with step size `α ≥ 0`,
  `ε > 0` and the bias-corrected moments `m̂` and `v̂`, has absolute value at most `α * C`.
* `TauCeti.adam_firstMoment`, `TauCeti.adam_secondMoment`, `TauCeti.adam_point_succ`: the state
  of Adam is given by the moments of the gradients it queried, and its step is
  `x (t + 1) = x t - adamUpdate α β₁ β₂ ε (t + 1) (m (t + 1)) (v (t + 1))`.
* `TauCeti.adam_one_point`: the first step of Adam is `α * g / (|g| + ε)` coordinatewise.
* `TauCeti.abs_adam_point_succ_sub_le`: the step bound of Adam, for its iterates, and
  `TauCeti.abs_adamUpdate_le`, for its update from the moments of any gradients.
* `TauCeti.rmsProp_secondMoment`, `TauCeti.rmsProp_point_succ`: the state and step of RMSProp.
* `TauCeti.abs_rmsProp_point_succ_sub_le`: the step bound `α / √(1 - β₂)` of RMSProp.

## References

* D. P. Kingma and J. Ba, *Adam: a method for stochastic optimization*, ICLR 2015,
  arXiv:1412.6980, Algorithm 1 and Section 2.1.
* T. Tieleman and G. Hinton, *Lecture 6.5 – RMSProp: divide the gradient by a running average
  of its recent magnitude*, COURSERA: Neural Networks for Machine Learning, 2012.
-/

public section

open Finset

namespace TauCeti

section FirstMoment

variable {M : Type*} [AddCommMonoid M] [Module ℝ M]

/-- The first moment of Adam with decay rate `β₁` for the gradients `g t`, `t ≥ 1`:
`m 0 = 0` and `m (t + 1) = β₁ • m t + (1 - β₁) • g (t + 1)`. -/
def adamFirstMoment (β₁ : ℝ) (g : ℕ → M) : ℕ → M
  | 0 => 0
  | t + 1 => β₁ • adamFirstMoment β₁ g t + (1 - β₁) • g (t + 1)

@[simp]
theorem adamFirstMoment_zero (β₁ : ℝ) (g : ℕ → M) : adamFirstMoment β₁ g 0 = 0 := (rfl)

@[simp]
theorem adamFirstMoment_succ (β₁ : ℝ) (g : ℕ → M) (t : ℕ) :
    adamFirstMoment β₁ g (t + 1) = β₁ • adamFirstMoment β₁ g t + (1 - β₁) • g (t + 1) :=
  (rfl)

/-- The first moment of Adam is `m t = ∑_{j < t} ((1 - β₁) * β₁ ^ j) • g (t - j)`. -/
theorem adamFirstMoment_eq_sum (β₁ : ℝ) (g : ℕ → M) (t : ℕ) :
    adamFirstMoment β₁ g t = ∑ j ∈ range t, ((1 - β₁) * β₁ ^ j) • g (t - j) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [adamFirstMoment_succ, ih, Finset.sum_range_succ' _ t, smul_sum]
    congr 1
    · refine sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, Nat.add_sub_add_right, pow_succ]
      congr 1
      ring
    · simp

end FirstMoment

section ConvexHull

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- **The bias-corrected first moment of Adam is a convex combination of the gradients.** For
`0 ≤ β₁` with `β₁ ≠ 1` and `t ≠ 0`, `(1 - β₁ ^ t)⁻¹ • m t` lies in the convex hull of
`g 1, …, g t`. -/
theorem inv_one_sub_pow_smul_adamFirstMoment_mem_convexHull {β₁ : ℝ} (h₀ : 0 ≤ β₁) (h₁ : β₁ ≠ 1)
    (g : ℕ → M) {t : ℕ} (ht : t ≠ 0) :
    (1 - β₁ ^ t)⁻¹ • adamFirstMoment β₁ g t ∈ convexHull ℝ (g '' Set.Icc 1 t) := by
  have hw : ∑ j ∈ range t, (1 - β₁) * β₁ ^ j = 1 - β₁ ^ t := by
    rw [← mul_sum, mul_neg_geom_sum]
  have hz : ∀ j ∈ range t, g (t - j) ∈ g '' Set.Icc 1 t := fun j hj ↦
    Set.mem_image_of_mem g ⟨Nat.sub_pos_of_lt (mem_range.1 hj), Nat.sub_le t j⟩
  -- The weights `(1 - β₁) * β₁ ^ j` are all nonnegative for `β₁ < 1`, all nonpositive for `β₁ > 1`.
  have h : (range t).centerMass (fun j ↦ (1 - β₁) * β₁ ^ j) (fun j ↦ g (t - j)) ∈
      convexHull ℝ (g '' Set.Icc 1 t) := by
    rcases h₁.lt_or_gt with h₁ | h₁
    · exact (range t).centerMass_mem_convexHull
        (fun j _ ↦ mul_nonneg (sub_nonneg.2 h₁.le) (pow_nonneg h₀ j))
        (by rw [hw]; exact sub_pos.2 (pow_lt_one₀ h₀ h₁ ht)) hz
    · exact (range t).centerMass_mem_convexHull_of_nonpos
        (fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h₁.le) (pow_nonneg h₀ j))
        (by rw [hw]; exact sub_neg.2 (one_lt_pow₀ h₁ ht)) hz
  rwa [centerMass, hw, ← adamFirstMoment_eq_sum] at h

end ConvexHull

section SecondMoment

variable {ι : Type*}

/-- The second moment of Adam with decay rate `β₂` for the gradients `g t`, `t ≥ 1`: the first
moment of the coordinatewise squares, so `v 0 = 0` and
`v (t + 1) i = β₂ * v t i + (1 - β₂) * g (t + 1) i ^ 2`. -/
def adamSecondMoment (β₂ : ℝ) (g : ℕ → ι → ℝ) : ℕ → ι → ℝ :=
  adamFirstMoment β₂ fun t i ↦ g t i ^ 2

theorem adamSecondMoment_def (β₂ : ℝ) (g : ℕ → ι → ℝ) :
    adamSecondMoment β₂ g = adamFirstMoment β₂ fun t i ↦ g t i ^ 2 := (rfl)

@[simp]
theorem adamSecondMoment_zero (β₂ : ℝ) (g : ℕ → ι → ℝ) :
    adamSecondMoment β₂ g 0 = 0 := by
  simp [adamSecondMoment_def]

@[simp]
theorem adamSecondMoment_succ (β₂ : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) (i : ι) :
    adamSecondMoment β₂ g (t + 1) i =
      β₂ * adamSecondMoment β₂ g t i + (1 - β₂) * g (t + 1) i ^ 2 := by
  simp [adamSecondMoment_def]

/-- The second moment of Adam is `v t i = ∑_{j < t} (1 - β₂) * β₂ ^ j * g (t - j) i ^ 2`. -/
theorem adamSecondMoment_eq_sum (β₂ : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) (i : ι) :
    adamSecondMoment β₂ g t i = ∑ j ∈ range t, (1 - β₂) * β₂ ^ j * g (t - j) i ^ 2 := by
  simp [adamSecondMoment_def, adamFirstMoment_eq_sum]

/-- **The bias-corrected second moment of Adam is a convex combination of the squared
gradients.** For `0 ≤ β₂` with `β₂ ≠ 1` and `t ≠ 0`, `(1 - β₂ ^ t)⁻¹ • v t` lies in the convex
hull of the coordinatewise squares of `g 1, …, g t`. -/
theorem inv_one_sub_pow_smul_adamSecondMoment_mem_convexHull {β₂ : ℝ} (h₀ : 0 ≤ β₂)
    (h₁ : β₂ ≠ 1) (g : ℕ → ι → ℝ) {t : ℕ} (ht : t ≠ 0) :
    (1 - β₂ ^ t)⁻¹ • adamSecondMoment β₂ g t ∈
      convexHull ℝ ((fun s i ↦ g s i ^ 2) '' Set.Icc 1 t) := by
  rw [adamSecondMoment_def]
  exact inv_one_sub_pow_smul_adamFirstMoment_mem_convexHull h₀ h₁ _ ht

/-- **The step bound of Adam.** If `β₁ ^ 2 < β₂ < 1`, then with `r = β₁ ^ 2 / β₂` each
coordinate of the bias-corrected first moment of Adam satisfies
`|m t i / (1 - β₁ ^ t)| ≤ C * √(v t i / (1 - β₂ ^ t))`, where
`C = (1 - β₁) / (1 - β₁ ^ t) * √((1 - β₂ ^ t) / (1 - β₂)) * √((1 - r ^ t) / (1 - r))`. Hence the
`i`-th coordinate `α * m̂ t i / (√(v̂ t i) + ε)` of Adam's update, with step size `α ≥ 0`,
`ε > 0` and the bias-corrected moments `m̂` and `v̂`, has absolute value at most `α * C`. -/
theorem adam_step_le {β₁ β₂ : ℝ} (hβ₂ : β₂ < 1) (hβ : β₁ ^ 2 < β₂)
    (g : ℕ → ι → ℝ) (t : ℕ) (i : ι) :
    |adamFirstMoment β₁ g t i / (1 - β₁ ^ t)| ≤
      (1 - β₁) / (1 - β₁ ^ t) * √((1 - β₂ ^ t) / (1 - β₂)) *
        √((1 - (β₁ ^ 2 / β₂) ^ t) / (1 - β₁ ^ 2 / β₂)) *
        √(adamSecondMoment β₂ g t i / (1 - β₂ ^ t)) := by
  -- At `t = 0` both sides vanish. Otherwise write `a j = g (t - j) i`, so that
  -- `m t i = (1 - β₁) * ∑_{j < t} β₁ ^ j * a j` and `v t i = (1 - β₂) * S` with
  -- `S = ∑_{j < t} β₂ ^ j * a j ^ 2`. The Cauchy–Schwarz inequality bounds the first sum by
  -- `√((∑_{j < t} r ^ j) * S)`, and the geometric sum is `(1 - r ^ t) / (1 - r)`.
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  have hβ₂0 : 0 < β₂ := (sq_nonneg β₁).trans_lt hβ
  have hβ₁ : |β₁| < 1 := (sq_lt_one_iff_abs_lt_one β₁).1 (hβ.trans hβ₂)
  set r := β₁ ^ 2 / β₂ with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := (div_lt_one hβ₂0).2 hβ
  have hβ₁t : 0 < 1 - β₁ ^ t := by
    refine sub_pos.2 ((le_abs_self _).trans_lt ?_)
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) hβ₁ ht.ne'
  have hβ₂t : 0 < 1 - β₂ ^ t := sub_pos.2 (pow_lt_one₀ hβ₂0.le hβ₂ ht.ne')
  have hB : 0 < (1 - β₂ ^ t) / (1 - β₂) := div_pos hβ₂t (sub_pos.2 hβ₂)
  have hG : 0 ≤ (1 - r ^ t) / (1 - r) :=
    div_nonneg (sub_nonneg.2 (pow_le_one₀ hr0 hr1.le)) (sub_nonneg.2 hr1.le)
  set S := ∑ j ∈ range t, β₂ ^ j * g (t - j) i ^ 2 with hS
  -- The Cauchy–Schwarz inequality for the weights `r ^ j` and `β₂ ^ j * g (t - j) i ^ 2`.
  have hcs : (∑ j ∈ range t, β₁ ^ j * g (t - j) i) ^ 2 ≤ (1 - r ^ t) / (1 - r) * S := by
    rw [← eq_div_of_mul_eq (sub_pos.2 hr1).ne' (geom_sum_mul_neg r t), hS]
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ ↦ by positivity)
      (fun j _ ↦ by positivity) fun j _ ↦ le_of_eq ?_
    rw [hr, div_pow]
    field_simp
    ring
  have hm : adamFirstMoment β₁ g t i = (1 - β₁) * ∑ j ∈ range t, β₁ ^ j * g (t - j) i := by
    simp [adamFirstMoment_eq_sum, mul_sum, mul_assoc]
  have hv : adamSecondMoment β₂ g t i / (1 - β₂ ^ t) = S / ((1 - β₂ ^ t) / (1 - β₂)) := by
    rw [adamSecondMoment_eq_sum, div_div_eq_mul_div, hS, sum_mul]
    congr 1
    exact sum_congr rfl fun j _ ↦ by ring
  have hroot : √((1 - β₂ ^ t) / (1 - β₂)) * √((1 - r ^ t) / (1 - r)) *
      √(S / ((1 - β₂ ^ t) / (1 - β₂))) = √((1 - r ^ t) / (1 - r) * S) := by
    rw [← Real.sqrt_mul hB.le, ← Real.sqrt_mul (mul_nonneg hB.le hG)]
    congr 1
    field_simp
  have h1β₁ : 0 < 1 - β₁ := sub_pos.2 ((le_abs_self _).trans_lt hβ₁)
  calc |adamFirstMoment β₁ g t i / (1 - β₁ ^ t)|
      = (1 - β₁) * |∑ j ∈ range t, β₁ ^ j * g (t - j) i| / (1 - β₁ ^ t) := by
        rw [abs_div, hm, abs_mul, abs_of_pos h1β₁, abs_of_pos hβ₁t]
    _ ≤ (1 - β₁) * √((1 - r ^ t) / (1 - r) * S) / (1 - β₁ ^ t) := by
        gcongr
        exact Real.abs_le_sqrt hcs
    _ = _ := by
        rw [hv, ← hroot]
        ring

/-- For `0 ≤ β₂ ≤ 1` the second moment of Adam is nonnegative. -/
theorem adamSecondMoment_nonneg {β₂ : ℝ} (h₀ : 0 ≤ β₂) (h₁ : β₂ ≤ 1) (g : ℕ → ι → ℝ) (t : ℕ)
    (i : ι) : 0 ≤ adamSecondMoment β₂ g t i := by
  rw [adamSecondMoment_eq_sum]
  exact sum_nonneg fun j _ ↦ by have := sub_nonneg.2 h₁; positivity

/-- The latest squared gradient enters the second moment with weight `1 - β₂`:
`(1 - β₂) * g (t + 1) i ^ 2 ≤ v (t + 1) i` for `0 ≤ β₂ ≤ 1`. -/
theorem one_sub_mul_sq_le_adamSecondMoment_succ {β₂ : ℝ} (h₀ : 0 ≤ β₂) (h₁ : β₂ ≤ 1)
    (g : ℕ → ι → ℝ) (t : ℕ) (i : ι) :
    (1 - β₂) * g (t + 1) i ^ 2 ≤ adamSecondMoment β₂ g (t + 1) i := by
  rw [adamSecondMoment_succ]
  have := adamSecondMoment_nonneg h₀ h₁ g t i
  nlinarith

end SecondMoment

section Update

variable {ι : Type*}

/-- A coordinate `α * a / (√b + ε)` of an adaptive update is at most `α * C` in absolute value
when `|a| ≤ C * √b`. -/
private theorem abs_mul_div_sqrt_add_le {α ε a b C : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (h : |a| ≤ C * √b) : |α * a / (√b + ε)| ≤ α * C := by
  rcases (add_nonneg (Real.sqrt_nonneg b) hε).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero, abs_zero]
    positivity
  rw [abs_div, abs_mul, abs_of_nonneg hα, abs_of_pos hpos, div_le_iff₀ hpos]
  calc α * |a| ≤ α * (C * √b) := by gcongr
    _ ≤ α * C * (√b + ε) := by nlinarith [mul_nonneg hα hC]

/-- The update of Adam at round `t` from the moments `m = m t` and `v = v t`, with step size `α`
and `ε` added to the denominator: coordinatewise `α * m̂ i / (√(v̂ i) + ε)`, where
`m̂ = m / (1 - β₁ ^ t)` and `v̂ = v / (1 - β₂ ^ t)` are the bias-corrected moments. -/
noncomputable def adamUpdate (α β₁ β₂ ε : ℝ) (t : ℕ) (m v : ι → ℝ) : ι → ℝ :=
  fun i ↦ α * (m i / (1 - β₁ ^ t)) / (√(v i / (1 - β₂ ^ t)) + ε)

theorem adamUpdate_apply (α β₁ β₂ ε : ℝ) (t : ℕ) (m v : ι → ℝ) (i : ι) :
    adamUpdate α β₁ β₂ ε t m v i = α * (m i / (1 - β₁ ^ t)) / (√(v i / (1 - β₂ ^ t)) + ε) :=
  (rfl)

/-- **The step bound of Adam, for its update.** If `β₁ ^ 2 < β₂ < 1`, `0 ≤ α` and `0 ≤ ε`,
then each coordinate of Adam's update at round `t` from the moments of any gradients `g` has
absolute value at most `α * C`, where, with `r = β₁ ^ 2 / β₂`,
`C = (1 - β₁) / (1 - β₁ ^ t) * √((1 - β₂ ^ t) / (1 - β₂)) * √((1 - r ^ t) / (1 - r))`. -/
theorem abs_adamUpdate_le {α β₁ β₂ ε : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε) (hβ₂ : β₂ < 1)
    (hβ : β₁ ^ 2 < β₂) (g : ℕ → ι → ℝ) (t : ℕ) (i : ι) :
    |adamUpdate α β₁ β₂ ε t (adamFirstMoment β₁ g t) (adamSecondMoment β₂ g t) i| ≤
      α * ((1 - β₁) / (1 - β₁ ^ t) * √((1 - β₂ ^ t) / (1 - β₂)) *
        √((1 - (β₁ ^ 2 / β₂) ^ t) / (1 - β₁ ^ 2 / β₂))) := by
  have hβ₁ : |β₁| < 1 := (sq_lt_one_iff_abs_lt_one β₁).1 (hβ.trans hβ₂)
  have h1β₁ : 0 < 1 - β₁ := sub_pos.2 ((le_abs_self _).trans_lt hβ₁)
  have hβ₁t : 0 ≤ 1 - β₁ ^ t := by
    refine sub_nonneg.2 ((le_abs_self _).trans ?_)
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hβ₁.le
  exact abs_mul_div_sqrt_add_le hα hε (by positivity) (adam_step_le hβ₂ hβ g t i)

/-- The state of Adam after a round: the current point and the first and second moments. -/
@[ext]
structure AdamState (ι : Type*) where
  /-- The current point. -/
  point : ι → ℝ
  /-- The first moment, the moving average of the gradients. -/
  firstMoment : ι → ℝ
  /-- The second moment, the moving average of the coordinatewise squared gradients. -/
  secondMoment : ι → ℝ

/-- Round `t` of Adam with step size `α`, decay rates `β₁` and `β₂`, and `ε` added to the
denominator, for the gradient oracle `G`. From the state `(x, m, v)` it queries the gradient
`g = G t x`, updates the moments to `m' = β₁ • m + (1 - β₁) • g` and
`v' i = β₂ * v i + (1 - β₂) * g i ^ 2`, and moves to `x - adamUpdate α β₁ β₂ ε t m' v'`. -/
noncomputable def adamStep (α β₁ β₂ ε : ℝ) (G : ℕ → (ι → ℝ) → ι → ℝ) (t : ℕ)
    (s : AdamState ι) : AdamState ι :=
  let m := β₁ • s.firstMoment + (1 - β₁) • G t s.point
  let v := fun i ↦ β₂ * s.secondMoment i + (1 - β₂) * G t s.point i ^ 2
  ⟨s.point - adamUpdate α β₁ β₂ ε t m v, m, v⟩

@[simp]
theorem adamStep_firstMoment (α β₁ β₂ ε : ℝ) (G : ℕ → (ι → ℝ) → ι → ℝ) (t : ℕ)
    (s : AdamState ι) :
    (adamStep α β₁ β₂ ε G t s).firstMoment = β₁ • s.firstMoment + (1 - β₁) • G t s.point :=
  (rfl)

@[simp]
theorem adamStep_secondMoment (α β₁ β₂ ε : ℝ) (G : ℕ → (ι → ℝ) → ι → ℝ) (t : ℕ)
    (s : AdamState ι) (i : ι) :
    (adamStep α β₁ β₂ ε G t s).secondMoment i =
      β₂ * s.secondMoment i + (1 - β₂) * G t s.point i ^ 2 :=
  (rfl)

@[simp]
theorem adamStep_point (α β₁ β₂ ε : ℝ) (G : ℕ → (ι → ℝ) → ι → ℝ) (t : ℕ) (s : AdamState ι) :
    (adamStep α β₁ β₂ ε G t s).point =
      s.point - adamUpdate α β₁ β₂ ε t (adamStep α β₁ β₂ ε G t s).firstMoment
        (adamStep α β₁ β₂ ε G t s).secondMoment :=
  (rfl)

/-- **Adam**, with step size `α`, decay rates `β₁` and `β₂`, `ε` added to the denominator, and
the gradient oracle `G`, where `G t x` is the gradient queried at round `t` at the point `x`,
for instance `∇ f_t x` for online losses `f_t`. It starts from the state `(x₀, 0, 0)` and runs
round `t + 1` of `adamStep` on the state after round `t`. -/
noncomputable def adam (α β₁ β₂ ε : ℝ) (G : ℕ → (ι → ℝ) → ι → ℝ) (x₀ : ι → ℝ) :
    ℕ → AdamState ι
  | 0 => ⟨x₀, 0, 0⟩
  | t + 1 => adamStep α β₁ β₂ ε G (t + 1) (adam α β₁ β₂ ε G x₀ t)

/-- The gradients that Adam queries: `g t = G t (x (t - 1))` for `t ≥ 1`. The value at `0` is
not used. -/
noncomputable def adamGradient (α β₁ β₂ ε : ℝ) (G : ℕ → (ι → ℝ) → ι → ℝ) (x₀ : ι → ℝ)
    (t : ℕ) : ι → ℝ :=
  G t (adam α β₁ β₂ ε G x₀ (t - 1)).point

variable {α β₁ β₂ ε : ℝ} {G : ℕ → (ι → ℝ) → ι → ℝ} {x₀ : ι → ℝ}

@[simp]
theorem adam_zero : adam α β₁ β₂ ε G x₀ 0 = ⟨x₀, 0, 0⟩ := (rfl)

theorem adam_succ (t : ℕ) :
    adam α β₁ β₂ ε G x₀ (t + 1) = adamStep α β₁ β₂ ε G (t + 1) (adam α β₁ β₂ ε G x₀ t) :=
  (rfl)

theorem adamGradient_apply (t : ℕ) :
    adamGradient α β₁ β₂ ε G x₀ t = G t (adam α β₁ β₂ ε G x₀ (t - 1)).point :=
  (rfl)

@[simp]
theorem adamGradient_succ (t : ℕ) :
    adamGradient α β₁ β₂ ε G x₀ (t + 1) = G (t + 1) (adam α β₁ β₂ ε G x₀ t).point :=
  (rfl)

/-- The first moment of Adam's state is `adamFirstMoment` of the gradients it queried. -/
theorem adam_firstMoment (t : ℕ) :
    (adam α β₁ β₂ ε G x₀ t).firstMoment =
      adamFirstMoment β₁ (adamGradient α β₁ β₂ ε G x₀) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [adam_succ, adamStep_firstMoment, ih, adamFirstMoment_succ, adamGradient_succ]

/-- The second moment of Adam's state is `adamSecondMoment` of the gradients it queried. -/
theorem adam_secondMoment (t : ℕ) :
    (adam α β₁ β₂ ε G x₀ t).secondMoment =
      adamSecondMoment β₂ (adamGradient α β₁ β₂ ε G x₀) t := by
  induction t with
  | zero => simp
  | succ t ih =>
    ext i
    rw [adam_succ, adamStep_secondMoment, ih, adamSecondMoment_succ, adamGradient_succ]

/-- **The Adam step.** `x (t + 1) = x t - α * m̂ / (√v̂ + ε)` coordinatewise, where `m̂` and
`v̂` are the bias-corrected moments at round `t + 1` of the gradients Adam queried. -/
theorem adam_point_succ (t : ℕ) :
    (adam α β₁ β₂ ε G x₀ (t + 1)).point = (adam α β₁ β₂ ε G x₀ t).point -
      adamUpdate α β₁ β₂ ε (t + 1) (adamFirstMoment β₁ (adamGradient α β₁ β₂ ε G x₀) (t + 1))
        (adamSecondMoment β₂ (adamGradient α β₁ β₂ ε G x₀) (t + 1)) := by
  rw [adam_succ, adamStep_point, ← adam_succ, adam_firstMoment, adam_secondMoment]

/-- The first step of Adam is `x 1 i = x₀ i - α * g i / (|g i| + ε)` with `g = G 1 x₀`: the
bias corrections make both moments exact at round `1`. -/
theorem adam_one_point (hβ₁ : β₁ ≠ 1) (hβ₂ : β₂ ≠ 1) (i : ι) :
    (adam α β₁ β₂ ε G x₀ 1).point i = x₀ i - α * G 1 x₀ i / (|G 1 x₀ i| + ε) := by
  have h₁ : 1 - β₁ ≠ 0 := sub_ne_zero.2 hβ₁.symm
  have h₂ : 1 - β₂ ≠ 0 := sub_ne_zero.2 hβ₂.symm
  rw [adam_point_succ, Pi.sub_apply, adam_zero, adamUpdate_apply]
  simp [h₁, h₂, Real.sqrt_sq_eq_abs]

/-- **The step bound of Adam.** If `β₁ ^ 2 < β₂ < 1`, `0 ≤ α` and `0 ≤ ε`, then, with
`r = β₁ ^ 2 / β₂`, each coordinate of Adam's step at round `t + 1` is at most `α * C` in
absolute value, where
`C = (1 - β₁) / (1 - β₁ ^ (t + 1)) * √((1 - β₂ ^ (t + 1)) / (1 - β₂)) *
√((1 - r ^ (t + 1)) / (1 - r))`. -/
theorem abs_adam_point_succ_sub_le (hα : 0 ≤ α) (hε : 0 ≤ ε) (hβ₂ : β₂ < 1)
    (hβ : β₁ ^ 2 < β₂) (t : ℕ) (i : ι) :
    |(adam α β₁ β₂ ε G x₀ (t + 1)).point i - (adam α β₁ β₂ ε G x₀ t).point i| ≤
      α * ((1 - β₁) / (1 - β₁ ^ (t + 1)) * √((1 - β₂ ^ (t + 1)) / (1 - β₂)) *
        √((1 - (β₁ ^ 2 / β₂) ^ (t + 1)) / (1 - β₁ ^ 2 / β₂))) := by
  rw [adam_point_succ, Pi.sub_apply, sub_sub_cancel_left, abs_neg]
  exact abs_adamUpdate_le hα hε hβ₂ hβ _ (t + 1) i

/-- The state of RMSProp after a round: the current point and the second moment. -/
@[ext]
structure RMSPropState (ι : Type*) where
  /-- The current point. -/
  point : ι → ℝ
  /-- The second moment, the moving average of the coordinatewise squared gradients. -/
  secondMoment : ι → ℝ

/-- Round `t` of RMSProp with step size `α`, decay rate `β₂`, and `ε` added to the denominator,
for the gradient oracle `G`. From the state `(x, v)` it queries the gradient `g = G t x`,
updates the second moment to `v' i = β₂ * v i + (1 - β₂) * g i ^ 2`, and moves to the point
with coordinates `x i - α * g i / (√(v' i) + ε)`. -/
noncomputable def rmsPropStep (α β₂ ε : ℝ) (G : ℕ → (ι → ℝ) → ι → ℝ) (t : ℕ)
    (s : RMSPropState ι) : RMSPropState ι :=
  let v := fun i ↦ β₂ * s.secondMoment i + (1 - β₂) * G t s.point i ^ 2
  ⟨fun i ↦ s.point i - α * G t s.point i / (√(v i) + ε), v⟩

@[simp]
theorem rmsPropStep_secondMoment (α β₂ ε : ℝ) (G : ℕ → (ι → ℝ) → ι → ℝ) (t : ℕ)
    (s : RMSPropState ι) (i : ι) :
    (rmsPropStep α β₂ ε G t s).secondMoment i =
      β₂ * s.secondMoment i + (1 - β₂) * G t s.point i ^ 2 :=
  (rfl)

@[simp]
theorem rmsPropStep_point (α β₂ ε : ℝ) (G : ℕ → (ι → ℝ) → ι → ℝ) (t : ℕ)
    (s : RMSPropState ι) (i : ι) :
    (rmsPropStep α β₂ ε G t s).point i =
      s.point i - α * G t s.point i / (√((rmsPropStep α β₂ ε G t s).secondMoment i) + ε) :=
  (rfl)

/-- **RMSProp**, with step size `α`, decay rate `β₂`, `ε` added to the denominator, and the
gradient oracle `G`. It starts from the state `(x₀, 0)` and runs round `t + 1` of
`rmsPropStep` on the state after round `t`. -/
noncomputable def rmsProp (α β₂ ε : ℝ) (G : ℕ → (ι → ℝ) → ι → ℝ) (x₀ : ι → ℝ) :
    ℕ → RMSPropState ι
  | 0 => ⟨x₀, 0⟩
  | t + 1 => rmsPropStep α β₂ ε G (t + 1) (rmsProp α β₂ ε G x₀ t)

/-- The gradients that RMSProp queries: `g t = G t (x (t - 1))` for `t ≥ 1`. The value at `0`
is not used. -/
noncomputable def rmsPropGradient (α β₂ ε : ℝ) (G : ℕ → (ι → ℝ) → ι → ℝ) (x₀ : ι → ℝ)
    (t : ℕ) : ι → ℝ :=
  G t (rmsProp α β₂ ε G x₀ (t - 1)).point

@[simp]
theorem rmsProp_zero : rmsProp α β₂ ε G x₀ 0 = ⟨x₀, 0⟩ := (rfl)

theorem rmsProp_succ (t : ℕ) :
    rmsProp α β₂ ε G x₀ (t + 1) = rmsPropStep α β₂ ε G (t + 1) (rmsProp α β₂ ε G x₀ t) :=
  (rfl)

theorem rmsPropGradient_apply (t : ℕ) :
    rmsPropGradient α β₂ ε G x₀ t = G t (rmsProp α β₂ ε G x₀ (t - 1)).point :=
  (rfl)

@[simp]
theorem rmsPropGradient_succ (t : ℕ) :
    rmsPropGradient α β₂ ε G x₀ (t + 1) = G (t + 1) (rmsProp α β₂ ε G x₀ t).point :=
  (rfl)

/-- The second moment of RMSProp's state is `adamSecondMoment` of the gradients it queried. -/
theorem rmsProp_secondMoment (t : ℕ) :
    (rmsProp α β₂ ε G x₀ t).secondMoment =
      adamSecondMoment β₂ (rmsPropGradient α β₂ ε G x₀) t := by
  induction t with
  | zero => simp
  | succ t ih =>
    ext i
    rw [rmsProp_succ, rmsPropStep_secondMoment, ih, adamSecondMoment_succ,
      rmsPropGradient_succ]

/-- **The RMSProp step.** `x (t + 1) i = x t i - α * g i / (√(v i) + ε)`, where `g` is the
gradient queried at round `t + 1` and `v` the second moment after it. -/
theorem rmsProp_point_succ (t : ℕ) (i : ι) :
    (rmsProp α β₂ ε G x₀ (t + 1)).point i = (rmsProp α β₂ ε G x₀ t).point i -
      α * rmsPropGradient α β₂ ε G x₀ (t + 1) i /
        (√(adamSecondMoment β₂ (rmsPropGradient α β₂ ε G x₀) (t + 1) i) + ε) := by
  rw [rmsProp_succ, rmsPropStep_point, ← rmsProp_succ, rmsProp_secondMoment,
    rmsPropGradient_succ]

/-- **The step bound of RMSProp.** For `0 ≤ β₂ < 1`, `0 ≤ α` and `0 ≤ ε`, each coordinate of
every step of RMSProp is at most `α / √(1 - β₂)` in absolute value. -/
theorem abs_rmsProp_point_succ_sub_le (hα : 0 ≤ α) (hε : 0 ≤ ε) (h₀ : 0 ≤ β₂) (h₁ : β₂ < 1)
    (t : ℕ) (i : ι) :
    |(rmsProp α β₂ ε G x₀ (t + 1)).point i - (rmsProp α β₂ ε G x₀ t).point i| ≤
      α / √(1 - β₂) := by
  rw [rmsProp_point_succ, sub_sub_cancel_left, abs_neg, div_eq_mul_inv α]
  refine abs_mul_div_sqrt_add_le hα hε (by positivity) ?_
  have hpos : 0 < √(1 - β₂) := Real.sqrt_pos.2 (sub_pos.2 h₁)
  rw [← div_eq_inv_mul, le_div_iff₀ hpos, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _),
    mul_comm]
  exact Real.sqrt_le_sqrt (one_sub_mul_sq_le_adamSecondMoment_succ h₀ h₁.le _ t i)

end Update

end TauCeti
