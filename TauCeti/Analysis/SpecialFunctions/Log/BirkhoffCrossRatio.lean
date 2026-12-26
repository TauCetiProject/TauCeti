/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# The scalar estimates behind Birkhoff's contraction theorem

This file collects the scalar inequalities behind Birkhoff's contraction theorem for Hilbert's
projective metric (`Matrix.hilbertProjectiveDist_mulVec_le` in
`TauCeti/Data/Matrix/BirkhoffContraction.lean`, and `PointedCone.birkhoff_contraction` in
`TauCeti/Analysis/Convex/Cone/HilbertProjectiveDist.lean`). They contain no matrices or cones.

For `l ≥ 1`, the function `σ ↦ log ((1 + l * exp σ) / (l + exp σ))` vanishes at `σ = 0` and has
derivative `l * exp σ / (1 + l * exp σ) - exp σ / (l + exp σ)`, which is at most
`(l - 1) / (l + 1)` (with equality at `σ = 0`). It is therefore bounded by `(l - 1) / (l + 1) * σ`
for `σ ≥ 0`. Writing `l = exp (Δ / 2)`, the slope is `tanh (Δ / 4)`.

Combined with a polynomial inequality, this gives the following for `R ≥ 1`, `l ≥ 1`,
nonnegative `α, β, β'` and arbitrary `α'`. The logarithmic cross ratio of the pairs
`(R * α + β, α + β)` and `(R * α' + β', α' + β')` is at most `(l - 1) / (l + 1) * log R`
whenever `α * β' ≤ l ^ 2 * (β * α')`, that is, for positive `β, α'`, whenever the pairs `(α, β)`
and `(α', β')` themselves have cross ratio `α * β' / (β * α')` at most `l ^ 2`. This is Birkhoff's
theorem in two dimensions.

## Main results

* `TauCeti.log_one_add_mul_exp_div_add_exp_le`:
  `log ((1 + l * exp σ) / (l + exp σ)) ≤ (l - 1) / (l + 1) * σ` for `1 ≤ l` and `0 ≤ σ`.
* `TauCeti.birkhoff_cross_ratio_le`: the cross-ratio bound by
  `((1 + l * s) / (l + s)) ^ 2` for `1 ≤ s` and `1 ≤ l`.
* `TauCeti.log_birkhoff_cross_ratio_le`: the two-dimensional form of Birkhoff's theorem, for
  `1 ≤ R` and `1 ≤ l`.
* `TauCeti.log_birkhoff_div_le_tanh_mul_log`: the same bound with slope `tanh (Δ / 4)`, in the
  form used for Birkhoff's theorem on cones (`PointedCone.birkhoff_contraction`).
* `TauCeti.log_sub_sub_le_of_bounds`: a one-sided estimate for the signed difference of two
  logarithmic ratios, used for the half-step contraction of the Schrödinger system.

## References

* G. Birkhoff, *Extensions of Jentzsch's theorem*, Trans. Amer. Math. Soc. 85 (1957), 219--227.
* E. Seneta, *Non-negative Matrices and Markov Chains*, Springer (2006), Chapter 3.
-/

public section

open Real

namespace TauCeti

/-- For `1 ≤ l` and `0 ≤ σ`, `log ((1 + l * exp σ) / (l + exp σ)) ≤ (l - 1) / (l + 1) * σ`. -/
theorem log_one_add_mul_exp_div_add_exp_le {l σ : ℝ} (hl : 1 ≤ l) (hσ : 0 ≤ σ) :
    log ((1 + l * exp σ) / (l + exp σ)) ≤ (l - 1) / (l + 1) * σ := by
  -- both sides vanish at `σ = 0`, and the derivative of the left side is at most
  -- `(l - 1) / (l + 1)`
  have hpos₁ : ∀ t, 0 < 1 + l * exp t := fun t ↦ by positivity
  have hpos₂ : ∀ t, 0 < l + exp t := fun t ↦ by positivity
  have hderiv : ∀ t, HasDerivAt
      (fun t ↦ (l - 1) / (l + 1) * t - (log (1 + l * exp t) - log (l + exp t)))
      ((l - 1) / (l + 1) - (l * exp t / (1 + l * exp t) - exp t / (l + exp t))) t := fun t ↦ by
    have := ((hasDerivAt_id t).const_mul ((l - 1) / (l + 1))).sub
      ((((hasDerivAt_exp t).const_mul l).const_add 1).log (hpos₁ t).ne' |>.sub
        (((hasDerivAt_exp t).const_add l).log (hpos₂ t).ne'))
    exact this.congr_deriv (by ring)
  have hmono := monotone_of_hasDerivAt_nonneg hderiv fun t ↦ by
    rw [Pi.zero_apply, sub_nonneg, div_sub_div _ _ (hpos₁ t).ne' (hpos₂ t).ne',
      div_le_div_iff₀ (mul_pos (hpos₁ t) (hpos₂ t)) (by linarith)]
    linear_combination mul_nonneg (mul_nonneg (sub_nonneg.2 hl) (zero_le_one.trans hl))
      (sq_nonneg (exp t - 1))
  have := hmono hσ
  simp only [mul_zero, exp_zero, mul_one, add_comm (1 : ℝ) l, sub_self] at this
  rw [log_div (hpos₁ σ).ne' (hpos₂ σ).ne']
  linarith

/-- If `α' < 0`, then the inequality `α * β' ≤ l ^ 2 * (β * α')` with `α, β, β' ≥ 0` and `1 ≤ l`
forces `β = 0` and `α * β' = 0`, so for every `c ≠ 0` the cross ratio of `(c * α + β, α + β)` and
`(c * α' + β', α' + β')` is `0` or `1`. -/
private theorem cross_ratio_eq_zero_or_one_of_birkhoff_of_neg {α β α' β' c l : ℝ} (hc : c ≠ 0)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hβ' : 0 ≤ β') (hα' : α' < 0) (hl : 1 ≤ l)
    (h : α * β' ≤ l ^ 2 * (β * α')) :
    (c * α + β) * (α' + β') / ((α + β) * (c * α' + β')) = 0 ∨
      (c * α + β) * (α' + β') / ((α + β) * (c * α' + β')) = 1 := by
  have hl2 : 0 < l ^ 2 := pow_pos (zero_lt_one.trans_le hl) 2
  have h1 : l ^ 2 * (β * α') ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hl2.le (mul_nonpos_of_nonneg_of_nonpos hβ hα'.le)
  have hαβ' : α * β' = 0 := le_antisymm (h.trans h1) (mul_nonneg hα hβ')
  obtain rfl : β = 0 := by
    by_contra hβ0
    have : l ^ 2 * (β * α') < 0 :=
      mul_neg_of_pos_of_neg hl2 (mul_neg_of_pos_of_neg (lt_of_le_of_ne hβ (Ne.symm hβ0)) hα')
    linarith
  rcases hα.eq_or_lt with rfl | hαpos
  · left
    simp
  right
  obtain rfl : β' = 0 := (mul_eq_zero.mp hαβ').resolve_left hαpos.ne'
  have hα'0 : α' ≠ 0 := hα'.ne
  field_simp
  ring

/-- The two-dimensional cross-ratio inequality behind Birkhoff's theorem. Let `1 ≤ s` and
`1 ≤ l`, let `α, β, β'` be nonnegative, and let `α'` be arbitrary with
`α * β' ≤ l ^ 2 * (β * α')`. Then the cross ratio of `(s ^ 2 * α + β, α + β)` and
`(s ^ 2 * α' + β', α' + β')` is at most `((1 + l * s) / (l + s)) ^ 2`. -/
theorem birkhoff_cross_ratio_le {α β α' β' s l : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hβ' : 0 ≤ β') (hs : 1 ≤ s) (hl : 1 ≤ l) (h : α * β' ≤ l ^ 2 * (β * α')) :
    (s ^ 2 * α + β) * (α' + β') / ((α + β) * (s ^ 2 * α' + β')) ≤
      ((1 + l * s) / (l + s)) ^ 2 := by
  by_cases hα' : 0 ≤ α'
  swap
  · -- A negative `α'` makes the cross ratio `0` or `1`.
    rcases cross_ratio_eq_zero_or_one_of_birkhoff_of_neg (c := s ^ 2) (by positivity) hα hβ hβ'
      (not_le.mp hα') hl h with h0 | h1
    · rw [h0]
      positivity
    have hls : l + s ≤ 1 + l * s := by nlinarith
    rw [h1, div_pow]
    refine (one_le_div (by positivity)).2 ?_
    exact pow_le_pow_left₀ (by linarith) hls 2
  rcases (by positivity : 0 ≤ (α + β) * (s ^ 2 * α' + β')).eq_or_lt with hD | hD
  · rw [← hD, div_zero]
    positivity
  have hα'β' : 0 < l ^ 2 * α' + β' := by
    rcases hα'.eq_or_lt with rfl | hα'
    · simpa using pos_of_mul_pos_right hD (by positivity)
    · positivity
  have hs2 : 0 ≤ s ^ 2 - 1 := by nlinarith
  have hl2 : 0 ≤ l ^ 2 - 1 := by nlinarith
  rw [div_pow, div_le_div_iff₀ hD (by positivity)]
  -- increasing the ratio `α / β` up to `l ^ 2 * α' / β'` only increases the left side
  have h₁ : (s ^ 2 * α + β) * (l ^ 2 * α' + β') ≤ (s ^ 2 * (l ^ 2 * α') + β') * (α + β) := by
    linear_combination mul_le_mul_of_nonneg_left h hs2
  -- at the extreme ratio the difference is `(l ^ 2 - 1) * (s ^ 2 - 1) * (l * s * α' - β') ^ 2`
  have h₂ : (s ^ 2 * (l ^ 2 * α') + β') * (α' + β') * (l + s) ^ 2 ≤
      (1 + l * s) ^ 2 * ((l ^ 2 * α' + β') * (s ^ 2 * α' + β')) := by
    linear_combination mul_nonneg (mul_nonneg hl2 hs2) (sq_nonneg (l * s * α' - β'))
  refine le_of_mul_le_mul_right ?_ hα'β'
  linear_combination mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (α' + β') * (l + s) ^ 2) +
    mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ α + β)

/-- The two-dimensional form of Birkhoff's theorem: for `R ≥ 1`, `l ≥ 1`, nonnegative `α, β, β'`
and arbitrary `α'` with `α * β' ≤ l ^ 2 * (β * α')`, the logarithmic cross ratio of
`(R * α + β, α + β)` and `(R * α' + β', α' + β')` is at most `(l - 1) / (l + 1) * log R`. -/
theorem log_birkhoff_cross_ratio_le {α β α' β' R l : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hβ' : 0 ≤ β') (hR : 1 ≤ R) (hl : 1 ≤ l) (h : α * β' ≤ l ^ 2 * (β * α')) :
    log ((R * α + β) * (α' + β') / ((α + β) * (R * α' + β'))) ≤
      (l - 1) / (l + 1) * log R := by
  have hσ : 0 ≤ log R / 2 := by linarith [log_nonneg hR]
  have hle := birkhoff_cross_ratio_le hα hβ hβ' (one_le_exp hσ) hl h
  rw [sq (exp _), ← exp_add, add_halves, exp_log (by linarith)] at hle
  have hnn : 0 ≤ (R * α + β) * (α' + β') / ((α + β) * (R * α' + β')) := by
    by_cases hα' : 0 ≤ α'
    · positivity
    -- A negative `α'` makes the cross ratio `0` or `1`.
    rcases cross_ratio_eq_zero_or_one_of_birkhoff_of_neg (c := R) (by positivity) hα hβ hβ'
      (not_le.mp hα') hl h with h0 | h1
    · rw [h0]
    · rw [h1]
      exact zero_le_one
  rcases hnn.eq_or_lt with h0 | h0
  · rw [← h0, log_zero]
    exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (log_nonneg hR)
  refine (log_le_log h0 hle).trans ?_
  rw [log_pow, Nat.cast_ofNat]
  linarith [log_one_add_mul_exp_div_add_exp_le hl hσ]

/-- The scalar core of Birkhoff's theorem for cones, with the slope written as a hyperbolic
tangent: for `0 < a ≤ b`, `0 < α ≤ β` and `log (β / α) ≤ Δ`, the constants
`a' = (b + β * a) / (1 + β)` and `b' = (b + α * a) / (1 + α)` satisfy
`log (b' / a') ≤ tanh (Δ / 4) * log (b / a)`. This is `TauCeti.log_birkhoff_cross_ratio_le`
for `R = b / a` and `l = exp (Δ / 2)`. -/
theorem log_birkhoff_div_le_tanh_mul_log {a b α β Δ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hα : 0 < α) (hαβ : α ≤ β) (hl : log (β / α) ≤ Δ) :
    log ((b + α * a) / (1 + α) / ((b + β * a) / (1 + β))) ≤ tanh (Δ / 4) * log (b / a) := by
  have hβ : 0 < β := hα.trans_le hαβ
  have hΔ₀ : 0 ≤ Δ := (log_nonneg ((one_le_div hα).2 hαβ)).trans hl
  have hβα : 1 * β ≤ exp (Δ / 2) ^ 2 * (α * 1) := by
    rw [sq, ← exp_add, add_halves, one_mul, mul_one, ← div_le_iff₀ hα,
      ← log_le_iff_le_exp (div_pos hβ hα)]
    exact hl
  have key := log_birkhoff_cross_ratio_le zero_le_one hα.le hβ.le
    ((one_le_div ha).2 hab) (one_le_exp (by linarith)) hβα
  rw [← tanh_half, div_div, show (2 : ℝ) * 2 = 4 by norm_num] at key
  have : 0 < 1 + α := by linarith
  have : 0 < 1 + β := by linarith
  convert key using 2
  field_simp

/-- **A one-sided scalar estimate for the half-step contraction of the Schrödinger system.** For
a positive real `B₂` and `0 ≤ M` with `exp m * A₂ ≤ A₁ ≤ exp (m + ω) * A₂`,
`exp (-2M) * B₂ ≤ A₂` and `exp (-2M) * (A₁ - exp m * A₂) ≤ B₁ - exp m * B₂`, the signed difference
`(log A₁ - log A₂) - (log B₁ - log B₂)` is at most `(1 - exp (-4M)) * ω`. Only this one-sided bound
is claimed. -/
theorem log_sub_sub_le_of_bounds {A₁ A₂ B₁ B₂ M m ω : ℝ} (hM0 : 0 ≤ M)
    (hB₂ : 0 < B₂) (hA₁lo : exp m * A₂ ≤ A₁)
    (hA₁hi : A₁ ≤ exp (m + ω) * A₂) (hB₂A₂ : exp (-(2 * M)) * B₂ ≤ A₂)
    (hBA : exp (-(2 * M)) * (A₁ - exp m * A₂) ≤ B₁ - exp m * B₂) :
    (log A₁ - log A₂) - (log B₁ - log B₂) ≤ (1 - exp (-(4 * M))) * ω := by
  have hA₂ : 0 < A₂ := lt_of_lt_of_le (mul_pos (exp_pos (-(2 * M))) hB₂) hB₂A₂
  have hA₁ : 0 < A₁ := lt_of_lt_of_le (mul_pos (exp_pos m) hA₂) hA₁lo
  have hB₁ : 0 < B₁ := by
    have := mul_nonneg (exp_pos (-(2 * M))).le (sub_nonneg.2 hA₁lo)
    linarith [mul_pos (exp_pos m) hB₂]
  -- With `s = exp (-4M)`: `s * A₁ * B₂ + (1 - s) * exp m * A₂ * B₂ ≤ B₁ * A₂`.
  have hss : exp (-(2 * M)) * exp (-(2 * M)) = exp (-(4 * M)) := by
    rw [← exp_add]
    ring_nf
  set s := exp (-(4 * M))
  have hkey : s * A₁ * B₂ + (1 - s) * exp m * A₂ * B₂ ≤ B₁ * A₂ := by
    have h₁ : 0 ≤ A₁ - exp m * A₂ := sub_nonneg.2 hA₁lo
    have h₂ := mul_le_mul hBA hB₂A₂ (by positivity)
      ((mul_nonneg (exp_pos _).le h₁).trans hBA)
    have h₃ : exp (-(2 * M)) * (A₁ - exp m * A₂) * (exp (-(2 * M)) * B₂) =
        s * (A₁ - exp m * A₂) * B₂ := by
      rw [← hss]
      ring
    rw [h₃] at h₂
    linarith
  -- With `E = exp ((1 - s) * ω)`, convexity of `exp` and `A₁ ≤ exp (m + ω) * A₂` give
  -- `A₁ ≤ E * (s * A₁ + (1 - s) * exp m * A₂)`, which with `hkey` yields `A₁ * B₂ ≤ E * (A₂ * B₁)`.
  have hs0 : 0 < s := exp_pos _
  have hs1 : s ≤ 1 := exp_le_one_iff.2 (by linarith)
  have hconv : exp (s * ω) ≤ s * exp ω + (1 - s) := by
    simpa using convexOn_exp.2 (Set.mem_univ ω) (Set.mem_univ 0) hs0.le (sub_nonneg.2 hs1) (by ring)
  set E := exp ((1 - s) * ω)
  have hE : E * exp (s * ω) = exp ω := by
    rw [← exp_add]
    ring_nf
  have hEpos : 0 < E := exp_pos _
  have h₁ : A₁ * exp ω ≤
      E * (s * A₁ * exp ω + (1 - s) * exp m * exp ω * A₂) := by
    have h₁a : A₁ * exp ω = E * A₁ * exp (s * ω) := by
      rw [← hE]
      ring
    have h₁b := mul_le_mul_of_nonneg_left hconv (mul_nonneg hEpos.le hA₁.le)
    have h₁c := mul_le_mul_of_nonneg_left ((exp_add m ω) ▸ hA₁hi)
      (mul_nonneg hEpos.le (sub_nonneg.2 hs1))
    linarith
  have h₂ : A₁ ≤ E * (s * A₁ + (1 - s) * exp m * A₂) := by
    have hω0 := exp_pos ω
    nlinarith [h₁]
  have hmain : A₁ * B₂ ≤ E * (A₂ * B₁) := by nlinarith [hkey, h₂, hB₂, hEpos]
  have := log_le_log (by positivity) hmain
  rw [log_mul hA₁.ne' hB₂.ne', log_mul (exp_pos _).ne' (by positivity),
    log_exp, log_mul hA₂.ne' hB₁.ne'] at this
  linarith

end TauCeti
