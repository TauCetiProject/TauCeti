/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Order.Field.RatioMonotone

/-!
# Real inequalities

## Main results

* `Real.le_add_sq_div_two_mul_of_sq_div_le`: if `m ≤ b + d² / (2σ)` and the penalty `δ₀² / (2τ)`
  beats `c' - m + δ₀² / (2σ)` with `0 < τ ≤ σ`, then `c' ≤ b + d² / (2τ)` for every `d ≥ δ₀ ≥ 0`.
* `Real.prod_range_pow_succ_sub_one_pos`: for `1 < q` and `r : ℕ`,
  `0 < ∏_{i < r} (q ^ (i + 1) - 1)`.
* `Real.sub_mul_pow_mul_pow_choose_le_mul_prod_pow_sub_one`: for `1 ≤ q` and `r : ℕ`,
  `(q - r) * q ^ r * q ^ r.choose 2 ≤ q * ∏_{i < r} (q ^ (i + 1) - 1)`.
* `Real.le_add_sqrt_sq_add_one_mul_of_sq_le`: for `a ≥ 0`, `x ^ 2 ≤ a ^ 2 + 2 h a x` implies
  `x ≤ (h + √(h ^ 2 + 1)) a`, the larger root of `x ^ 2 - 2 h a x - a ^ 2`.
* `Real.abs_mul_div_sqrt_add_le`: for `α, ε, C ≥ 0`, if `|a| ≤ C √b` then
  `|α a / (√b + ε)| ≤ α C`, the coordinatewise bound on the steps of adaptive gradient methods.
* `Real.exists_le_mul_iff_exists_sq_le_mul_sq`: for nonnegative functions `f` and `g`, `f ≤ K g`
  for some `K` exactly when `f² ≤ K g²` for some `K`.
* `Real.le_mul_of_add_sq_div_le`: at `α = δ / c > 0`, the bound
  `D + r² / (2α) ≤ δ² / (2α) + α c² / 2` gives `D ≤ c δ`, the parameter choice that balances the
  two terms of a quadratic error estimate.
* `Real.monotoneOn_add_div_Ici_sqrt`: for `v ≥ 0`, `t + v / t` is monotone in `t ≥ √v`.
* `Real.max_sqrt_add_div_max_sqrt`: its value at `max t √v`, which is `2√v` for `t ≤ √v`.
* `Real.two_mul_sqrt_lt_abs_add_div`: for `v ≥ 0` and `|t| > √v`, `|t + v / t| > 2√v`.
-/

public section

namespace Real

/-- A quadratic penalty inequality: if `m ≤ b + d² / (2σ)` and the penalty
`δ₀² / (2τ)` already beats `c' - m + δ₀² / (2σ)` with `τ ≤ σ`, then every point at distance
`d ≥ δ₀` satisfies `c' ≤ b + d² / (2τ)`. -/
theorem le_add_sq_div_two_mul_of_sq_div_le {δ₀ d τ σ m b c' : ℝ} (hδ₀ : 0 ≤ δ₀) (hdδ : δ₀ ≤ d)
    (hτ₀ : 0 < τ) (hτσ : τ ≤ σ)
    (hτK : c' - m + δ₀ ^ 2 / (2 * σ) ≤ δ₀ ^ 2 / 2 * τ⁻¹) (h : m ≤ b + d ^ 2 / (2 * σ)) :
    c' ≤ b + d ^ 2 / (2 * τ) := by
  have hw : 0 ≤ 1 / (2 * τ) - 1 / (2 * σ) := by
    rw [sub_nonneg]
    gcongr
  have hsq : δ₀ ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hδ₀ hdδ 2
  have key : δ₀ ^ 2 * (1 / (2 * τ) - 1 / (2 * σ)) ≤ d ^ 2 * (1 / (2 * τ) - 1 / (2 * σ)) :=
    mul_le_mul_of_nonneg_right hsq hw
  have e₁ : δ₀ ^ 2 / 2 * τ⁻¹ = δ₀ ^ 2 / (2 * τ) := by field_simp
  have e₂ : d ^ 2 * (1 / (2 * τ) - 1 / (2 * σ)) = d ^ 2 / (2 * τ) - d ^ 2 / (2 * σ) := by ring
  have e₃ : δ₀ ^ 2 * (1 / (2 * τ) - 1 / (2 * σ)) = δ₀ ^ 2 / (2 * τ) - δ₀ ^ 2 / (2 * σ) := by
    ring
  linarith

/-- For any real `q > 1` and `r : ℕ`, the product `∏_{i < r} (q ^ (i + 1) - 1)` is strictly
positive. -/
theorem prod_range_pow_succ_sub_one_pos {q : ℝ} (hq : 1 < q) (r : ℕ) :
    0 < ∏ i ∈ Finset.range r, (q ^ (i + 1) - 1) :=
  Finset.prod_pos fun i _ ↦ sub_pos.mpr (one_lt_pow₀ hq i.succ_ne_zero)

/-- Finite-product Bernoulli-type lower bound: for `1 ≤ q` and `r : ℕ`,
`(q - r) * q ^ r * q ^ r.choose 2 ≤ q * ∏_{i < r} (q ^ (i + 1) - 1)`. -/
theorem sub_mul_pow_mul_pow_choose_le_mul_prod_pow_sub_one {q : ℝ} (hq : 1 ≤ q) (r : ℕ) :
    (q - (r : ℝ)) * q ^ r * q ^ r.choose 2 ≤ q * ∏ i ∈ Finset.range r, (q ^ (i + 1) - 1) := by
  induction r with
  | zero => simp
  | succ m ih =>
    have hstep : (q - ((m : ℝ) + 1)) * q ^ (m + 1) ≤ (q - (m : ℝ)) * (q ^ (m + 1) - 1) := by
      linarith only [le_self_pow₀ hq m.add_one_ne_zero, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hfac : 0 ≤ q ^ (m + 1) - 1 := sub_nonneg.mpr (one_le_pow₀ hq)
    rw [Nat.cast_succ, Finset.prod_range_succ, Nat.choose_succ_succ', Nat.choose_one_right]
    calc (q - ((m : ℝ) + 1)) * q ^ (m + 1) * q ^ (m + m.choose 2)
        = (q - ((m : ℝ) + 1)) * q ^ (m + 1) * (q ^ m.choose 2 * q ^ m) := by rw [pow_add]; ring
      _ ≤ (q - (m : ℝ)) * (q ^ (m + 1) - 1) * (q ^ m.choose 2 * q ^ m) := by gcongr
      _ = (q - (m : ℝ)) * q ^ m * q ^ m.choose 2 * (q ^ (m + 1) - 1) := by ring
      _ ≤ q * (∏ i ∈ Finset.range m, (q ^ (i + 1) - 1)) * (q ^ (m + 1) - 1) := by gcongr
      _ = q * ((∏ i ∈ Finset.range m, (q ^ (i + 1) - 1)) * (q ^ (m + 1) - 1)) := by ring

/-- **The larger root of a quadratic inequality.** If `a ≥ 0` and `x ^ 2 ≤ a ^ 2 + 2 h a x`, then
`x ≤ (h + √(h ^ 2 + 1)) a`, the larger root of `x ^ 2 - 2 h a x - a ^ 2`: completing the square
gives `(x - h a) ^ 2 ≤ a ^ 2 (h ^ 2 + 1)`. -/
theorem le_add_sqrt_sq_add_one_mul_of_sq_le {x a h : ℝ} (ha : 0 ≤ a)
    (hx : x ^ 2 ≤ a ^ 2 + 2 * h * a * x) : x ≤ (h + √(h ^ 2 + 1)) * a := by
  have hsq : (x - h * a) ^ 2 ≤ a ^ 2 * (h ^ 2 + 1) := by linear_combination hx
  have hle := le_sqrt_of_sq_le hsq
  rw [sqrt_mul (sq_nonneg a), sqrt_sq ha] at hle
  linarith

/-- A quotient `α * a / (√b + ε)`, as in a coordinate of an adaptive update, is at most `α * C` in
absolute value when `|a| ≤ C * √b`, for `α, ε, C ≥ 0`. The case `√b + ε = 0` needs no separate
treatment, since division by zero gives `0`. -/
theorem abs_mul_div_sqrt_add_le {α ε a b C : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (h : |a| ≤ C * √b) : |α * a / (√b + ε)| ≤ α * C := by
  have hd : 0 ≤ √b + ε := add_nonneg (sqrt_nonneg b) hε
  rw [abs_div, abs_mul, abs_of_nonneg hα, abs_of_nonneg hd]
  refine div_le_of_le_mul₀ hd (mul_nonneg hα hC) ?_
  calc α * |a| ≤ α * (C * √b) := by gcongr
    _ ≤ α * C * (√b + ε) := by nlinarith [mul_nonneg hα hC]

/-- For nonnegative functions `f` and `g`, there is a bound `f ≤ K g` for some `K` exactly when
there is a bound `f² ≤ K g²` for some `K`. -/
theorem exists_le_mul_iff_exists_sq_le_mul_sq {α : Type*} {f g : α → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, 0 ≤ g x) :
    (∃ K, ∀ x, f x ≤ K * g x) ↔ ∃ K, ∀ x, f x ^ 2 ≤ K * g x ^ 2 := by
  refine ⟨fun ⟨K, hK⟩ ↦ ⟨K ^ 2, fun x ↦ ?_⟩, fun ⟨K, hK⟩ ↦ ⟨√K, fun x ↦ ?_⟩⟩
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (hf x) (hK x) 2
  · rw [← sqrt_sq (hf x), ← sqrt_sq (hg x), ← sqrt_mul' K (sq_nonneg _)]
    exact sqrt_le_sqrt (hK x)

/-- At `α = δ / c > 0` the two terms of the bound `δ² / (2α) + α c² / 2` are both `c δ / 2`, so
`D + r² / (2α) ≤ δ² / (2α) + α c² / 2` gives `D ≤ c δ`. -/
theorem le_mul_of_add_sq_div_le {D r c α δ : ℝ} (hα : 0 < α) (hαδ : α = δ / c)
    (h : D + r ^ 2 / (2 * α) ≤ δ ^ 2 / (2 * α) + α / 2 * c ^ 2) : D ≤ c * δ := by
  have hc : c ≠ 0 := fun h0 ↦ hα.ne' (by rw [hαδ, h0, div_zero])
  have h1 : δ ^ 2 / (2 * α) + α / 2 * c ^ 2 = c * δ := by
    have hδ : δ = α * c := by rw [hαδ, div_mul_cancel₀ _ hc]
    rw [hδ]
    field_simp
    ring
  have h2 : 0 ≤ r ^ 2 / (2 * α) := by positivity
  linarith

/-- The two-point problem on distances. If `D`, `a`, `b` satisfy the triangle inequalities, then
`t (1 - t) D² ≤ (1 - t) a² + t b²` for every real `t`, and equality holds only for
`a = |t| D` and `b = |1 - t| D`. -/
theorem mul_one_sub_mul_sq_le_of_triangle {a b D t : ℝ}
    (h₁ : D ≤ a + b) (h₂ : a ≤ D + b) (h₃ : b ≤ D + a) :
    t * (1 - t) * D ^ 2 ≤ (1 - t) * a ^ 2 + t * b ^ 2 ∧
      ((1 - t) * a ^ 2 + t * b ^ 2 ≤ t * (1 - t) * D ^ 2 → a = |t| * D ∧ b = |1 - t| * D) := by
  -- Exchanging `a` and `b` replaces `t` by `1 - t`.
  wlog ht : 0 < t generalizing a b t
  · obtain ⟨h, h'⟩ := this (by linarith) h₃ h₂ (t := 1 - t) (by linarith)
    rw [sub_sub_cancel] at h h'
    exact ⟨by linarith, fun hle ↦ (h' (by linarith)).symm⟩
  have hD : 0 ≤ D := by linarith
  have hb : |D - a| ≤ b := abs_le.mpr ⟨by linarith, by linarith⟩
  -- The gap is (a - t D)² + t (b² - (D - a)²).
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hsq
  have hgap := mul_le_mul_of_nonneg_left hsq ht.le
  refine ⟨by linarith [sq_nonneg (a - t * D)], fun h ↦ ?_⟩
  have ha : a = t * D := sub_eq_zero.mp <| (pow_eq_zero_iff two_ne_zero).mp <|
    le_antisymm (by linarith) (sq_nonneg _)
  have heq : b = |D - a| := by
    apply (pow_left_inj₀ ((abs_nonneg _).trans hb) (abs_nonneg _) two_ne_zero).mp
    rw [sq_abs]
    exact le_antisymm (le_of_mul_le_mul_left (by linarith [sq_nonneg (a - t * D)]) ht) hsq
  rw [heq, ha, ← one_sub_mul, abs_mul, abs_of_nonneg hD, abs_of_pos ht]
  exact ⟨rfl, rfl⟩

/-- For `v ≥ 0` the function `t ↦ t + v / t` is monotone on `[√v, ∞)`. -/
theorem monotoneOn_add_div_Ici_sqrt {v : ℝ} (hv : 0 ≤ v) :
    MonotoneOn (fun t ↦ t + v / t) (Set.Ici √v) := by
  simpa only [sq_sqrt hv] using (TauCeti.strictMonoOn_add_sq_div (sqrt_nonneg v)).monotoneOn

/-- The value of `t ↦ t + v / t` at `max t √v` is `t + v / t` if `√v < t`, and its minimum `2√v` on
the positive half-line otherwise. -/
theorem max_sqrt_add_div_max_sqrt (t v : ℝ) :
    max t √v + v / max t √v = if √v < t then t + v / t else 2 * √v := by
  split_ifs with h
  · rw [max_eq_left h.le]
  · rw [max_eq_right (not_lt.1 h), div_sqrt, two_mul]

/-- For `v ≥ 0` and `|t| > √v`, the number `t + v / t` lies outside `[-2√v, 2√v]`. -/
theorem two_mul_sqrt_lt_abs_add_div {t v : ℝ} (hv : 0 ≤ v) (ht : √v < |t|) :
    2 * √v < |t + v / t| := by
  have h := TauCeti.strictMonoOn_add_sq_div (sqrt_nonneg v) Set.self_mem_Ici ht.le ht
  simp only [sq_sqrt hv, div_sqrt] at h
  rw [two_mul]
  rcases abs_cases t with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h'] at h
  · exact h.trans_le (le_abs_self _)
  · rw [div_neg, ← neg_add] at h
    exact h.trans_le (neg_le_abs _)

end Real
