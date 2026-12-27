/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.LayerCake

/-!
# Exponential tails on a set, and exponential averages

Let `μ` be a measure, `S` a set and `g` a real function. This file passes from superlevel sets of
`g` in `S` whose measures halve along the multiples of a level `a` to the tail bound
`2 exp (-(log 2) s / a) μ(S)`, and from such tail bounds to a bound for the average of `exp (σ g)`
over `S`.

## Main results

* `TauCeti.measure_lt_le_two_mul_exp_of_forall_measure_lt_le`: geometric decay along the multiples
  of a level gives an exponential tail bound.
* `Filter.EventuallyLE.setLAverage_exp_mul_le_two_of_forall_measure_lt_le`: exponential tail bounds
  make the exponential average at most `2`.
-/

public section

namespace TauCeti

open MeasureTheory Set
open scoped ENNReal NNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {S : Set α} {g : α → ℝ}

/-- **Exponential tails from geometric decay.** If `μ {x ∈ S : g x > N a} ≤ 2⁻ᴺ μ(S)` for every
natural number `N`, then `μ {x ∈ S : g x > s} ≤ 2 exp (-(log 2) s / a) μ(S)` for every real `s`.
If `a = 0`, the exponential is `1`, by the convention `s / 0 = 0`. -/
theorem measure_lt_le_two_mul_exp_of_forall_measure_lt_le {a : ℝ≥0}
    (h : ∀ N : ℕ, μ {x ∈ S | N * a < g x} ≤ 2⁻¹ ^ N * μ S) (s : ℝ) :
    μ {x ∈ S | s < g x} ≤ ENNReal.ofReal (2 * Real.exp (-(Real.log 2 * s / a))) * μ S := by
  set N := ⌊s / a⌋₊
  -- The set lies in the superlevel set at `N a ≤ s`, of measure at most `2⁻ᴺ μ(S)`.
  have hN : μ {x ∈ S | s < g x} ≤ 2⁻¹ ^ N * μ S := by
    rcases le_or_gt s 0 with hs | hs
    · have hN0 : N = 0 := Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs a.coe_nonneg)
      rw [hN0, pow_zero, one_mul]
      exact measure_mono (sep_subset _ _)
    have hNa : N * a ≤ s :=
      mul_le_of_le_div₀ hs.le a.coe_nonneg (Nat.floor_le (div_nonneg hs.le a.coe_nonneg))
    exact (h N).trans' (measure_mono fun x hx ↦ ⟨hx.1, hNa.trans_lt hx.2⟩)
  refine hN.trans (mul_le_mul_left ?_ _)
  -- Since `s / a < N + 1`, `2⁻ᴺ ≤ 2 exp (-(log 2) s / a)`.
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos,
    ← ENNReal.ofReal_pow (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (2 : ℝ)⁻¹ ^ N = Real.exp (-(N * Real.log 2)) := by
        rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log two_pos, inv_pow]
    _ ≤ Real.exp (Real.log 2 + -(Real.log 2 * s / a)) := by
        refine Real.exp_le_exp.2 ?_
        have := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (s / a)) (Real.log_pos one_lt_two)
        rw [mul_div_assoc]
        linarith
    _ = 2 * Real.exp (-(Real.log 2 * s / a)) := by rw [Real.exp_add, Real.exp_log two_pos]

/-- **Exponential averages from exponential tails.** Let `g` be almost everywhere measurable and
nonnegative on `S`, with `μ {x ∈ S : g x > s} ≤ 2 exp (-(log 2) s / a) μ(S)` for all `s > 0` and all
`a > 0` with `a ≥ A`. If `3 σ A ≤ log 2`, then `⨍_S exp (σ g) ≤ 2`. -/
theorem _root_.Filter.EventuallyLE.setLAverage_exp_mul_le_two_of_forall_measure_lt_le
    (hg0 : 0 ≤ᵐ[μ.restrict S] g)
    (hg : AEMeasurable g (μ.restrict S)) {A σ : ℝ} (hσ : 3 * σ * A ≤ Real.log 2)
    (h : ∀ a : ℝ, 0 < a → A ≤ a → ∀ s : ℝ, 0 < s →
      μ {x ∈ S | s < g x} ≤ ENNReal.ofReal (2 * Real.exp (-(Real.log 2 * s / a))) * μ S) :
    ⨍⁻ x in S, ENNReal.ofReal (Real.exp (σ * g x)) ∂μ ≤ 2 := by
  rcases eq_or_ne (μ S) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  rcases eq_or_ne (μ S) ∞ with htop | htop
  · simp [setLAverage_eq, htop]
  rw [setLAverage_eq, ENNReal.div_le_iff h0 htop]
  rcases le_or_gt σ 0 with hσ0 | hσ0
  · -- For `σ ≤ 0` the integrand is at most `1`.
    calc _ ≤ ∫⁻ _ in S, 1 ∂μ := lintegral_mono_ae (hg0.mono fun x hx ↦ ENNReal.ofReal_le_one.2
            (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hσ0 hx)))
      _ = μ S := setLIntegral_one S
      _ ≤ 2 * μ S := le_mul_of_one_le_left' one_le_two
  -- For `a = log 2 / (3 σ)` the tails decay at the rate `3 σ`.
  have h3σ : 0 < 3 * σ := by positivity
  have hA : A ≤ Real.log 2 / (3 * σ) := (le_div_iff₀' h3σ).2 hσ
  have hrate (s : ℝ) : Real.log 2 * s / (Real.log 2 / (3 * σ)) = 3 * σ * s := by
    have := (Real.log_pos one_lt_two).ne'
    field_simp
  have hexp := Filter.EventuallyLE.lintegral_exp_mul_le_of_measure_lt_le hg0 hg
    (a := 2 * μ S) (c := 3 * σ) (σ := σ) (by linarith) fun s hs ↦ by
      have hmeas : NullMeasurableSet {x | s < g x} (μ.restrict S) :=
        nullMeasurableSet_lt aemeasurable_const hg
      rw [Measure.restrict_apply₀ hmeas, inter_comm]
      refine (h _ (div_pos (Real.log_pos one_lt_two) h3σ) hA s hs).trans_eq ?_
      rw [hrate, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      ring
  have hhalf : σ / (3 * σ - σ) = 2⁻¹ := by
    field_simp
    ring
  have hhalf' : 2 * μ S * ENNReal.ofReal (σ / (3 * σ - σ)) = μ S := by
    rw [hhalf, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, mul_right_comm,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  exact hexp.trans_eq (by rw [Measure.restrict_apply_univ, hhalf', two_mul])

end TauCeti
