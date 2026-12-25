/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Averages over a parabola of functions with half-exponential decay

A function `h : ℝ → ℝ` has *half-exponential decay* (`TauCeti.HalfExpDecay`) if it is continuous
and `O(exp (-u / 2))` on every half-line `[a, ∞)`. For such `h` and `c > 0`, the average
`x ↦ ∫ t in (0, ∞), h (c * (x + t ^ 2))` over a parabola is defined by an absolutely convergent
integral, can be differentiated under the integral sign when `h'` also has half-exponential decay,
and decreases faster than any power of `x` at `+∞`.

## Main results

* `TauCeti.HalfExpDecay`: continuity and the bounds `|h u| ≤ K exp (-u / 2)` on half-lines.
* `TauCeti.HalfExpDecay.add`, `TauCeti.HalfExpDecay.const_mul`, `TauCeti.HalfExpDecay.neg`,
  `TauCeti.HalfExpDecay.sub`: these functions form a linear space.
* `TauCeti.halfExpDecay_of_abs_le_mul_exp_neg`: a continuous function that is `O(exp (-u))` on
  half-lines has half-exponential decay, and so has its product with `u`.
* `TauCeti.HalfExpDecay.integrable`: `t ↦ h (c * (x + t ^ 2))` is integrable.
* `TauCeti.HalfExpDecay.hasDerivAt_integral`: differentiation under the integral sign.
* `TauCeti.HalfExpDecay.tendsto_pow_mul_integral`: rapid decrease of the averages.

The differentiation under the integral sign follows B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Airy/SquareTools.lean`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

/-- `h : ℝ → ℝ` is continuous and `O(exp (-u / 2))` on every half-line `[a, ∞)`. -/
structure HalfExpDecay (h : ℝ → ℝ) : Prop where
  /-- A function with half-exponential decay is continuous. -/
  continuous : Continuous h
  /-- On every half-line `[a, ∞)`, `|h u|` is at most a multiple of `exp (-u / 2)`. -/
  bound (a : ℝ) : ∃ K, 0 ≤ K ∧ ∀ u, a ≤ u → |h u| ≤ K * Real.exp (-u / 2)

/-- Half-exponential decay is preserved by addition. -/
theorem HalfExpDecay.add {g h : ℝ → ℝ} (hg : HalfExpDecay g) (hh : HalfExpDecay h) :
    HalfExpDecay fun u ↦ g u + h u := by
  refine ⟨hg.continuous.add hh.continuous, fun a ↦ ?_⟩
  obtain ⟨K, hK, hgK⟩ := hg.bound a
  obtain ⟨L, hL, hhL⟩ := hh.bound a
  refine ⟨K + L, by positivity, fun u hu ↦ ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hgK u hu) (hhL u hu))

/-- Half-exponential decay is preserved by multiplication by a constant. -/
theorem HalfExpDecay.const_mul {h : ℝ → ℝ} (hh : HalfExpDecay h) (a : ℝ) :
    HalfExpDecay fun u ↦ a * h u := by
  refine ⟨hh.continuous.const_mul a, fun b ↦ ?_⟩
  obtain ⟨K, hK, hhK⟩ := hh.bound b
  refine ⟨|a| * K, by positivity, fun u hu ↦ ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hhK u hu) (abs_nonneg a)

/-- Half-exponential decay is preserved by negation. -/
theorem HalfExpDecay.neg {h : ℝ → ℝ} (hh : HalfExpDecay h) : HalfExpDecay fun u ↦ -h u := by
  simpa only [neg_one_mul] using hh.const_mul (-1)

/-- Half-exponential decay is preserved by subtraction. -/
theorem HalfExpDecay.sub {g h : ℝ → ℝ} (hg : HalfExpDecay g) (hh : HalfExpDecay h) :
    HalfExpDecay fun u ↦ g u - h u := by
  simpa only [sub_eq_add_neg] using hg.add hh.neg

/-- A function with half-exponential decay tends to `0` at `+∞`. -/
theorem HalfExpDecay.tendsto {h : ℝ → ℝ} (hh : HalfExpDecay h) :
    Tendsto h atTop (𝓝 0) := by
  obtain ⟨K, -, hK⟩ := hh.bound 0
  have hlim : Tendsto (fun u : ℝ ↦ K * Real.exp (-u / 2)) atTop (𝓝 0) := by
    simpa [neg_div] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_div_const two_pos)).const_mul K
  exact squeeze_zero_norm' ((eventually_ge_atTop 0).mono hK) hlim

/-- A continuous function bounded by a multiple of `exp (-u)` on every half-line `[a, ∞)` has
half-exponential decay, and so has its product with `u`. -/
theorem halfExpDecay_of_abs_le_mul_exp_neg {h : ℝ → ℝ} (hc : Continuous h)
    (hb : ∀ a, ∃ C, ∀ u, a ≤ u → |h u| ≤ C * Real.exp (-u)) :
    HalfExpDecay h ∧ HalfExpDecay fun u ↦ u * h u := by
  have key (a : ℝ) : ∃ K, 0 ≤ K ∧ ∀ u, a ≤ u → (1 + |u|) * |h u| ≤ K * Real.exp (-u / 2) := by
    obtain ⟨C, hC⟩ := hb a
    have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left
      ((abs_nonneg _).trans (hC a le_rfl)) (Real.exp_pos _)
    refine ⟨C * (2 * Real.exp |a|), by positivity, fun u hu ↦ ?_⟩
    have h1 : 1 + |u| ≤ 2 * Real.exp |a| * Real.exp (u / 2) := by
      have h2 : |u| / 2 ≤ |a| + u / 2 := by
        rcases abs_cases u with h | h <;> linarith [neg_abs_le a, abs_nonneg a]
      calc 1 + |u| ≤ 2 * Real.exp (|u| / 2) := by linarith [Real.add_one_le_exp (|u| / 2)]
        _ ≤ 2 * Real.exp (|a| + u / 2) := by gcongr
        _ = _ := by rw [Real.exp_add, mul_assoc]
    calc (1 + |u|) * |h u|
        ≤ 2 * Real.exp |a| * Real.exp (u / 2) * (C * Real.exp (-u)) := by gcongr; exact hC u hu
      _ = C * (2 * Real.exp |a|) * (Real.exp (u / 2) * Real.exp (-u)) := by ring
      _ = _ := by rw [← Real.exp_add]; ring_nf
  refine ⟨⟨hc, fun a ↦ ?_⟩, ⟨continuous_id.mul hc, fun a ↦ ?_⟩⟩ <;>
    obtain ⟨K, hK, h⟩ := key a <;> refine ⟨K, hK, fun u hu ↦ le_trans ?_ (h u hu)⟩
  · exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [abs_nonneg u])
  · rw [abs_mul]
    gcongr
    linarith

section Average

variable {h h' : ℝ → ℝ} {c : ℝ}

/-- The Gaussian bound for `h (c * (x + t ^ 2))`, uniform in `x ≥ b`, for `h` with
half-exponential decay and `c > 0`. -/
theorem HalfExpDecay.exists_abs_comp_le (hh : HalfExpDecay h) (hc : 0 < c) (b : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ x, b ≤ x → ∀ t : ℝ, |h (c * (x + t ^ 2))| ≤
      K * Real.exp (-(c / 2) * x) * Real.exp (-(c / 2) * t ^ 2) := by
  obtain ⟨K, hK, hb⟩ := hh.bound (c * b)
  refine ⟨K, hK, fun x hx t ↦ (hb _ (by gcongr; nlinarith [sq_nonneg t])).trans_eq ?_⟩
  rw [mul_assoc, ← Real.exp_add]
  ring_nf

/-- For `h` with half-exponential decay, `c > 0` and real `x`, the function
`t ↦ h (c * (x + t ^ 2))` is integrable on `ℝ`. -/
theorem HalfExpDecay.integrable (hh : HalfExpDecay h) (hc : 0 < c) (x : ℝ) :
    Integrable fun t : ℝ ↦ h (c * (x + t ^ 2)) := by
  obtain ⟨K, -, hK⟩ := hh.exists_abs_comp_le hc x
  have := hh.continuous
  exact ((integrable_exp_neg_mul_sq (half_pos hc)).const_mul _).mono' (by fun_prop)
    (.of_forall fun t ↦ by simpa using hK x le_rfl t)

/-- Differentiation under the integral sign for `x ↦ ∫ t in Ioi 0, h (c * (x + t ^ 2))`, when
`h` and its derivative `h'` have half-exponential decay and `c > 0`. -/
theorem HalfExpDecay.hasDerivAt_integral (hh : HalfExpDecay h) (hh' : HalfExpDecay h')
    (hd : ∀ u, HasDerivAt h (h' u) u) (hc : 0 < c) (x₀ : ℝ) :
    HasDerivAt (fun x ↦ ∫ t in Ioi 0, h (c * (x + t ^ 2)))
      (c * ∫ t in Ioi 0, h' (c * (x₀ + t ^ 2))) x₀ := by
  obtain ⟨K, hK, hb⟩ := hh'.exists_abs_comp_le hc (x₀ - 1)
  have hcont := hh.continuous
  have hcont' := hh'.continuous
  rw [← integral_const_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F' := fun x t ↦ c * h' (c * (x + t ^ 2)))
    (bound := fun t ↦ c * (K * Real.exp (-(c / 2) * (x₀ - 1)) * Real.exp (-(c / 2) * t ^ 2)))
    (Ioi_mem_nhds (sub_one_lt x₀)) (.of_forall fun x ↦ ?_) (hh.integrable hc x₀).restrict
    ?_ (.of_forall fun t x (hx : x₀ - 1 < x) ↦ ?_)
    (((integrable_exp_neg_mul_sq (half_pos hc)).const_mul _).const_mul c).restrict
    (.of_forall fun t x _ ↦ ?_)).2
  · exact (by fun_prop : Continuous fun t : ℝ ↦ h (c * (x + t ^ 2))).aestronglyMeasurable
  · exact (by fun_prop : Continuous fun t : ℝ ↦ c * h' (c * (x₀ + t ^ 2))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos hc]
    refine mul_le_mul_of_nonneg_left ((hb x hx.le t).trans ?_) hc.le
    have : -(c / 2) * x ≤ -(c / 2) * (x₀ - 1) := by nlinarith
    gcongr
  · exact ((hd (c * (x + t ^ 2))).comp x
      (((hasDerivAt_id x).add_const (t ^ 2)).const_mul c)).congr_deriv (by ring)

/-- For `h` with half-exponential decay and `c > 0`, the averages
`∫ t in Ioi 0, h (c * (x + t ^ 2))` decrease faster than any power of `x` at `+∞`. -/
theorem HalfExpDecay.tendsto_pow_mul_integral (hh : HalfExpDecay h) (hc : 0 < c) (n : ℕ) :
    Tendsto (fun x ↦ x ^ n * ∫ t in Ioi 0, h (c * (x + t ^ 2))) atTop (𝓝 0) := by
  obtain ⟨K, -, hb⟩ := hh.exists_abs_comp_le hc 0
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n (c / 2) (half_pos hc)).mul_const
    (K * ∫ t in Ioi (0 : ℝ), Real.exp (-(c / 2) * t ^ 2))
  rw [zero_mul] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 0] with x hx
  have hI : ‖∫ t in Ioi 0, h (c * (x + t ^ 2))‖ ≤
      K * Real.exp (-(c / 2) * x) * ∫ t in Ioi (0 : ℝ), Real.exp (-(c / 2) * t ^ 2) := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le
      ((integrable_exp_neg_mul_sq (half_pos hc)).const_mul _).integrableOn
      (.of_forall fun t ↦ hb x hx t)
  rw [norm_mul, norm_pow, Real.norm_of_nonneg hx, Real.rpow_natCast]
  exact (mul_le_mul_of_nonneg_left hI (by positivity)).trans_eq (by ring)

end Average

end TauCeti
