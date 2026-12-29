/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# `Lᵖ` norm bounds from pointwise bounds with a constant on a set of finite measure

If `‖f‖ ≤ ε (‖g‖ + c 1_s)` almost everywhere for `f, g ∈ Lᵖ` and a set `s` of finite measure, then
`‖f‖_p ≤ ε (‖g‖_p + c μ(s) ^ (1 / p))` (`TauCeti.norm_le_mul_add_of_ae_norm_le_indicator`). Mathlib
has the case `c = 0`, `MeasureTheory.Lp.norm_le_mul_norm_of_ae_le_mul`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- A pointwise bound by a multiple of the norm of an `Lᵖ` function plus a constant on a set of
finite measure is a bound of the `Lᵖ` norm: if `‖f‖ ≤ ε (‖g‖ + c 1_s)` almost everywhere, then
`‖f‖_p ≤ ε (‖g‖_p + c μ(s) ^ (1 / p))`. For `p = ∞` the last factor is `1`. -/
theorem norm_le_mul_add_of_ae_norm_le_indicator {α E F : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] [NormedAddCommGroup E] [NormedAddCommGroup F]
    {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) {f : Lp F p μ} {g : Lp E p μ} {ε c : ℝ}
    (hε : 0 ≤ ε) (hc : 0 ≤ c)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ε * (‖g x‖ + s.indicator (fun _ ↦ c) x)) :
    ‖f‖ ≤ ε * (‖g‖ + c * μ.real s ^ (1 / p.toReal)) := by
  set N : Lp ℝ p μ := (Lp.memLp g).norm.toLp _
  have hN : ‖N‖ = ‖g‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable g), Lp.norm_def]
  have hG := norm_indicatorConstLp_le (p := p) (hs := hs) (hμs := hμs) (c := c)
  rw [Real.norm_of_nonneg hc] at hG
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (g := N + indicatorConstLp p hs hμs c) ?_).trans
    (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hN.le hG)) hε)
  filter_upwards [h, (Lp.memLp g).norm.coeFn_toLp, Lp.coeFn_add N (indicatorConstLp p hs hμs c),
    indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := hμs) (c := c)] with x h₁ h₂ h₃ h₄
  rw [h₃, Pi.add_apply, h₂, h₄]
  exact h₁.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hε)

end TauCeti
