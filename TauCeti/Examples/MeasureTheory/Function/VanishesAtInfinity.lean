/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Function.VanishesAtInfinity
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Checks for functions vanishing at infinity

* The indicator of the unit ball and `x ↦ (1 + ‖x‖²)^(-1/2)` vanish at infinity, and so does their
  sum.
* `x ↦ cos ⟪e, x⟫` does not vanish at infinity for `e ≠ 0`. Since `cos ⟪e, x⟫ + (-cos ⟪e, x⟫) = 0`,
  a sum can vanish at infinity when neither summand does.
* On the line, the indicator of `⋃ₙ [n, n + n⁻²]` is integrable and bounded but does not vanish at
  infinity: vanishing at infinity is not an integrability condition.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace Topology

namespace TauCeti.Examples.VanishesAtInfinity

section Normed

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (μ : Measure E)

/-- The indicator of the unit ball vanishes at infinity. -/
theorem vanishesAtInfinity_indicator_ball :
    VanishesAtInfinity ((ball (0 : E) 1).indicator fun _ ↦ (1 : ℝ)) μ :=
  vanishesAtInfinity_of_isBounded isBounded_ball (.of_forall fun _ hx ↦ indicator_of_notMem hx _)

/-- The function `x ↦ (1 + ‖x‖²)^(-1/2)` vanishes at infinity. -/
theorem vanishesAtInfinity_one_add_norm_sq_rpow :
    VanishesAtInfinity (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (-(1 / 2) : ℝ)) μ :=
  vanishesAtInfinity_of_tendsto <| (tendsto_rpow_neg_atTop one_half_pos).comp <|
    tendsto_atTop_add_const_left _ 1 <|
      (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop

/-- The sum of the two functions above vanishes at infinity. -/
example : VanishesAtInfinity (((ball (0 : E) 1).indicator fun _ ↦ (1 : ℝ)) +
    fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (-(1 / 2) : ℝ)) μ :=
  (vanishesAtInfinity_indicator_ball μ).add (vanishesAtInfinity_one_add_norm_sq_rpow μ)

end Normed

section Cos

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  (μ : Measure E) [μ.IsOpenPosMeasure] {e : E}

/-- The function `x ↦ cos ⟪e, x⟫` does not vanish at infinity: it is `1` at the points
`2πn ‖e‖⁻² e`. -/
theorem not_vanishesAtInfinity_cos_inner (he : e ≠ 0) :
    ¬ VanishesAtInfinity (fun x : E ↦ Real.cos ⟪e, x⟫) μ := by
  have hcont : Continuous fun x : E ↦ Real.cos ⟪e, x⟫ := by fun_prop
  rw [hcont.vanishesAtInfinity_iff_tendsto]
  intro h
  have he' : ‖e‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 he)
  have hx : Tendsto (fun n : ℕ ↦ (n * (2 * Real.pi) / ‖e‖ ^ 2) • e) atTop (cobounded E) := by
    refine tendsto_norm_atTop_iff_cobounded.1 ?_
    simp only [norm_smul]
    refine Tendsto.atTop_mul_const (norm_pos_iff.2 he) (tendsto_norm_atTop_atTop.comp ?_)
    exact (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)).atTop_div_const
      (by positivity)
  refine zero_ne_one (tendsto_nhds_unique (h.comp hx) (tendsto_const_nhds.congr fun n ↦ ?_))
  rw [Function.comp_apply, real_inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ he', Real.cos_nat_mul_two_pi]

/-- A sum can vanish at infinity when neither summand does. -/
example (he : e ≠ 0) :
    VanishesAtInfinity ((fun x : E ↦ Real.cos ⟪e, x⟫) + -fun x : E ↦ Real.cos ⟪e, x⟫) μ ∧
      ¬ VanishesAtInfinity (fun x : E ↦ Real.cos ⟪e, x⟫) μ ∧
        ¬ VanishesAtInfinity (-fun x : E ↦ Real.cos ⟪e, x⟫) μ :=
  ⟨by simp, not_vanishesAtInfinity_cos_inner μ he,
    vanishesAtInfinity_neg_iff.not.2 (not_vanishesAtInfinity_cos_inner μ he)⟩

end Cos

/-- The union of the intervals `[n, n + n⁻²]` for `n ≥ 1`. -/
def spikes : Set ℝ := ⋃ n : ℕ, Icc (n + 1 : ℝ) (n + 1 + ((n + 1 : ℝ) ^ 2)⁻¹)

theorem measurableSet_spikes : MeasurableSet spikes :=
  .iUnion fun _ ↦ measurableSet_Icc

/-- The indicator of `⋃ₙ [n, n + n⁻²]` is integrable. -/
theorem integrable_indicator_spikes : Integrable (spikes.indicator fun _ ↦ (1 : ℝ)) := by
  refine (integrable_indicator_iff measurableSet_spikes).2 (integrableOn_const ?_)
  refine ne_top_of_le_ne_top ?_ (measure_iUnion_le _)
  have hsum : Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2)⁻¹ := by
    simpa using (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
  simp only [Real.volume_Icc, add_sub_cancel_left]
  exact hsum.tsum_ofReal_ne_top

/-- The indicator of `⋃ₙ [n, n + n⁻²]` is essentially bounded. -/
theorem memLp_top_indicator_spikes : MemLp (spikes.indicator fun _ ↦ (1 : ℝ)) ∞ volume :=
  (memLp_top_const 1).indicator measurableSet_spikes.nullMeasurableSet

/-- The indicator of `⋃ₙ [n, n + n⁻²]` does not vanish at infinity: it is `1` on sets of positive
measure arbitrarily far out. -/
theorem not_vanishesAtInfinity_indicator_spikes :
    ¬ VanishesAtInfinity (spikes.indicator fun _ ↦ (1 : ℝ)) volume := by
  intro h
  obtain ⟨R, hR⟩ := vanishesAtInfinity_iff_forall_exists_ae_norm_le.1 h (1 / 2) one_half_pos
  obtain ⟨n, hn⟩ := exists_nat_gt R
  have hpos : volume (Icc (n + 1 : ℝ) (n + 1 + ((n + 1 : ℝ) ^ 2)⁻¹)) ≠ 0 := by
    rw [Real.volume_Icc, add_sub_cancel_left]
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  refine hpos (measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 hR))
  intro hx'
  have hxR : R < ‖x‖ := by
    rw [Real.norm_eq_abs]
    linarith [hx.1, le_abs_self x]
  have := hx' hxR
  rw [indicator_of_mem (show x ∈ spikes from mem_iUnion.2 ⟨n, hx⟩), norm_one] at this
  norm_num at this

end TauCeti.Examples.VanishesAtInfinity
