/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic

/-!
# One-sided moving averages in Lᵖ

The backward difference quotient of a primitive is a convolution with a dilate of the
indicator of `(0, 1]`. The approximate identity theorem
`TauCeti.tendsto_eLpNorm_convolution_comp_inv_smul_sub` thus gives convergence in `Lᵖ`
without requiring the primitive itself to belong to `Lᵖ`.
-/

public section

open Filter Set Topology ContinuousLinearMap
open scoped ENNReal Convolution

namespace MeasureTheory

/-- Averages over `[x - t, x]` tend in `Lᵖ` to the original function as `t ↓ 0`, for
`1 ≤ p < ∞`. -/
theorem MemLp.tendsto_eLpNorm_inv_smul_intervalIntegral_sub {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : ℝ → E} (hf : MemLp f p volume) (hp : p ≠ ∞) :
    Tendsto (fun t : ℝ ↦ eLpNorm (fun x ↦ t⁻¹ • (∫ y in x - t..x, f y) - f x) p volume)
      (𝓝[>] 0) (𝓝 0) := by
  let k := (Ioc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ)
  have hk : Integrable k :=
    (integrableOn_const measure_Ioc_lt_top.ne eNorm_ne_top).integrable_indicator measurableSet_Ioc
  have hk₁ : ∫ y, k y = 1 := by
    simp [k, integral_indicator measurableSet_Ioc, Real.volume_real_Ioc]
  have h := TauCeti.tendsto_eLpNorm_convolution_comp_inv_smul_sub hp hk hf
  rw [hk₁, one_smul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  congr 1
  funext x
  simp only [Pi.sub_apply, convolution_def, lsmul_apply, Module.finrank_self, pow_one]
  have hker : (fun y ↦ (t⁻¹ • k (t⁻¹ • y)) • f (x - y)) =
      (Ioc 0 t).indicator (fun y ↦ t⁻¹ • f (x - y)) := by
    funext y
    simp [k, Set.indicator, inv_mul_eq_div, div_le_iff₀ ht, lt_div_iff₀ ht]
  rw [hker, integral_indicator measurableSet_Ioc, integral_smul,
    ← intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_comp_sub_left, sub_zero]

end MeasureTheory
