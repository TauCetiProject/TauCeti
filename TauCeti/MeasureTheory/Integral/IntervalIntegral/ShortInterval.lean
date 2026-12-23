/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrals over short intervals

The integral of an arbitrary function `f` over `a..b` tends to `0` as `b` tends to `a`. No
integrability is needed: if `f` is not integrable over any interval on one side of `a`, then the
integrals over these intervals are `0` by convention.

* `TauCeti.intervalIntegral.tendsto_integral_nhds_left`: the statement for a measure without mass
  at `a`.
-/

public section

open Set Filter Topology MeasureTheory

namespace TauCeti.intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure ℝ} {a : ℝ}

/-- For every function `f`, integrable or not, the integral of `f` over `a..b` tends to `0` as `b`
tends to `a`, provided the measure has no mass at `a`. -/
theorem tendsto_integral_nhds_left (f : ℝ → E) (ha : μ {a} = 0) :
    Tendsto (fun b ↦ ∫ x in a..b, f x ∂μ) (𝓝 a) (𝓝 0) := by
  have key {s : Set ℝ} {b₁ b₂ : ℝ} (hs : 𝓝[s] a ≤ 𝓝[Icc b₁ b₂] a)
      (h : IntervalIntegrable f μ (min a b₁) (max a b₂)) :
      Tendsto (fun b ↦ ∫ x in a..b, f x ∂μ) (𝓝[s] a) (𝓝 0) := by
    simpa using (intervalIntegral.continuousWithinAt_primitive ha h).tendsto.mono_left hs
  rw [← nhdsLE_sup_nhdsGE a, tendsto_sup]
  constructor
  · by_cases h : ∃ b < a, IntervalIntegrable f μ a b
    · obtain ⟨b, hb, h⟩ := h
      exact key (nhdsWithin_le_of_mem (Icc_mem_nhdsLE hb))
        (by simpa [min_eq_right hb.le] using h.symm)
    · push Not at h
      refine tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun b hb ↦ ?_)
      rcases (mem_Iic.1 hb).eq_or_lt with rfl | hb
      · simp
      · exact (intervalIntegral.integral_undef (h b hb)).symm
  · by_cases h : ∃ b > a, IntervalIntegrable f μ a b
    · obtain ⟨b, hb, h⟩ := h
      exact key (nhdsWithin_le_of_mem (Icc_mem_nhdsGE hb))
        (by simpa [max_eq_right (le_of_lt hb)] using h)
    · push Not at h
      refine tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun b hb ↦ ?_)
      rcases (mem_Ici.1 hb).eq_or_lt with rfl | hb
      · simp
      · exact (intervalIntegral.integral_undef (h b hb)).symm

end TauCeti.intervalIntegral
