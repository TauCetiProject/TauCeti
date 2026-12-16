/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Local integrability at an isolated singularity

A power bound on a punctured neighbourhood suffices for local integrability of a function
continuous off the origin. Unlike a global power bound this allows arbitrary growth at infinity.
-/

public section

open MeasureTheory Filter Metric Set Topology

/-- If `f` is continuous away from zero and `‖x‖^s ‖f x‖` is bounded near zero, with `s` less
than the dimension, then `f` is locally integrable against Haar measure. -/
theorem ContinuousOn.locallyIntegrable_of_isBoundedUnder_norm_rpow_mul_norm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] {μ : Measure E} [μ.IsAddHaarMeasure]
    {f : E → F} (hf : ContinuousOn f {0}ᶜ) {s : ℝ} (hs : s < Module.finrank ℝ E)
    (h : IsBoundedUnder (· ≤ ·) (𝓝[≠] 0) fun x ↦ ‖x‖ ^ s * ‖f x‖) : LocallyIntegrable f μ := by
  cases subsingleton_or_nontrivial E with
  | inl hE => exact (continuous_of_const fun x y ↦ congrArg f (hE.elim x y)).locallyIntegrable
  | inr hE =>
    intro x
    by_cases hx : x = 0
    · subst x
      obtain ⟨C, hC⟩ := h
      rw [eventually_map] at hC
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 hC
      have hm := hf.aestronglyMeasurable (μ := μ) (measurableSet_singleton 0).compl
      rw [restrict_compl_singleton] at hm
      refine ⟨ball 0 r, ball_mem_nhds _ hr, integrableOn_ball_of_norm_le_rpow
        (C := C) (Module.finrank_pos (R := ℝ) (M := E)) hs ?_ hm⟩
      filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae (μ.ae_ne 0)]
        with y hy hy0
      rw [Real.rpow_neg (norm_nonneg y), ← div_eq_mul_inv,
        le_div_iff₀' (Real.rpow_pos_of_pos (norm_pos_iff.2 hy0) s)]
      exact hball ⟨hy, hy0⟩
    · simpa only [nhdsWithin_eq_nhds.mpr (isOpen_compl_singleton.mem_nhds hx)] using
        hf.locallyIntegrableOn (μ := μ) (measurableSet_singleton 0).compl x hx
