/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Finite moments through `max 1 ‖f‖`

For a finite measure and `p < ∞`, a function `f` is in `Lᵖ` if and only if `max 1 ‖f‖ ^ p` is
integrable (`MeasureTheory.memLp_iff_integrable_max_one_norm_rpow`). Unlike `‖x‖ ^ p`, the function
`x ↦ max 1 ‖x‖ ^ p` is submultiplicative up to a constant (`TauCeti.max_one_norm_add_rpow_le`), so
this is the form in which results on submultiplicative functions apply to moments. It also covers
`p = 0`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

/-- For a finite measure and `p < ∞`, `f` is in `Lᵖ` if and only if `max 1 ‖f‖ ^ p` is
integrable. -/
theorem memLp_iff_integrable_max_one_norm_rpow {α E : Type*} {mα : MeasurableSpace α}
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ] {f : α → E} {p : ℝ≥0∞}
    (hf : AEStronglyMeasurable f μ) (hp : p ≠ ∞) :
    MemLp f p μ ↔ Integrable (fun x ↦ max 1 ‖f x‖ ^ p.toReal) μ := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [hf]
  rw [← integrable_norm_rpow_iff hf hp0 hp]
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)⟩
  · simp_rw [Real.rpow_max zero_le_one (norm_nonneg _) ENNReal.toReal_nonneg, Real.one_rpow]
    exact (integrable_const (1 : ℝ)).sup h
  · rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    exact le_max_right _ _

end MeasureTheory
