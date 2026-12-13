/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuity of moving-window integrals

For a function `g` integrable on `(s, t)` and a window length `α`, the integral of `g` over the
window `(a, a + α)` depends continuously on the starting point `a ∈ [s, t - α]`: it is the
difference of two values of the continuous primitive of `g` on `[s, t]`.

## Main results

* `TauCeti.continuousOn_setIntegral_Ioo_add`: `a ↦ ∫ u in Ioo a (a + α), g u` is continuous on
  `[s, t - α]`.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The integral of a function integrable on `(s, t)` over the window `(a, a + α)` is continuous
in the starting point `a ∈ [s, t - α]`. -/
theorem continuousOn_setIntegral_Ioo_add {g : ℝ → E} {s t : ℝ} (hg : IntegrableOn g (Ioo s t))
    (α : ℝ) : ContinuousOn (fun a ↦ ∫ u in Ioo a (a + α), g u) (Icc s (t - α)) := by
  -- For a negative length every window is empty.
  rcases lt_or_ge α 0 with hα | hα
  · have h0 : (fun a ↦ ∫ u in Ioo a (a + α), g u) = fun _ ↦ 0 := funext fun a ↦ by
      rw [Ioo_eq_empty (by linarith), Measure.restrict_empty, integral_zero_measure]
    rw [h0]
    exact continuousOn_const
  rcases (Icc s (t - α)).eq_empty_or_nonempty with he | ⟨a₀, ha₀⟩
  · rw [he]
    exact continuousOn_empty _
  have hst : s ≤ t := by linarith [ha₀.1, ha₀.2]
  -- The window integral is a difference of values of the continuous primitive on `[s, t]`.
  have hgI : IntegrableOn g (Icc s t) := by rwa [integrableOn_Icc_iff_integrableOn_Ioo]
  have hst' : uIcc s t = Icc s t := uIcc_of_le hst
  have hG : ContinuousOn (fun x ↦ ∫ u in s..x, g u) (Icc s t) := by
    rw [← hst']
    exact intervalIntegral.continuousOn_primitive_interval (by rwa [hst'])
  have hii {x y : ℝ} (hx : x ∈ Icc s t) (hy : y ∈ Icc s t) : IntervalIntegrable g volume x y :=
    (hgI.mono_set (uIcc_subset_Icc hx hy)).intervalIntegrable
  refine ((hG.comp (continuous_id.add continuous_const).continuousOn
    fun a (ha : a ∈ Icc s (t - α)) ↦
      ⟨(by linarith [ha.1] : s ≤ a + α), (by linarith [ha.2] : a + α ≤ t)⟩).sub
      (hG.mono fun a (ha : a ∈ Icc s (t - α)) ↦ ⟨ha.1, by linarith [ha.2]⟩)).congr
        fun a ha ↦ ?_
  simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply, id_eq]
  rw [intervalIntegral.integral_interval_sub_left
    (hii (left_mem_Icc.2 hst) ⟨by linarith [ha.1], by linarith [ha.2]⟩)
    (hii (left_mem_Icc.2 hst) ⟨ha.1, by linarith [ha.2]⟩),
    intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]

end TauCeti
