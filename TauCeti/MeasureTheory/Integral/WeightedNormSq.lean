/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp

/-!
# Integrability of weighted squares of norms

The functions `G` for which `‖G‖² f` is integrable, for a fixed real weight `f`, are closed under
subtraction. The weight need not be measurable or nonnegative.

## Main results

* `MeasureTheory.Integrable.norm_sub_sq_mul`: if `‖G‖² f` and `‖H‖² f` are integrable, then so is
  `‖G - H‖² f`.
-/

public section

namespace MeasureTheory

/-- If `‖G‖² f` and `‖H‖² f` are integrable, for almost everywhere strongly measurable `G` and `H`,
then so is `‖G - H‖² f`. The real weight `f` need not be measurable. -/
theorem Integrable.norm_sub_sq_mul {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {G H : α → E} {f : α → ℝ} (hG : Integrable (fun x ↦ ‖G x‖ ^ 2 * f x) μ)
    (hH : Integrable (fun x ↦ ‖H x‖ ^ 2 * f x) μ) (hGm : AEStronglyMeasurable G μ)
    (hHm : AEStronglyMeasurable H μ) : Integrable (fun x ↦ ‖G x - H x‖ ^ 2 * f x) μ := by
  -- `f` need not be measurable: it is recovered from `‖G‖² f` and `‖H‖² f` where it matters.
  have hm : AEStronglyMeasurable (fun x ↦ ‖G x - H x‖ ^ 2 * f x) μ := by
    refine ((((hGm.sub hHm).norm.pow 2).div₀ ((hGm.norm.pow 2).add (hHm.norm.pow 2))).mul
      (hG.1.add hH.1)).congr (.of_forall fun x ↦ ?_)
    simp only [Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.pow_apply, Pi.sub_apply, ← add_mul]
    by_cases h0 : ‖G x‖ ^ 2 + ‖H x‖ ^ 2 = 0
    · obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h0
      simp only [pow_eq_zero_iff two_ne_zero, norm_eq_zero] at h1 h2
      simp [h1, h2]
    · field_simp
  refine ((hG.norm.add hH.norm).const_mul 2).mono' hm (.of_forall fun x ↦ ?_)
  have h1 : ‖G x - H x‖ ^ 2 ≤ 2 * ‖G x‖ ^ 2 + 2 * ‖H x‖ ^ 2 := by
    nlinarith [norm_sub_le (G x) (H x), norm_nonneg (G x - H x), sq_nonneg (‖G x‖ - ‖H x‖)]
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_pow, abs_norm]
  nlinarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg (f x))]

end MeasureTheory
