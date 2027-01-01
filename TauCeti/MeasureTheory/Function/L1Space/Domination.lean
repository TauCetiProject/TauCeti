/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Domination of coefficients against a weight that need not be measurable

If `p • w` is integrable and the coefficient `f` is dominated by a multiple of `p`, then `f • w` is
integrable. The norm bound alone does not give this when the weight `w` is not known to be
measurable, since then the measurability of `f • w` is not clear either. It follows from the
measurability of `f` and `p`: `f • w` is the integrable function `p • w` multiplied by the bounded
measurable function `f / p`.

## Main results

* `MeasureTheory.Integrable.smul_of_norm_le_mul`: `f • w` is integrable if `p • w` is and
  `‖f‖ ≤ C ‖p‖` almost everywhere.
-/

public section

namespace MeasureTheory

/-- If `p • w` is integrable and `‖f‖ ≤ C ‖p‖` almost everywhere, for almost everywhere strongly
measurable `f` and `p`, then `f • w` is integrable. The weight `w` need not be measurable. -/
theorem Integrable.smul_of_norm_le_mul {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedDivisionRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    {f p : α → 𝕜} {w : α → E} {C : ℝ} (hpw : Integrable (fun x ↦ p x • w x) μ)
    (hf : AEStronglyMeasurable f μ) (hp : AEStronglyMeasurable p μ)
    (hle : ∀ᵐ x ∂μ, ‖f x‖ ≤ C * ‖p x‖) : Integrable (fun x ↦ f x • w x) μ := by
  refine (hpw.bdd_smul |C| (hf.div₀ hp) ?_).congr ?_
  · filter_upwards [hle] with x hx
    rw [Pi.div_apply, norm_div]
    exact div_le_of_le_mul₀ (norm_nonneg _) (abs_nonneg C)
      (hx.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)))
  · filter_upwards [hle] with x hx
    rcases eq_or_ne (p x) 0 with h0 | h0
    · have hfx : f x = 0 := by simpa [h0] using hx
      simp [h0, hfx]
    · simp [smul_smul, h0]

end MeasureTheory
