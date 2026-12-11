/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Bounding an integral by comparison with a function of integral zero

If `f'` is integrable with `∫ f' = 0` and `‖f - f'‖ ≤ g` almost everywhere for an integrable `g`,
then `‖∫ f‖ ≤ ∫ g`. No integrability of `f` is needed: otherwise its integral is `0`, and `g` is
nonnegative almost everywhere.

This is how an orthogonality relation `∫ f' = 0` for one approximant of a function is transferred
to a second approximant of the same function, as in the isolation estimate for theta kernels.

## Main results

* `TauCeti.norm_integral_le_of_norm_sub_le_of_integral_eq_zero`: the bound above.

## References

* `https://github.com/lsernau/grh-lean` (`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0,
  Copyright 2026 Anthropic, PBC),
  `grh/src/New/OneLift/ComparisonOperator/ThetaKernelEstimates.lean`:
  the first step of `New.Data.norm_integral_mul_holMinorsPi_mul_le`.

Adapted from Tau Ceti PR #48150 by suii00.
-/

public section

namespace TauCeti

open MeasureTheory

/-- If `f'` is integrable with `∫ f' = 0` and `‖f - f'‖ ≤ g` almost everywhere for an integrable
`g`, then `‖∫ f‖ ≤ ∫ g`. -/
theorem norm_integral_le_of_norm_sub_le_of_integral_eq_zero {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : α → E} {g : α → ℝ}
    (hf' : Integrable f' μ) (h0 : ∫ x, f' x ∂μ = 0) (hg : Integrable g μ)
    (hfg : ∀ᵐ x ∂μ, ‖f x - f' x‖ ≤ g x) : ‖∫ x, f x ∂μ‖ ≤ ∫ x, g x ∂μ := by
  by_cases hf : Integrable f μ
  · rw [← sub_zero (∫ x, f x ∂μ), ← h0, ← integral_sub hf hf']
    exact norm_integral_le_of_norm_le hg hfg
  · rw [integral_undef hf, norm_zero]
    exact integral_nonneg_of_ae (hfg.mono fun x hx ↦ (norm_nonneg _).trans hx)

end TauCeti
