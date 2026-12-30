/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Differences of integrals under a dominated difference

If `u` and `v` are almost everywhere strongly measurable and `‖u - v‖ ≤ g` almost everywhere with
`g` integrable, then `‖∫ u - ∫ v‖ ≤ ∫ g`. Only the difference is dominated: `u` and `v` need not be
integrable.

## Main results

* `MeasureTheory.AEStronglyMeasurable.norm_integral_sub_integral_le_of_norm_sub_le`: the bound
  above.
-/

public section

namespace MeasureTheory

/-- If the difference of two almost everywhere strongly measurable functions is dominated almost
everywhere by an integrable function `g`, then their integrals differ by at most `∫ g`. The two
functions need not be integrable: they are either both integrable or both not, and in the latter
case both integrals are `0` by convention. -/
theorem AEStronglyMeasurable.norm_integral_sub_integral_le_of_norm_sub_le {α E : Type*}
    [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : α → E}
    {g : α → ℝ} (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (hg : Integrable g μ) (h : ∀ᵐ x ∂μ, ‖u x - v x‖ ≤ g x) :
    ‖∫ x, u x ∂μ - ∫ x, v x ∂μ‖ ≤ ∫ x, g x ∂μ := by
  have hg0 : 0 ≤ᵐ[μ] g := h.mono fun x hx ↦ (norm_nonneg _).trans hx
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hg0), ofReal_norm,
    ofReal_integral_eq_lintegral_ofReal hg hg0]
  refine (TauCeti.MeasureTheory.enorm_integral_sub_integral_le_lintegral_enorm_sub
    (hu.sub hv)).trans (lintegral_mono_ae (h.mono fun x hx ↦ ?_))
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hx

end MeasureTheory
