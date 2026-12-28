/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.SpecialFunctions.Pow.ENorm

/-!
# Square energies on product measures

If `‖f‖ ≤ L ‖g‖` almost everywhere for a product measure, then the lower integral of `‖f‖²` is at
most `L²` times the iterated lower integral of `‖g‖²`. No measurability is needed, and the integrals
may be infinite.

## Main results

* `TauCeti.lintegral_prod_eNorm_sq_le_of_norm_le_mul`: the bound above.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

/-- If `‖f‖ ≤ L ‖g‖` almost everywhere for `μ.prod ν`, then the lower integral of `‖f‖²` for the
product is at most `L²` times the iterated lower integral of `‖g‖²`. Neither function needs to be
measurable, and the measures are arbitrary. -/
theorem lintegral_prod_eNorm_sq_le_of_norm_le_mul {α β E F : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [SeminormedAddGroup E] [SeminormedAddGroup F] {μ : Measure α}
    {ν : Measure β} {f : α → β → E} {g : α → β → F} {L : ℝ≥0}
    (h : ∀ᵐ p ∂μ.prod ν, ‖f p.1 p.2‖ ≤ L * ‖g p.1 p.2‖) :
    ∫⁻ p, ‖f p.1 p.2‖ₑ ^ 2 ∂μ.prod ν ≤ L ^ 2 * ∫⁻ x, ∫⁻ y, ‖g x y‖ₑ ^ 2 ∂ν ∂μ := by
  calc ∫⁻ p, ‖f p.1 p.2‖ₑ ^ 2 ∂μ.prod ν ≤ ∫⁻ p, L ^ 2 * ‖g p.1 p.2‖ₑ ^ 2 ∂μ.prod ν := by
        refine lintegral_mono_ae (h.mono fun p hp ↦ ?_)
        rw [← mul_pow]
        gcongr
        exact (enorm_le_coe_mul_enorm_iff _ _ _).2 hp
    _ = L ^ 2 * ∫⁻ p, ‖g p.1 p.2‖ₑ ^ 2 ∂μ.prod ν := lintegral_const_mul' _ _ (by finiteness)
    _ ≤ _ := by
        gcongr
        exact lintegral_prod_le _

end TauCeti
