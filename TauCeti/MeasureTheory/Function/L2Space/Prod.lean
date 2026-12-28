/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Square integrability on a product from bounds on the sections

Let `μ` be a finite measure and `f` an almost everywhere strongly measurable function on the
product `μ ⊗ ν`. If the second moments `∫⁻ y, ‖f (x, y)‖ₑ ^ 2 ∂ν` of the sections are bounded by
one finite constant for `μ`-almost every `x`, then `f` is square integrable on the product
(`MeasureTheory.AEStronglyMeasurable.memLp_two_prod_of_ae_lintegral_le`). For a stochastic process
on a finite time horizon this says that uniformly bounded second moments give square integrability
in time and outcome jointly.
-/

public section

open scoped ENNReal

namespace MeasureTheory

/-- Let `μ` be a finite measure. An almost everywhere strongly measurable function on `μ ⊗ ν` whose
sections `y ↦ f (x, y)` have second moments bounded by a common finite constant, for `μ`-almost
every `x`, is square integrable on `μ ⊗ ν`. -/
theorem AEStronglyMeasurable.memLp_two_prod_of_ae_lintegral_le {α β ε : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [TopologicalSpace ε] [ContinuousENorm ε]
    {μ : Measure α} [IsFiniteMeasure μ] {ν : Measure β} {f : α × β → ε}
    (hf : AEStronglyMeasurable f (μ.prod ν)) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ᵐ x ∂μ, ∫⁻ y, ‖f (x, y)‖ₑ ^ 2 ∂ν ≤ C) : MemLp f 2 (μ.prod ν) :=
  hf.memLp_two_iff_lintegral_enorm_sq_lt_top.2 <|
    ((lintegral_prod_le _).trans (lintegral_mono_ae h)).trans_lt (lintegral_const_lt_top hC)

end MeasureTheory
