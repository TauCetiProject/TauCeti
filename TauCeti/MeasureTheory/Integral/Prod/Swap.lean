/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Swapping the factors of a product integral

Swapping the coordinates of a pair turns `x - y` into its negative. So, for an even function `f`
on an additive group, the integral of `f (x - y)` against `ν ⊗ μ` equals the one against `μ ⊗ ν`
(`MeasureTheory.integral_prod_swap_comp_sub`). This is Mathlib's
`MeasureTheory.integral_prod_swap` for a kernel depending only on the difference, such as the
logarithmic kernel `log |x - y|` or the Gaussian kernel `exp (-s (x - y)²)`.

For a function on a triple product `(α × β) × γ`, Tonelli's theorem with the middle factor outermost
computes the lower integral as an integral over `β` of integrals over `α × γ`
(`MeasureTheory.lintegral_prod_prod_right_comm`). So an almost everywhere strongly measurable
function is integrable if and only if this iterated integral of its norm is finite
(`MeasureTheory.integrable_prod_prod_iff_lintegral_right_comm_lt_top`).
-/

public section

open scoped ENNReal

namespace MeasureTheory

section TripleProduct

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  {μ : Measure α} {ν : Measure β} {ξ : Measure γ} [SFinite μ] [SFinite ν] [SFinite ξ]

/-- **Tonelli's theorem on a triple product, with the middle factor outermost.** -/
theorem lintegral_prod_prod_right_comm {f : (α × β) × γ → ℝ≥0∞}
    (hf : AEMeasurable f ((μ.prod ν).prod ξ)) :
    ∫⁻ q, f q ∂(μ.prod ν).prod ξ = ∫⁻ y, ∫⁻ p, f ((p.1, y), p.2) ∂μ.prod ξ ∂ν := by
  have h := measurePreserving_prodRightComm μ ξ ν
  rw [← h.lintegral_comp' hf]
  exact lintegral_prod_symm _ (hf.comp_quasiMeasurePreserving h.quasiMeasurePreserving)

/-- An almost everywhere strongly measurable function on a triple product is integrable if and only
if the iterated lower integral of its norm, with the middle factor outermost, is finite. -/
theorem integrable_prod_prod_iff_lintegral_right_comm_lt_top {E : Type*} [NormedAddCommGroup E]
    {f : (α × β) × γ → E} (hf : AEStronglyMeasurable f ((μ.prod ν).prod ξ)) :
    Integrable f ((μ.prod ν).prod ξ) ↔
      ∫⁻ y, ∫⁻ p, ‖f ((p.1, y), p.2)‖ₑ ∂μ.prod ξ ∂ν < ∞ := by
  rw [← lintegral_prod_prod_right_comm hf.eNorm, ← hasFiniteIntegral_def]
  exact ⟨fun h ↦ h.hasFiniteIntegral, fun h ↦ ⟨hf, h⟩⟩

end TripleProduct

/-- For an even function `f` on an additive group, the integral of `f (x - y)` against `ν ⊗ μ`
equals the one against `μ ⊗ ν`. -/
theorem integral_prod_swap_comp_sub {G E : Type*} [AddGroup G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : G → E} (hf : ∀ t, f (-t) = f t)
    (μ ν : Measure G) [SFinite μ] [SFinite ν] :
    ∫ z, f (z.1 - z.2) ∂ν.prod μ = ∫ z, f (z.1 - z.2) ∂μ.prod ν := by
  rw [← integral_prod_swap (μ := μ) (ν := ν)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [← neg_sub z.1 z.2, hf]

end MeasureTheory
