/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Lower integrals of almost everywhere sums of series

If a countable series of almost everywhere strongly measurable functions `G i` converges
unconditionally to `g x` for almost every `x`, then the lower integral of `‖g‖ₑ` is at most the
sum of the lower integrals of the `‖G i‖ₑ`.

## Main statements

* `TauCeti.lintegral_eNorm_le_tsum_lintegral_eNorm_of_ae_hasSum`: the bound
  `∫⁻ ‖g‖ₑ ≤ ∑' i, ∫⁻ ‖G i‖ₑ`.
-/

public section

namespace TauCeti

open MeasureTheory

variable {α ι ε : Type*} [MeasurableSpace α] {μ : Measure α} [Countable ι] [TopologicalSpace ε]
  [ESeminormedAddCommMonoid ε]

/-- If the series `∑ i, G i x` of countably many almost everywhere strongly measurable functions
converges unconditionally (`HasSum`) to `g x` for almost every `x`, then the lower integral of
`‖g‖ₑ` is at most the sum of the lower integrals of the `‖G i‖ₑ`. Both sides may be infinite. -/
theorem lintegral_eNorm_le_tsum_lintegral_eNorm_of_ae_hasSum {G : ι → α → ε} {g : α → ε}
    (hG : ∀ i, AEStronglyMeasurable (G i) μ) (hg : ∀ᵐ x ∂μ, HasSum (fun i ↦ G i x) (g x)) :
    ∫⁻ x, ‖g x‖ₑ ∂μ ≤ ∑' i, ∫⁻ x, ‖G i x‖ₑ ∂μ := by
  calc ∫⁻ x, ‖g x‖ₑ ∂μ ≤ ∫⁻ x, ∑' i, ‖G i x‖ₑ ∂μ := lintegral_mono_ae <|
        hg.mono fun x hx ↦ hx.eNorm_le_of_bounded CompleteLattice.summable.hasSum fun _ ↦ le_rfl
    _ = ∑' i, ∫⁻ x, ‖G i x‖ₑ ∂μ := lintegral_tsum fun i ↦ (hG i).eNorm

end TauCeti
