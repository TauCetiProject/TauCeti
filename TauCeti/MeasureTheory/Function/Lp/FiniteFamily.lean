/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Finite sums of Bochner functions

For `1 ≤ p`, the Lᵖ seminorm of the pointwise sum `∑ᵢ ‖fᵢ‖` of the norms of finitely many
functions is at most the sum of their Lᵖ seminorms (`TauCeti.eLpNorm_sum_norm_le`). A function
which is almost everywhere a finite sum of functions in Lᵖ with real norm bounds is in Lᵖ, with the
summed bound (`TauCeti.memLp_and_toReal_eLpNorm_le_of_ae_eq_sum`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E] {p : ℝ≥0∞}
  [Fact (1 ≤ p)]

/-- **Triangle inequality for a finite sum of norms.** For `1 ≤ p`, the Lᵖ seminorm of
`x ↦ ∑ᵢ ‖fᵢ x‖` is at most `∑ᵢ ‖fᵢ‖_p`. -/
theorem eLpNorm_sum_norm_le {β : Type*} (s : Finset β) {f : β → α → E}
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    eLpNorm (fun x ↦ ∑ i ∈ s, ‖f i x‖) p μ ≤ ∑ i ∈ s, eLpNorm (f i) p μ := by
  have hsum : (fun x ↦ ∑ i ∈ s, ‖f i x‖) = ∑ i ∈ s, fun x ↦ ‖f i x‖ := by
    funext x
    simp
  rw [hsum]
  exact (eLpNorm_sum_le Fact.out).trans_eq
    (Finset.sum_congr rfl fun i hi ↦ eLpNorm_norm (f i) (hf i hi))

/-- If `f` is almost everywhere a finite sum `∑ i ∈ s, g i` of functions in `Lᵖ`, `1 ≤ p`, with
`‖g i‖_p ≤ b i`, then `f` is in `Lᵖ` with `‖f‖_p ≤ ∑ i ∈ s, b i`. -/
theorem memLp_and_toReal_eLpNorm_le_of_ae_eq_sum {β : Type*} {s : Finset β} {f : α → E}
    {g : β → α → E} (hfg : f =ᵐ[μ] ∑ i ∈ s, g i) (hg : ∀ i ∈ s, MemLp (g i) p μ) {b : β → ℝ}
    (hb : ∀ i ∈ s, (eLpNorm (g i) p μ).toReal ≤ b i) :
    MemLp f p μ ∧ (eLpNorm f p μ).toReal ≤ ∑ i ∈ s, b i := by
  refine ⟨(memLp_finsetSum' s hg).ae_eq hfg.symm, ?_⟩
  simp only [toReal_eLpNorm] at hb
  rw [eLpNorm_congr_ae hfg, toReal_eLpNorm]
  exact (lpNorm_sum_le hg Fact.out).trans (Finset.sum_le_sum hb)

end TauCeti
