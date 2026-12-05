/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Error bounds for integrated series

The integral of an absolutely summable series differs from the integral of a distinguished
term by at most the sum of the integrated norms of the remaining terms.
-/

public section

namespace TauCeti

open MeasureTheory Set

/-- The norm of the error after removing one integrated term is at most the sum of the integrated
norms of all other terms, provided those norms are summable and each term is integrable. -/
theorem norm_integral_tsum_sub_integral_le {X E ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Countable ι] {μ : Measure X}
    (i₀ : ι) {f : ι → X → E} (hf : ∀ i, Integrable (f i) μ)
    (hs : Summable fun i : ({i₀}ᶜ : Set ι) ↦ ∫ x, ‖f i x‖ ∂μ) :
    ‖(∫ x, ∑' i, f i x ∂μ) - ∫ x, f i₀ x ∂μ‖ ≤
      ∑' i : ({i₀}ᶜ : Set ι), ∫ x, ‖f i x‖ ∂μ := by
  classical
  by_cases hE : CompleteSpace E
  swap
  · simp only [integral_of_not_completeSpace hE, sub_self, norm_zero]
    exact tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
  have hsAll : Summable fun i ↦ ∫ x, ‖f i x‖ ∂μ :=
    (finite_singleton i₀).summable_compl_iff.mp hs
  let t (i : ι) := ∫ x, f i x ∂μ
  have ht : HasSum t (∫ x, ∑' i, f i x ∂μ) :=
    hasSum_integral_of_summable_integral_norm hf hsAll
  have hn : Summable fun i : ({i₀}ᶜ : Set ι) ↦ ‖t i‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun i ↦ norm_integral_le_integral_norm (f i)) hs
  have heq : t i₀ + (∑' i : ({i₀}ᶜ : Set ι), t i) = ∑' i, t i := by
    simpa only [tsum_singleton] using
      Summable.tsum_add_tsum_compl ((finite_singleton i₀).summable t) hn.of_norm
  change ‖(∫ x, ∑' i, f i x ∂μ) - t i₀‖ ≤ _
  rw [← ht.tsum_eq, ← heq, add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm hn).trans
    (hn.tsum_le_tsum (fun i ↦ norm_integral_le_integral_norm (f i)) hs)

end TauCeti
