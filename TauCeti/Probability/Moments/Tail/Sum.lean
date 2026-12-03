/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.Analysis.SpecificLimits.NormalizedSum

/-!
# Weighted sums of tail integrals

For a square-integrable function `Y` on a finite measure space, a sequence of levels `r k` and
weights `(d k)⁻¹` with `(d (k + 1))⁻¹ ≤ A * (r (k + 1) - r k)` from some index on, the tail
integrals `∫ ‖Y‖ over {‖Y‖ > r k}`, weighted by `(d k)⁻¹`, are summable. Exchanging the sum
and the integral, the weighted sum is at most `∫ ‖Y‖ * (C + A * ‖Y‖)`, by the discrete bound
`TauCeti.sum_range_indicator_lt_le`.

This is the summability step of truncation arguments for sums of identically distributed
variables, as in the strong law of large numbers and the Hartman–Wintner law of the iterated
logarithm.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th ed. (2019), §2.5.
-/

public section

open MeasureTheory Finset
open scoped NNReal

namespace TauCeti.Probability

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup E]

/-- If `(d (k + 1))⁻¹ ≤ A * (r (k + 1) - r k)` from the index `N` on, with `A ≥ 0` and `d ≥ 0`,
then the tail integrals `∫ ‖Y‖ over {‖Y‖ > r k}` of a square-integrable `Y`, weighted by
`(d k)⁻¹`, are summable. -/
theorem summable_inv_mul_integral_indicator_norm {Y : Ω → E} (hY : MemLp Y 2 μ)
    {r : ℕ → ℝ≥0} {d : ℕ → ℝ} (hd0 : ∀ k, 0 ≤ d k) {A : ℝ} {N : ℕ} (hA : 0 ≤ A)
    (hrd : ∀ k ≥ N, (d (k + 1))⁻¹ ≤ A * (r (k + 1) - r k)) :
    Summable fun k ↦ (d k)⁻¹ * ∫ ω, {y | (r k : ℝ) < ‖Y y‖}.indicator (fun y ↦ ‖Y y‖) ω ∂μ := by
  set g : ℕ → Ω → ℝ := fun k ↦ {y | (r k : ℝ) < ‖Y y‖}.indicator fun y ↦ ‖Y y‖
  have hY1 : Integrable Y μ := hY.integrable one_le_two
  have hg0 (k : ℕ) (ω : Ω) : 0 ≤ g k ω := Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) ω
  have hgint (k : ℕ) : Integrable (g k) μ := hY1.norm.indicator₀
    (nullMeasurableSet_lt aemeasurable_const hY1.norm.aemeasurable)
  have hginv (k : ℕ) (ω : Ω) : (d k)⁻¹ * g k ω =
      ‖Y ω‖ * {k | (r k : ℝ) < ‖Y ω‖}.indicator (fun k ↦ (d k)⁻¹) k := by
    simp only [g, Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs <;> ring
  set H : ℝ := ∑ k ∈ range (N + 1), |(d k)⁻¹|
  have hbound : Integrable (fun ω ↦ ‖Y ω‖ * (H + A * ‖Y ω‖)) μ := by
    have h2 : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ := hY.integrable_norm_pow two_ne_zero
    refine ((hY1.norm.mul_const H).add (h2.const_mul A)).congr (.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply]
    ring
  refine summable_of_sum_range_le (c := ∫ ω, ‖Y ω‖ * (H + A * ‖Y ω‖) ∂μ)
    (fun k ↦ mul_nonneg (inv_nonneg.mpr (hd0 k)) (integral_nonneg (hg0 k))) fun n ↦ ?_
  calc ∑ k ∈ range n, (d k)⁻¹ * ∫ ω, g k ω ∂μ
      = ∫ ω, ∑ k ∈ range n, (d k)⁻¹ * g k ω ∂μ := by
        rw [integral_finsetSum _ fun k _ ↦ (hgint k).const_mul _]
        simp only [integral_const_mul]
    _ ≤ ∫ ω, ‖Y ω‖ * (H + A * ‖Y ω‖) ∂μ := by
        refine integral_mono_of_nonneg (.of_forall fun ω ↦ sum_nonneg fun k _ ↦
          mul_nonneg (inv_nonneg.mpr (hd0 k)) (hg0 k ω)) hbound (.of_forall fun ω ↦ ?_)
        simp only [hginv, ← mul_sum]
        exact mul_le_mul_of_nonneg_left (TauCeti.sum_range_indicator_lt_le hA hrd
          (r N).coe_nonneg (norm_nonneg _) n) (norm_nonneg _)

end TauCeti.Probability
