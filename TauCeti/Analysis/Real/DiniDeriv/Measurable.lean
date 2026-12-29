/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Real.DiniDeriv
import TauCeti.MeasureTheory.Function.Slope

/-!
# Measurability of Dini derivatives

The four one-sided Dini derivatives of an almost everywhere measurable real function are
almost everywhere measurable. The secant suprema used to compute an upper Dini derivative
are lower semicontinuous in the base point and its height when these vary independently.
Evaluating them at height `f x` therefore only requires measurability of `f` in the base point.

## References

- A. M. Bruckner, *Differentiation of Real Functions*, 2nd ed., CRM Monograph Series 5,
  American Mathematical Society, 1994, Chapter IV, Theorem 2.1.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti.Real

/-- All four one-sided Dini derivatives of an almost everywhere measurable real function
are almost everywhere measurable for the same measure. For Lebesgue measure this is
Bruckner's measurability theorem. -/
theorem _root_.AEMeasurable.dini {μ : Measure ℝ} {f : ℝ → ℝ} (hf : AEMeasurable f μ) :
    AEMeasurable (upperRightDini f) μ ∧ AEMeasurable (lowerRightDini f) μ ∧
      AEMeasurable (upperLeftDini f) μ ∧ AEMeasurable (lowerLeftDini f) μ := by
  let r (n : ℕ) : ℝ := 1 / (↑n + 1)
  have hr (n : ℕ) : 0 < r n := by
    dsimp [r]
    positivity
  have hright {g : ℝ → ℝ} (hg : AEMeasurable g μ) : AEMeasurable (upperRightDini g) μ := by
    rw [show upperRightDini g = _ from funext (upperRightDini_def g)]
    refine hg.limsup_slope (a := fun _ x ↦ x) (b := fun n x ↦ x + r n)
      (fun x ↦ ?_) (fun _ ↦ continuous_id.upperSemicontinuous)
      (fun _ ↦ (continuous_id.add continuous_const).lowerSemicontinuous)
      (fun _ _ ↦ Or.inl le_rfl)
    exact (nhdsWithin_hasBasis Metric.nhds_basis_ball_inv_nat_succ (Ioi x)).congr
      (fun _ ↦ Iff.rfl) fun n _ ↦ by
        rw [Real.ball_eq_Ioo, Ioo_inter_Ioi, max_eq_right (sub_le_self x (hr n).le)]
  have hleft {g : ℝ → ℝ} (hg : AEMeasurable g μ) : AEMeasurable (upperLeftDini g) μ := by
    rw [show upperLeftDini g = _ from funext (upperLeftDini_def g)]
    refine hg.limsup_slope (a := fun n x ↦ x - r n) (b := fun _ x ↦ x)
      (fun x ↦ ?_) (fun _ ↦ (continuous_id.sub continuous_const).upperSemicontinuous)
      (fun _ ↦ continuous_id.lowerSemicontinuous)
      (fun _ _ ↦ Or.inr le_rfl)
    exact (nhdsWithin_hasBasis Metric.nhds_basis_ball_inv_nat_succ (Iio x)).congr
      (fun _ ↦ Iff.rfl) fun n _ ↦ by
        rw [Real.ball_eq_Ioo, Ioo_inter_Iio, min_eq_right (le_add_of_nonneg_right (hr n).le)]
  refine ⟨hright hf, ?_, hleft hf, ?_⟩
  · exact (hright (g := -f) hf.neg).neg.congr
      (Eventually.of_forall fun x ↦ by simp [upperRightDini_neg])
  · exact (hleft (g := -f) hf.neg).neg.congr
      (Eventually.of_forall fun x ↦ by simp [upperLeftDini_neg])

end TauCeti.Real
