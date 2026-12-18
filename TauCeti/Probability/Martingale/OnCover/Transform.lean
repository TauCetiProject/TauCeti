/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.OnCover
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.OperatorField
import TauCeti.MeasureTheory.Function.StronglyMeasurable.OperatorField

/-!
# Predictable operator transforms of martingales on a cover

Predictable operator fields with orbitwise essential bounds preserve martingales on a
cover. The initial operator acts on the initial value and is measurable at time zero.
Neither the input levels nor the transformed levels need to be globally integrable.
The coefficient fields need only have measurable fixed-vector evaluations; their
operator norms need not be measurable.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §3.5.a and §4.5.
-/

public section

open MeasureTheory

namespace TauCeti.MartingaleOnCover

variable {Ω E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {F : Filtration ℕ m} {f : ℕ → Ω → E}

/-- A predictable operator transform, including the initial value, is a martingale on
a cover. Essential bounds and their exceptional sets may depend on the time, and the
exceptional sets may also depend on the fixed vector. -/
theorem sum_range_clm_apply (hf : MartingaleOnCover f F μ)
    {z : Ω → E →L[ℝ] Y} {v : ℕ → Ω → E →L[ℝ] Y}
    (hz : ∀ x, StronglyMeasurable[F 0] fun ω ↦ z ω x)
    (hv : ∀ j x, StronglyMeasurable[F j] fun ω ↦ v j ω x)
    (hzC : ∃ C : ℝ, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ C * ‖x‖)
    (hvC : ∀ j, ∃ C : ℝ, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ C * ‖x‖) :
    MartingaleOnCover (fun n ω ↦ z ω (f 0 ω) +
      ∑ j ∈ Finset.range n, v j ω (f (j + 1) ω - f j ω)) F μ := by
  have hzm (x : E) : AEStronglyMeasurable (fun ω ↦ z ω x) μ :=
    ((hz x).mono (F.le 0)).aestronglyMeasurable
  have hvm (j : ℕ) (x : E) : AEStronglyMeasurable (fun ω ↦ v j ω x) μ :=
    ((hv j x).mono (F.le j)).aestronglyMeasurable
  refine martingaleOnCover_sum_range ((hf.stronglyAdapted 0).clm_apply_of_forall hz)
    ((hf.sigmaIntegrable le_rfl).clm_apply_of_forall hzm hzC.choose_spec)
    (fun j ↦ ?_) (fun j ↦ ?_) (fun j ↦ ?_)
  · exact ((hf.stronglyAdapted (j + 1)).sub
      ((hf.stronglyAdapted j).mono (F.mono j.le_succ))).clm_apply_of_forall
        (fun x ↦ (hv j x).mono (F.mono j.le_succ))
  · exact ((hf.sigmaIntegrable (Nat.zero_le (j + 1))).sub
      (hf.sigmaIntegrable (Nat.zero_le j))).clm_apply_of_forall (hvm j) (hvC j).choose_spec
  · have hc := (hf.isRelativeCondExp_sub j.le_succ).clm_apply_of_forall
      ((hf.sigmaIntegrable j.le_succ).sub (hf.sigmaIntegrable le_rfl)) (hv j)
    exact hc.congr_right (.of_forall fun ω ↦ by simp)

end TauCeti.MartingaleOnCover
