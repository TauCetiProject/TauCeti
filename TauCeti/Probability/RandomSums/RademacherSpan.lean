/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.FiniteSpace
public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Analysis.Normed.Operator.RBounded.FiniteDiagonal

/-!
# Coordinate tail projections on finite Rademacher spans

The finite Rademacher span carries the random-sum norm of its coefficient tuples.
Assigning a time to each sign gives a family of contractive projections retaining
the coordinates whose times have not yet passed. These projections act on arbitrary
normed spaces and serve as coefficients in the martingale transform for Stein's inequality.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Theorem 4.2.23, pp. 298–300.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- The span in Lᵠ of a finite family of independent real signs with coefficients in `E`. -/
abbrev rademacherSpan (q : ℝ≥0∞) (ι E : Type*) [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] :=
  finiteCoefficientSpace (isUnitLaw_rademacherMeasure.memLp_id q) ι E

private theorem rademacherMoment_ne_zero : eLpNorm id q Probability.rademacherMeasure ≠ 0 :=
  (isUnitLaw_rademacherMeasure.eLpNorm_id (one_pos.trans_le (Fact.out : 1 ≤ q)).ne').trans_ne
    one_ne_zero

/-- Synthesis of a finite Rademacher sum, with continuous inverse recovering its coefficients. -/
def rademacherSpanEquiv (q : ℝ≥0∞) (ι E : Type*) [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fact (1 ≤ q)] : (ι → E) ≃L[ℝ] rademacherSpan q ι E :=
  finiteCoefficientContinuousLinearEquiv (isUnitLaw_rademacherMeasure.memLp_id q)
    rademacherMoment_ne_zero

/-- Rademacher synthesis agrees with the coefficient equivalence for the real sign law. -/
theorem coe_rademacherSpanEquiv :
    ⇑(rademacherSpanEquiv q ι E) =
      finiteCoefficientEquiv (isUnitLaw_rademacherMeasure.memLp_id q) (by
        rw [isUnitLaw_rademacherMeasure.eLpNorm_id (one_pos.trans_le (Fact.out : 1 ≤ q)).ne']
        exact one_ne_zero) :=
  coe_finiteCoefficientContinuousLinearEquiv _ rademacherMoment_ne_zero

/-- In the ambient `Lp` space a Rademacher sum is the synthesis along the coordinate signs. -/
@[simp]
theorem coe_rademacherSpanEquiv_apply (x : ι → E) :
    (rademacherSpanEquiv q ι E x : Lp E q (Measure.pi fun _ : ι ↦ Probability.rademacherMeasure)) =
      synthesisLp (fun i ↦ (isUnitLaw_rademacherMeasure.memLp_id q).comp_measurePreserving
        (measurePreserving_eval (fun _ : ι ↦ Probability.rademacherMeasure) i)) x := by
  rw [coe_rademacherSpanEquiv, coe_finiteCoefficientEquiv]

/-- The norm of a synthesized tuple is its Rademacher random-sum norm. -/
theorem eNorm_rademacherSpanEquiv (x : ι → E) :
    ‖rademacherSpanEquiv q ι E x‖ₑ = lawNorm Probability.rademacherMeasure q x := by
  rw [coe_rademacherSpanEquiv, eNorm_finiteCoefficientEquiv]

/-- Projection onto the signs whose assigned time is at least `j`. -/
def rademacherTailProjection (q : ℝ≥0∞) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fact (1 ≤ q)] (τ : ι → ℤ) (j : ℤ) :
    rademacherSpan q ι E →L[ℝ] rademacherSpan q ι E :=
  RBounded.finiteDiagonal (isUnitLaw_rademacherMeasure.memLp_id q)
    rademacherMoment_ne_zero (fun i ↦ if j ≤ τ i then ContinuousLinearMap.id ℝ E else 0)

/-- On coefficient tuples the tail projection is restriction by an indicator. -/
@[simp]
theorem rademacherTailProjection_apply (τ : ι → ℤ) (j : ℤ) (x : ι → E) :
    rademacherTailProjection q E τ j (rademacherSpanEquiv q ι E x) =
      rademacherSpanEquiv q ι E ({i | j ≤ τ i}.indicator x) := by
  rw [coe_rademacherSpanEquiv, rademacherTailProjection, RBounded.finiteDiagonal_apply]
  congr 1
  funext i
  by_cases hi : j ≤ τ i <;> simp [Set.indicator, hi]

/-- Successive tail projections keep the later of the two cutoffs. -/
@[simp]
theorem rademacherTailProjection_comp (τ : ι → ℤ) (j k : ℤ) :
    (rademacherTailProjection q E τ j).comp (rademacherTailProjection q E τ k) =
      rademacherTailProjection q E τ (max j k) := by
  ext1 y
  obtain ⟨x, rfl⟩ := (rademacherSpanEquiv q ι E).surjective y
  simp only [ContinuousLinearMap.comp_apply, rademacherTailProjection_apply,
    Set.indicator_indicator]
  simp only [max_le_iff, Set.ofPred_and]

/-- The coordinate tail projections are contractions, uniformly in the times and dimension. -/
theorem norm_rademacherTailProjection_le (τ : ι → ℤ) (j : ℤ) :
    ‖rademacherTailProjection q E τ j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  obtain ⟨x, rfl⟩ := (rademacherSpanEquiv q ι E).surjective y
  rw [one_mul, rademacherTailProjection_apply, ← toReal_eNorm, ← toReal_eNorm,
    eNorm_rademacherSpanEquiv, eNorm_rademacherSpanEquiv]
  exact ENNReal.toReal_mono ((isUnitLaw_rademacherMeasure.memLp_id q).lawNorm_ne_top x)
    (lawNorm_indicator_le Fact.out _ _)

variable [CompleteSpace E]

/-- The finite Rademacher span of a Banach space is complete in its random-sum norm. -/
instance : CompleteSpace (rademacherSpan q ι E) :=
  (isUnitLaw_rademacherMeasure.memLp_id q).completeSpace_finiteCoefficientSpace

end TauCeti
