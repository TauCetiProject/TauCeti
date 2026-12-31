/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Analysis.Normed.Module.RademacherSum.OptimalConstant.Basic
public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Probability.RandomSums.MomentBound.Basic
import TauCeti.Probability.RandomSums.MomentBound.Rademacher
import TauCeti.Probability.RandomSums.Norm.Orthogonal
import TauCeti.Probability.RandomSums.Norm.Realification

/-!
# Comparing moments with the second moment in inner product spaces

Let the coefficients `zᵢ` be independent with the unit probability law of `ℝ` or `ℂ`: real signs or
uniform phases. In an inner product space the `L²` norm of the random sum `∑ i, zᵢ • xᵢ` is
`(∑ i, ‖xᵢ‖ ^ 2) ^ (1 / 2)`. It depends only on the norms of the vectors, so it is also the `L²`
norm of the sums with real signs and vectors `cᵢ • xᵢ`, for all scalars `cᵢ` of norm one. A
comparison of the sign norms of all these rotations with a fixed number passes to the unit
probability law
(`MeasureTheory.Measure.IsUnitLaw.lawNorm_le_of_forall_rotation`,
`MeasureTheory.Measure.IsUnitLaw.le_mul_lawNorm_of_forall_rotation`).

Therefore the universal multipliers `TauCeti.bestSignConstant` for real signs also hold for uniform
phases, in inner product spaces and when one of the two moments is the second
(`MeasureTheory.Measure.IsUnitLaw.momentBound_two_left`,
`MeasureTheory.Measure.IsUnitLaw.momentBound_two_right`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §§6.1–6.2, pp. 2–26.
-/

public section

open TauCeti TauCeti.Probability
open scoped ENNReal

namespace MeasureTheory.Measure.IsUnitLaw

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {ν : Measure 𝕜}
  [IsProbabilityMeasure ν]

/-- Factors of norm one do not change the second moment of a random sum in an inner product space,
and this moment is the same for real signs and for a unit probability law. -/
private theorem lawNorm_two_rademacherMeasure_smul [InnerProductSpace ℝ H] (hν : IsUnitLaw ν)
    {ι : Type*} [Fintype ι] (x : ι → H) {z : ι → 𝕜} (hz : ∀ i, ‖z i‖ = 1) :
    lawNorm rademacherMeasure 2 (fun i ↦ z i • x i) = lawNorm ν 2 x := by
  rw [lawNorm_two_eq_ofReal_sqrt isUnitLaw_rademacherMeasure.integral_id
      isUnitLaw_rademacherMeasure.integral_norm_sq,
    lawNorm_two_eq_ofReal_sqrt hν.integral_id hν.integral_norm_sq]
  simp [norm_smul, hz]

/-- For a unit probability law, in particular for uniform phases, the second moment of a random sum
in an inner product space is at most `bestSignConstant 2 p` times its `p`-th moment, for `0 < p`.
This is the universal constant for real signs. -/
theorem momentBound_two_left (hν : IsUnitLaw ν) {p : ℝ} (hp : 0 < p) :
    MomentBound ν H 2 (.ofReal p) (bestSignConstant 2 p) := by
  let := InnerProductSpace.rclikeToReal 𝕜 H
  have : IsScalarTower ℝ 𝕜 H := .restrictScalars ℝ 𝕜 H
  refine momentBound_iff_forall_lawNorm_le.2 fun n x ↦
    hν.le_mul_lawNorm_of_forall_rotation x fun z hz ↦ ?_
  simpa only [ENNReal.ofReal_ofNat, hν.lawNorm_two_rademacherMeasure_smul x hz] using
    (momentBound_rademacherMeasure_bestSignConstant hp two_pos).lawNorm_le fun i ↦ z i • x i

/-- For a unit probability law, in particular for uniform phases, the `q`-th moment of a random sum
in an inner product space is at most `bestSignConstant q 2` times its second moment, for `0 < q`.
This is the universal constant for real signs. -/
theorem momentBound_two_right (hν : IsUnitLaw ν) {q : ℝ} (hq : 0 < q) :
    MomentBound ν H (.ofReal q) 2 (bestSignConstant q 2) := by
  let := InnerProductSpace.rclikeToReal 𝕜 H
  have : IsScalarTower ℝ 𝕜 H := .restrictScalars ℝ 𝕜 H
  refine momentBound_iff_forall_lawNorm_le.2 fun n x ↦
    hν.lawNorm_le_of_forall_rotation x fun z hz ↦ ?_
  simpa only [ENNReal.ofReal_ofNat, hν.lawNorm_two_rademacherMeasure_smul x hz] using
    (momentBound_rademacherMeasure_bestSignConstant two_pos hq).lawNorm_le fun i ↦ z i • x i

end MeasureTheory.Measure.IsUnitLaw
