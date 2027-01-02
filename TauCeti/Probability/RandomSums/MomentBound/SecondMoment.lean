/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.OptimalConstant.Basic
public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Probability.RandomSums.MomentBound.Basic
import TauCeti.Probability.RandomSums.MomentBound.Rademacher
import TauCeti.Probability.RandomSums.Norm.Orthogonal
import TauCeti.Probability.RandomSums.Norm.Realification

/-!
# Comparing moments with the second moment in inner product spaces

Let the coefficients `zᵢ` be independent with a centred probability law of second absolute moment
one on `ℝ` or `ℂ`. In an inner product space the root mean square of the random sum `∑ i, zᵢ • xᵢ`,
that is, its `L²` norm, is `(∑ i, ‖xᵢ‖ ^ 2) ^ (1 / 2)`. Hence a multiplier between its `L²` norm and
another moment norm compares that moment norm with the `ℓ²` norm of the family
(`TauCeti.MomentBound.ofReal_norm_toLp_two_le_mul_lawNorm`,
`TauCeti.MomentBound.lawNorm_le_mul_ofReal_norm_toLp_two`).

The `L²` norm is also that of the sums with real signs and vectors `cᵢ • xᵢ`, for all scalars `cᵢ`
of norm one (`MeasureTheory.Measure.lawNorm_two_rademacherMeasure_smul`). A comparison of the sign
norms of all these rotations with a fixed number passes to the unit probability law, that is, to
real signs or uniform phases
(`MeasureTheory.Measure.IsUnitLaw.lawNorm_le_of_forall_rotation`,
`MeasureTheory.Measure.IsUnitLaw.le_mul_lawNorm_of_forall_rotation`). Therefore the universal
multipliers `TauCeti.bestSignConstant` for real signs also hold for uniform phases, in inner product
spaces and when one of the two moments is the second
(`MeasureTheory.Measure.IsUnitLaw.momentBound_two_left`,
`MeasureTheory.Measure.IsUnitLaw.momentBound_two_right`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §§6.1–6.2, pp. 2–26.
-/

public section

open MeasureTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

namespace TauCeti.MomentBound

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] {ν : Measure 𝕜} [IsProbabilityMeasure ν]
  {ι : Type*} [Fintype ι] {p q : ℝ≥0∞} {K : ℝ≥0}

/-- Let `ν` be a centred probability law of second absolute moment one. A multiplier from the
`p`-th to the second moment norm bounds the `ℓ²` norm of a finite family in an inner product space
by the `p`-th moment norm of its random sum. -/
theorem ofReal_norm_toLp_two_le_mul_lawNorm (h : MomentBound ν H 2 p K) (h0 : ∫ z, z ∂ν = 0)
    (h2 : ∫ z, ‖z‖ ^ 2 ∂ν = 1) (x : ι → H) :
    ENNReal.ofReal ‖WithLp.toLp 2 x‖ ≤ K * ν.lawNorm p x := by
  rw [PiLp.norm_eq_of_L2, ← Measure.lawNorm_two_eq_ofReal_sqrt h0 h2]
  exact h.lawNorm_le x

/-- Let `ν` be a centred probability law of second absolute moment one. A multiplier from the second
to the `q`-th moment norm bounds the `q`-th moment norm of a random sum in an inner product space by
the `ℓ²` norm of its vectors. -/
theorem lawNorm_le_mul_ofReal_norm_toLp_two (h : MomentBound ν H q 2 K) (h0 : ∫ z, z ∂ν = 0)
    (h2 : ∫ z, ‖z‖ ^ 2 ∂ν = 1) (x : ι → H) :
    ν.lawNorm q x ≤ K * ENNReal.ofReal ‖WithLp.toLp 2 x‖ := by
  rw [PiLp.norm_eq_of_L2, ← Measure.lawNorm_two_eq_ofReal_sqrt h0 h2]
  exact h.lawNorm_le x

end TauCeti.MomentBound

namespace MeasureTheory.Measure.IsUnitLaw

variable {ν : Measure 𝕜} [IsProbabilityMeasure ν]

/-- For a unit probability law, in particular for uniform phases, the second moment norm of a random
sum in an inner product space is at most `bestSignConstant 2 p` times its `p`-th moment norm, for
`0 < p`. This is the universal constant for real signs. -/
theorem momentBound_two_left (hν : IsUnitLaw ν) {p : ℝ} (hp : 0 < p) :
    MomentBound ν H 2 (.ofReal p) (bestSignConstant 2 p) := by
  let := InnerProductSpace.rclikeToReal 𝕜 H
  have : IsScalarTower ℝ 𝕜 H := .restrictScalars ℝ 𝕜 H
  refine momentBound_iff_forall_lawNorm_le.2 fun n x ↦
    hν.le_mul_lawNorm_of_forall_rotation x fun z hz ↦ ?_
  simpa only [ENNReal.ofReal_ofNat,
    lawNorm_two_rademacherMeasure_smul hν.integral_id hν.integral_norm_sq x hz] using
    (momentBound_rademacherMeasure_bestSignConstant hp two_pos).lawNorm_le fun i ↦ z i • x i

/-- For a unit probability law, in particular for uniform phases, the `q`-th moment norm of a random
sum in an inner product space is at most `bestSignConstant q 2` times its second moment norm, for
`0 < q`. This is the universal constant for real signs. -/
theorem momentBound_two_right (hν : IsUnitLaw ν) {q : ℝ} (hq : 0 < q) :
    MomentBound ν H (.ofReal q) 2 (bestSignConstant q 2) := by
  let := InnerProductSpace.rclikeToReal 𝕜 H
  have : IsScalarTower ℝ 𝕜 H := .restrictScalars ℝ 𝕜 H
  refine momentBound_iff_forall_lawNorm_le.2 fun n x ↦
    hν.lawNorm_le_of_forall_rotation x fun z hz ↦ ?_
  simpa only [ENNReal.ofReal_ofNat,
    lawNorm_two_rademacherMeasure_smul hν.integral_id hν.integral_norm_sq x hz] using
    (momentBound_rademacherMeasure_bestSignConstant two_pos hq).lawNorm_le fun i ↦ z i • x i

end MeasureTheory.Measure.IsUnitLaw
