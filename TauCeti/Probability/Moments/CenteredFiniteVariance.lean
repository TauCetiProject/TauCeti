/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.MeasureTheory.Group.Integral

/-!
# Centered laws on `ℝ` with finite positive variance

`MeasureTheory.Measure.CenteredFiniteVariance μ` says that a law `μ` on `ℝ` is square integrable
and centered, with a positive second moment, which is then its variance. It is the standing
hypothesis on the increment law in the theory of random walks conditioned to stay positive.

Such a law charges the positive half-line, the hypothesis is preserved by reflection, and the
fair sign law satisfies it. Reflection also preserves the second moment of any law on `ℝ`.

## Main declarations

* `TauCeti.integral_sq_neg_measure`: reflection preserves the second moment.
* `MeasureTheory.Measure.CenteredFiniteVariance`: the hypothesis.
* `MeasureTheory.Measure.CenteredFiniteVariance.measure_Ioi_pos`: a finite law satisfying it
  charges `(0, ∞)`.
* `MeasureTheory.Measure.CenteredFiniteVariance.neg`: it is preserved by reflection.
* `TauCeti.Probability.centeredFiniteVariance_rademacherMeasure`: the fair sign law
  `TauCeti.Probability.rademacherMeasure` satisfies it.

## References

* F. Caravenna, *A local limit theorem for random walks conditioned to stay positive*,
  arXiv:math/0406182v2.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- Reflecting a law on `ℝ` preserves its second moment. -/
@[simp]
theorem integral_sq_neg_measure (μ : Measure ℝ) : ∫ x, x ^ 2 ∂μ.neg = ∫ x, x ^ 2 ∂μ := by
  simp [integral_neg_measure]

end TauCeti

namespace MeasureTheory.Measure

variable {μ : Measure ℝ}

/-- The standing hypothesis on the increment law of a walk conditioned to stay positive: the
increments are square integrable and centered, with a positive second moment, which is then the
variance. -/
structure CenteredFiniteVariance (μ : Measure ℝ) : Prop where
  /-- The increments are square integrable. -/
  memLp : MemLp id 2 μ
  /-- The increments are centered. -/
  integral_eq_zero : ∫ x, x ∂μ = 0
  /-- The second moment, the variance of a centered law, is positive. -/
  integral_sq_pos : 0 < ∫ x, x ^ 2 ∂μ

namespace CenteredFiniteVariance

/-- A centered law with a positive second moment charges the positive half-line. -/
theorem measure_Ioi_pos [IsFiniteMeasure μ] (h : μ.CenteredFiniteVariance) :
    0 < μ (Ioi 0) := by
  rw [pos_iff_ne_zero]
  intro h0
  have hnonneg : 0 ≤ᵐ[μ] fun x : ℝ ↦ -x :=
    (measure_eq_zero_iff_ae_notMem.mp h0).mono fun x hx ↦ by simpa using hx
  have hint : Integrable (fun x : ℝ ↦ -x) μ := (h.memLp.integrable one_le_two).neg
  -- A nonnegative function with zero integral vanishes almost everywhere.
  have hzero : (fun x : ℝ ↦ -x) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp (by
      rw [integral_neg, h.integral_eq_zero, neg_zero])
  have : ∫ x, x ^ 2 ∂μ = 0 := by
    rw [integral_congr_ae (hzero.mono fun x hx ↦ by simp_all : (fun x : ℝ ↦ x ^ 2) =ᵐ[μ] 0)]
    simp
  exact h.integral_sq_pos.ne' this

/-- Reflecting the increments preserves the hypothesis. -/
theorem neg (h : μ.CenteredFiniteVariance) : μ.neg.CenteredFiniteVariance where
  memLp := by
    rw [neg_def, memLp_map_measure_iff (by fun_prop) measurable_neg.aemeasurable]
    exact h.memLp.neg
  integral_eq_zero := by
    rw [TauCeti.integral_neg_measure, integral_neg, h.integral_eq_zero, neg_zero]
  integral_sq_pos := by
    rw [TauCeti.integral_sq_neg_measure]
    exact h.integral_sq_pos

end CenteredFiniteVariance

end MeasureTheory.Measure

namespace TauCeti.Probability

/-- The fair sign law, with increments `±1` of probability `1 / 2` each, satisfies the
hypothesis. -/
theorem centeredFiniteVariance_rademacherMeasure :
    rademacherMeasure.CenteredFiniteVariance where
  memLp := ProbabilityTheory.HasLaw.id.memLp_rademacherMeasure 2
  integral_eq_zero := integral_id_rademacherMeasure
  integral_sq_pos := by simp

end TauCeti.Probability
